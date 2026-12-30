-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointDefs

import GasFollowsEuler.Steps.TwoPressAuxB

import GasFollowsEuler.Steps.Square

import GasFollowsEuler.Steps.ErrSmallAux

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound: the terms with the correction

Bounds that serve in all three cases of the proof of Proposition 10.2.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The right side of the balance with the pressure `𝖹` of (10.9): `𝖳 + θ̄ 𝔇 = -𝖺 𝖹 + 𝖳₁ + 𝖳₂ + 𝖳₃ + 𝖳₄`. -/
theorem pointT_eq (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (δ₂ b ε t y : ℝ) (g : Vec3 → ℝ) :
    pointT R χ₁ χ₄ δ₂ b ε t y g = -(R.a t y * pressZ (R.τ t y) (R.ent t y) g) + dens g * R.b t y * entFlux g -
      (∫ v, Q g v * phiII R χ₁ χ₄ δ₂ b ε t y v) -
      (∫ v, g v * phiIIDeriv R χ₁ χ₄ δ₂ b ε t y (fun v => v 0 * dens g - massFlux g) v) -
      (massFlux g - dens g * R.u t y) * R.r₀ t y := by
  unfold pointT balance pressZ
  ring

private lemma parts_b_pos {c : RefList} (hc : c.Good) : 0 < c.b := by
  unfold RefList.b
  exact div_pos hc.ϖ_pos (by norm_num)

private lemma parts_b_le {c : RefList} (hc : c.Good) : c.b ≤ 1 / 400 := by
  unfold RefList.b
  linarith [hc.ϖ_le]

/-- The powers of the radius up to the hundredth are small powers of `1/A`. -/
theorem radius_pow {c : RefList} (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ), ∀ k ≤ (100 : ℕ), radR c.b ε t ^ k ≤ C * slopeA ε t ^ (-((k : ℝ) / 400)) := by
  refine ⟨(2 : ℝ) ^ 100, by norm_num, ?_⟩
  intro ε hε t ht k hk
  have hb := parts_b_pos hc
  have hb' := parts_b_le hc
  have hA := slopeA_pos hε.1 t
  have hA1 := (slopeA_le hε.1 t).trans hε.2
  have hR := one_le_radR hb hε ht
  have hRu := (radR_bounds hb (by linarith) hε ht).2
  have he : -((k : ℝ) / 400) ≤ -c.b * (k : ℝ) := by
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right hb' hk0]
  have hp : (slopeA ε t ^ (-c.b)) ^ k =
      slopeA ε t ^ (-c.b * (k : ℝ)) := by
    rw [Real.rpow_mul hA.le, Real.rpow_natCast]
  calc
    radR c.b ε t ^ k ≤ (2 * slopeA ε t ^ (-c.b)) ^ k :=
      pow_le_pow_left₀ (zero_le_one.trans hR) hRu k
    _ = (2 : ℝ) ^ k * slopeA ε t ^ (-c.b * (k : ℝ)) := by
      rw [mul_pow, hp]
    _ ≤ (2 : ℝ) ^ 100 * slopeA ε t ^ (-((k : ℝ) / 400)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
        (Real.rpow_le_rpow_of_exponent_ge hA hA1 he)
        (Real.rpow_nonneg hA.le _) (by positivity)

private lemma parts_rs_bound {c : RefList} (hc : c.Good) {ε : ℝ} {R : Ref} {t y : ℝ}
    (hR : AdmAt c ε R t y) :
    R.rs ε t y ≤ (c.C ^ 2 + c.C) * (Real.sqrt ε * Real.sqrt (slopeA ε t)) := by
  have hC : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have he := hR.ε_pos
  have hA := slopeA_pos he t
  have hAe := slopeA_le he t
  have hA1 := hAe.trans hR.ε_le
  have hrr : R.rr t y ≤ c.C ^ 2 * (Real.sqrt ε * Real.sqrt (slopeA ε t)) := by
    have hs : R.rr t y ^ 2 ≤
        (c.C ^ 2 * (Real.sqrt ε * Real.sqrt (slopeA ε t))) ^ 2 := by
      calc
        R.rr t y ^ 2 ≤ c.C ^ 3 * ε * R.a t y := hR.rr_sq
        _ ≤ c.C ^ 3 * ε * (c.C * slopeA ε t) :=
          mul_le_mul_of_nonneg_left hR.a_le (by positivity)
        _ = (c.C ^ 2 * (Real.sqrt ε * Real.sqrt (slopeA ε t))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt hA.le]
          ring
    exact (sq_le_sq₀ (R.rr_nonneg t y) (by positivity)).mp hs
  have ha : R.a t y * slopeA ε t ≤ c.C * (Real.sqrt ε * Real.sqrt (slopeA ε t)) := by
    calc
      R.a t y * slopeA ε t ≤ R.a t y :=
        mul_le_of_le_one_right hR.a_nonneg hA1
      _ ≤ c.C * slopeA ε t := hR.a_le
      _ = c.C * (Real.sqrt (slopeA ε t) * Real.sqrt (slopeA ε t)) := by
        rw [Real.mul_self_sqrt hA.le]
      _ ≤ c.C * (Real.sqrt ε * Real.sqrt (slopeA ε t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAe) (Real.sqrt_nonneg _)) hC
  unfold Ref.rs
  rw [add_mul]
  exact add_le_add hrr ha

private lemma parts_sqrt_rad {c : RefList} (hc : c.Good) :
    ∃ K ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      Real.sqrt (slopeA ε t) * radR c.b ε t ^ 24 ≤ K := by
  obtain ⟨K, hK, hp⟩ := radius_pow hc
  refine ⟨K, hK, ?_⟩
  intro ε hε t ht
  have hA := slopeA_pos hε.1 t
  have hA1 := (slopeA_le hε.1 t).trans hε.2
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hpow : radR c.b ε t ^ 24 ≤ K * slopeA ε t ^ (-(1 / 2) : ℝ) := by
    refine (hp ε hε t ht 24 (by decide)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK0
    apply Real.rpow_le_rpow_of_exponent_ge hA hA1
    norm_num
  calc
    Real.sqrt (slopeA ε t) * radR c.b ε t ^ 24 ≤
        Real.sqrt (slopeA ε t) * (K * slopeA ε t ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
    _ = K := by
      rw [Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow, mul_left_comm,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hA).ne', mul_one]

/-- `𝗋 R²⁴ ≤ C ε^{1/2}`, only from the bounds at the point. -/
theorem second_radius {c : RefList} (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y →
      R.rr t y * radR c.b ε t ^ 24 ≤ C * Real.sqrt ε ∧ R.rs ε t y ≤ C ∧ R.rs ε t y * radR c.b ε t ^ 24 ≤ C * Real.sqrt ε := by
  obtain ⟨K, hK, hp⟩ := parts_sqrt_rad hc
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hC : 1 ≤ c.C ^ 2 + c.C := by nlinarith [hc.one_le_C]
  have hC0 : 0 ≤ c.C ^ 2 + c.C := zero_le_one.trans hC
  refine ⟨(c.C ^ 2 + c.C) * K,
    hC.trans (le_mul_of_one_le_right hC0 hK), ?_⟩
  intro ε R t y hR
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨hR.ε_pos, hR.ε_le⟩
  have hr := one_le_radR (parts_b_pos hc) hε hR.t_nonneg
  have hr0 : 0 ≤ radR c.b ε t := zero_le_one.trans hr
  have hA := slopeA_pos hR.ε_pos t
  have hrr : R.rr t y ≤ R.rs ε t y := by
    unfold Ref.rs
    exact le_add_of_nonneg_right (mul_nonneg hR.a_nonneg hA.le)
  have hrs0 := (R.rr_nonneg t y).trans hrr
  have hrs : R.rs ε t y * radR c.b ε t ^ 24 ≤
      (c.C ^ 2 + c.C) * K * Real.sqrt ε := by
    calc
      R.rs ε t y * radR c.b ε t ^ 24 ≤
          (c.C ^ 2 + c.C) * (Real.sqrt ε * Real.sqrt (slopeA ε t)) * radR c.b ε t ^ 24 :=
        mul_le_mul_of_nonneg_right (parts_rs_bound hc hR) (pow_nonneg hr0 _)
      _ = (c.C ^ 2 + c.C) * Real.sqrt ε *
          (Real.sqrt (slopeA ε t) * radR c.b ε t ^ 24) := by ring
      _ ≤ (c.C ^ 2 + c.C) * Real.sqrt ε * K :=
        mul_le_mul_of_nonneg_left (hp ε hε t hR.t_nonneg)
          (mul_nonneg hC0 (Real.sqrt_nonneg _))
      _ = (c.C ^ 2 + c.C) * K * Real.sqrt ε := by ring
  refine ⟨(mul_le_mul_of_nonneg_right hrr (pow_nonneg hr0 24)).trans hrs, ?_, hrs⟩
  have hs : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hR.ε_le
  exact (le_mul_of_one_le_right hrs0 (one_le_pow₀ hr)).trans
    (hrs.trans (mul_le_of_le_one_right (mul_nonneg hC0 hK0) hs))

private noncomputable def partsWeight (g : Vec3 → ℝ) (p : Vec3 × Vec3) : ℝ :=
  ‖p.1 - p.2‖ * min 1 (‖p.1 - p.2‖ ^ 2) ^ 2 * (g p.1 * g p.2)

private lemma partsWeight_nonneg {g : Vec3 → ℝ} (hg : VelFin g) (p : Vec3 × Vec3) :
    0 ≤ partsWeight g p := by
  unfold partsWeight
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (mul_nonneg (hg.nonneg _) (hg.nonneg _))

private lemma parts_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := by
  first
  | exact hf.mul_prod hg
  | exact hf.smul_prod hg
  | apply (integrable_prod_iff
      (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr
    refine ⟨Eventually.of_forall (fun x => hg.const_mul (f x)), ?_⟩
    simp only [norm_mul, integral_const_mul]
    exact hf.norm.mul_const _

private lemma partsWeight_int {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (partsWeight g) := by
  have h₁ : Integrable (fun p : Vec3 × Vec3 => ‖p.1‖ * g p.1 * g p.2) :=
    parts_prod (tb_norm_int hg) hg.integrable
  have h₂ : Integrable (fun p : Vec3 × Vec3 => g p.1 * (‖p.2‖ * g p.2)) :=
    parts_prod hg.integrable (tb_norm_int hg)
  have hm : Measurable (partsWeight g) := by
    have hgm := hg.meas
    unfold partsWeight
    fun_prop
  refine (h₁.add h₂).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (partsWeight_nonneg hg p)]
  have hmin : min (1 : ℝ) (‖p.1 - p.2‖ ^ 2) ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (le_min zero_le_one (sq_nonneg ‖p.1 - p.2‖))
        (min_le_left (1 : ℝ) (‖p.1 - p.2‖ ^ 2)) 2
  unfold partsWeight
  calc
    _ ≤ (‖p.1‖ + ‖p.2‖) * (g p.1 * g p.2) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) hmin).trans (norm_sub_le _ _))
        (mul_nonneg (hg.nonneg _) (hg.nonneg _))
    _ = _ := by simp only [Pi.add_apply]; ring

private noncomputable def partsQuadI (φ g : Vec3 → ℝ) (z : (Vec3 × Vec3) × Sphere2) : ℝ :=
  ‖z.1.1 - z.1.2‖ * collDiff φ z.1.1 z.1.2 z.2.1 ^ 2 * (g z.1.1 * g z.1.2)

private lemma parts_quad_scale (φ g : Vec3 → ℝ) :
    (∫ z, partsQuadI (fun v => 2 * φ v) g z ∂(volume.prod sphereProb)) =
      4 * ∫ z, partsQuadI φ g z ∂(volume.prod sphereProb) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  unfold partsQuadI collDiff
  ring

private lemma parts_quad_repr {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} {R : Ref} {t y : ℝ}
    (hR : AdmAt c ε R t y) {g : Vec3 → ℝ} (hg : VelFin g) :
    IsProbabilityMeasure sphereProb ∧
      ∃ d : ℝ, 0 ≤ d ∧ d ≤ (R.θ t y)⁻¹ ∧
        ∀ s : ℝ, quadForm (R.θ t y) (fun v => s * phiII R χ₁ χ₄ δ₂ c.b ε t y v) g =
          d * ∫ z, partsQuadI (fun v => s * phiII R χ₁ χ₄ δ₂ c.b ε t y v) g z
            ∂(volume.prod sphereProb) := by
  have hθ : 0 < R.θ t y := hc.m_pos.trans_le hR.box_θ.1
  refine ⟨inferInstance, (4 * R.θ t y)⁻¹, by positivity, ?_, fun s => ?_⟩
  · exact inv_anti₀ hθ (by linarith)
  · unfold quadForm
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold partsQuadI
    ring

private lemma parts_square {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} {R : Ref} {t y : ℝ}
    (hR : AdmAt c ε R t y) {g : Vec3 → ℝ} (hg : VelFin g) (hD : entProd g ≠ ⊤) :
    0 ≤ R.θ t y * (entProd g).toReal +
      2 * (∫ v, Q g v * (2 * phiII R χ₁ χ₄ δ₂ c.b ε t y v)) +
      quadForm (R.θ t y) (fun v => 2 * phiII R χ₁ χ₄ δ₂ c.b ε t y v) g := by
  have hθ : 0 < R.θ t y := hc.m_pos.trans_le hR.box_θ.1
  obtain ⟨p, hp, W, hW⟩ := hg
  obtain ⟨K, hK, hb⟩ := phiII_bounds hc h₁ h₄ hδ
  obtain ⟨-, hφ, -⟩ := hb ε R t y hR
  have hr : 0 ≤ radR c.b ε t :=
    zero_le_one.trans (one_le_radR (parts_b_pos hc) ⟨hR.ε_pos, hR.ε_le⟩ hR.t_nonneg)
  have ha := hR.a_nonneg
  have hcont : Continuous (phiII R χ₁ χ₄ δ₂ c.b ε t y) :=
    ErrAux.continuous_corrector h₁.smooth.continuous h₄.smooth.continuous _ _ _ _ _
  have hbd : ∀ v, |2 * phiII R χ₁ χ₄ δ₂ c.b ε t y v| ≤ 2 * (K * R.a t y * radR c.b ε t ^ 3) := by
    intro v
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((hφ v).trans ?_) (by norm_num)
    have h0 : 0 ≤ min (ang v) (radR c.b ε t) := le_min (Real.sqrt_nonneg _) hr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (min_le_right _ _) 3) (by positivity)
  obtain ⟨-, h2, -⟩ := complete_square hp hθ hW (φ := fun v => 2 * phiII R χ₁ χ₄ δ₂ c.b ε t y v)
    (hcont.measurable.const_mul 2) hbd hD
  exact le_trans (by positivity) h2

/-- (10.13): the collisions with the correction. Here the logarithmic mean is not needed any more. -/
theorem collision_upper {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) (ε : ℝ) (R : Ref) (t y : ℝ) (hR : AdmAt c ε R t y) {g : Vec3 → ℝ} (hg : VelFin g)
    (hD : entProd g ≠ ⊤) :
    -(∫ v, Q g v * phiII R χ₁ χ₄ δ₂ c.b ε t y v) ≤
      R.θ t y / 4 * (entProd g).toReal + quadForm (R.θ t y) (phiII R χ₁ χ₄ δ₂ c.b ε t y) g := by
  obtain ⟨_, d, _, _, hd⟩ := parts_quad_repr hc h₁ h₄ hδ hR hg
  have hq₁ := hd 1
  have hq₂ := hd 2
  simp only [one_mul] at hq₁
  rw [parts_quad_scale] at hq₂
  have hQ : (∫ v, Q g v * (2 * phiII R χ₁ χ₄ δ₂ c.b ε t y v)) =
      2 * ∫ v, Q g v * phiII R χ₁ χ₄ δ₂ c.b ε t y v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    ring
  have hs := parts_square hc h₁ h₄ hδ hR hg hD
  rw [hQ, hq₂] at hs
  rw [hq₁]
  linarith only [hs]

private lemma parts_quad_integral [IsProbabilityMeasure sphereProb]
    {φ g : Vec3 → ℝ} {B : ℝ} (hg : VelFin g) (hi : Integrable (partsWeight g))
    (hφ : ∀ (v w : Vec3) (σ : Sphere2),
      |collDiff φ v w σ.1| ≤ B * min 1 (‖v - w‖ ^ 2)) :
    0 ≤ (∫ z, partsQuadI φ g z ∂(volume.prod sphereProb)) ∧
      (∫ z, partsQuadI φ g z ∂(volume.prod sphereProb)) ≤
        B ^ 2 * ∫ p, partsWeight g p := by
  have h0 : ∀ z, 0 ≤ partsQuadI φ g z := by
    intro z
    unfold partsQuadI
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (mul_nonneg (hg.nonneg _) (hg.nonneg _))
  have hconst : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb :=
    integrable_const _
  have hm : Integrable (fun z : (Vec3 × Vec3) × Sphere2 => B ^ 2 * partsWeight g z.1)
      (volume.prod sphereProb) := by
    simpa only [mul_one] using parts_prod (hi.const_mul (B ^ 2)) hconst
  refine ⟨integral_nonneg h0, ?_⟩
  calc
    (∫ z, partsQuadI φ g z ∂(volume.prod sphereProb)) ≤
        ∫ z : (Vec3 × Vec3) × Sphere2, B ^ 2 * partsWeight g z.1
          ∂(volume.prod sphereProb) := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hm ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hφ z.1.1 z.1.2 z.2) 2
      rw [sq_abs, mul_pow] at hh
      unfold partsQuadI partsWeight
      calc
        _ ≤ ‖z.1.1 - z.1.2‖ *
            (B ^ 2 * min 1 (‖z.1.1 - z.1.2‖ ^ 2) ^ 2) *
            (g z.1.1 * g z.1.2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
            (mul_nonneg (hg.nonneg _) (hg.nonneg _))
        _ = _ := by ring
    _ = B ^ 2 * ∫ p, partsWeight g p := by
      rw [integral_prod _ hm]
      simp [integral_const, integral_const_mul]

/-- The quadratic form of the correction, from the last bound in `phiII_bounds`. The integral on the right side is finite. -/
theorem quadForm_upper {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ∀ g : Vec3 → ℝ, VelFin g →
      Integrable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * min 1 (‖p.1 - p.2‖ ^ 2) ^ 2 * (g p.1 * g p.2)) ∧
      0 ≤ quadForm (R.θ t y) (phiII R χ₁ χ₄ δ₂ c.b ε t y) g ∧
      quadForm (R.θ t y) (phiII R χ₁ χ₄ δ₂ c.b ε t y) g ≤ C * R.a t y ^ 2 * radR c.b ε t ^ 6 *
        ∫ p : Vec3 × Vec3, ‖p.1 - p.2‖ * min 1 (‖p.1 - p.2‖ ^ 2) ^ 2 * (g p.1 * g p.2) := by
  obtain ⟨K, hK, hb⟩ := phiII_bounds hc h₁ h₄ hδ
  refine ⟨max 1 (c.m⁻¹ * K ^ 2), le_max_left _ _, ?_⟩
  intro ε R t y hR g hg
  obtain ⟨_, _, _, _, _, _, hdiff⟩ := hb ε R t y hR
  obtain ⟨hprob, d, hd, hdθ, hform⟩ := parts_quad_repr hc h₁ h₄ hδ hR hg
  letI : IsProbabilityMeasure sphereProb := hprob
  have hi := partsWeight_int hg
  have hnn : 0 ≤ ∫ p, partsWeight g p := integral_nonneg (partsWeight_nonneg hg)
  obtain ⟨h0, hu⟩ := parts_quad_integral hg hi hdiff
  have heq := hform 1
  simp only [one_mul] at heq
  have hd' : d ≤ c.m⁻¹ := by
    refine hdθ.trans ?_
    simpa only [one_div] using one_div_le_one_div_of_le hc.m_pos hR.box_θ.1
  have hC : d * K ^ 2 ≤ max 1 (c.m⁻¹ * K ^ 2) :=
    (mul_le_mul_of_nonneg_right hd' (sq_nonneg K)).trans (le_max_right _ _)
  refine ⟨hi, ?_, ?_⟩
  · rw [heq]
    exact mul_nonneg hd h0
  · rw [heq]
    calc
      _ ≤ d * ((K * R.a t y * radR c.b ε t ^ 3) ^ 2 * ∫ p, partsWeight g p) :=
        mul_le_mul_of_nonneg_left hu hd
      _ = d * K ^ 2 * R.a t y ^ 2 * radR c.b ε t ^ 6 * ∫ p, partsWeight g p := by
        ring
      _ ≤ max 1 (c.m⁻¹ * K ^ 2) * R.a t y ^ 2 * radR c.b ε t ^ 6 *
          ∫ p, partsWeight g p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
            (by positivity)) hnn

private lemma parts_centered {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (fun v : Vec3 => (v 0 * dens g - massFlux g) * g v) ∧
      (∫ v : Vec3, (v 0 * dens g - massFlux g) * g v) = 0 := by
  have h₁ := (PressAux.coord_int hg).const_mul (dens g)
  have h₂ := hg.integrable.const_mul (massFlux g)
  have heq : (fun v : Vec3 => (v 0 * dens g - massFlux g) * g v) =
      (fun v : Vec3 => dens g * (v 0 * g v) - massFlux g * g v) := by
    funext v
    ring
  rw [heq]
  refine ⟨h₁.sub h₂, ?_⟩
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul]
  simp [dens, massFlux, mul_comm]

private lemma parts_min_cube {x r B z : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hz : |z| ≤ B * min x r ^ 3) : |z| ≤ B * r ^ 3 := by
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ hB)
  rcases le_total 0 (min x r) with h | h
  · exact pow_le_pow_left₀ h (min_le_right _ _) 3
  · rw [show min x r ^ 3 = min x r ^ 2 * min x r by ring]
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans (pow_nonneg hr _)

private lemma parts_lip {f : Vec3 → ℝ} {B r : ℝ} (hB : 0 ≤ B) (hr : 1 ≤ r)
    (hf : ∀ v, |f v| ≤ B * min (ang v) r ^ 3)
    (hl : ∀ v w, |f v - f w| ≤ B * r ^ 4 * ‖v - w‖) (v w : Vec3) :
    |f v - f w| ≤ 2 * B * r ^ 4 * min 1 ‖v - w‖ := by
  have hr0 := zero_le_one.trans hr
  rcases le_total ‖v - w‖ 1 with h | h
  · rw [min_eq_right h]
    exact (hl v w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : B ≤ 2 * B) (pow_nonneg hr0 _))
        (norm_nonneg _))
  · rw [min_eq_left h, mul_one]
    calc
      |f v - f w| ≤ |f v| + |f w| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f v) (-f w)
      _ ≤ B * r ^ 3 + B * r ^ 3 :=
        add_le_add (parts_min_cube hB hr0 (hf v)) (parts_min_cube hB hr0 (hf w))
      _ = 2 * B * r ^ 3 := by ring
      _ ≤ 2 * B * r ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 3 ≤ (4 : ℕ)))
          (by positivity)

private lemma parts_transport {g V f k : Vec3 → ℝ} (hg : VelFin g)
    (hVm : Measurable V) (hVi : Integrable (fun v => V v * g v))
    (hV0 : (∫ v, V v * g v) = 0) (U : Vec3) {T L : ℝ}
    (hf : ∀ v, |f v| ≤ T)
    (hk : ∀ v, |k v - k U| ≤ L * min 1 ‖v - U‖) :
    |∫ v, g v * (f v + V v * k v)| ≤
      T * dens g + L * ∫ v, |V v| * min 1 ‖v - U‖ * g v := by
  have hmin : Measurable (fun v : Vec3 => min (1 : ℝ) ‖v - U‖) := by
    fun_prop
  have hW : Integrable (fun v => |V v| * min 1 ‖v - U‖ * g v) := by
    have hm : Measurable (fun v => |V v| * min 1 ‖v - U‖ * g v) :=
      ((continuous_abs.measurable.comp hVm).mul hmin).mul hg.meas
    refine hVi.abs.mono' hm.aestronglyMeasurable ?_
    filter_upwards with v
    have hn := le_min zero_le_one (norm_nonneg (v - U))
    have hgv := hg.nonneg v
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hn, abs_of_nonneg hgv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)) hgv
  have hb : |∫ v, (g v * (f v + V v * k v) - k U * (V v * g v))| ≤
      T * dens g + L * ∫ v, |V v| * min 1 ‖v - U‖ * g v := by
    calc
      _ ≤ ∫ v, T * g v + L * (|V v| * min 1 ‖v - U‖ * g v) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          ((hg.integrable.const_mul T).add (hW.const_mul L)) ?_
        filter_upwards with v
        rw [Real.norm_eq_abs, show g v * (f v + V v * k v) - k U * (V v * g v) =
          f v * g v + (k v - k U) * V v * g v by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (hg.nonneg v)]
          exact mul_le_mul_of_nonneg_right (hf v) (hg.nonneg v)
        · rw [abs_mul, abs_mul, abs_of_nonneg (hg.nonneg v)]
          calc
            _ ≤ L * min 1 ‖v - U‖ * |V v| * g v :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hk v) (abs_nonneg _)) (hg.nonneg v)
            _ = _ := by ring
      _ = T * dens g + L * ∫ v, |V v| * min 1 ‖v - U‖ * g v := by
        rw [integral_add (hg.integrable.const_mul T) (hW.const_mul L),
          integral_const_mul, integral_const_mul]
        <;> rfl
  by_cases hi : Integrable (fun v => g v * (f v + V v * k v))
  · rw [integral_sub hi (hVi.const_mul (k U)), integral_const_mul, hV0,
      mul_zero, sub_zero] at hb
    exact hb
  · rw [integral_undef hi, abs_zero]
    exact (abs_nonneg _).trans hb

/-- The derivatives of the correction. The integral of `ρ (v₁ - u) f` is zero, so that one may subtract the value of `∂_y φ` at any velocity `U`. -/
theorem deriv_upper {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ∀ g : Vec3 → ℝ, VelFin g → ∀ U : Vec3,
      |∫ v, g v * phiIIDeriv R χ₁ χ₄ δ₂ c.b ε t y (fun v => v 0 * dens g - massFlux g) v| ≤
        C * R.rs ε t y * radR c.b ε t ^ 3 * dens g +
          C * R.rr t y * radR c.b ε t ^ 4 * ∫ v, |v 0 * dens g - massFlux g| * min 1 ‖v - U‖ * g v := by
  obtain ⟨K, hK, hb⟩ := phiII_bounds hc h₁ h₄ hδ
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨2 * K, by linarith, ?_⟩
  intro ε R t y hR g hg U
  obtain ⟨_, _, _, ht, hy, hl, _⟩ := hb ε R t y hR
  have hr := one_le_radR (parts_b_pos hc) ⟨hR.ε_pos, hR.ε_le⟩ hR.t_nonneg
  have hr0 := zero_le_one.trans hr
  have hrs : 0 ≤ R.rs ε t y :=
    add_nonneg (R.rr_nonneg t y)
      (mul_nonneg hR.a_nonneg (slopeA_pos hR.ε_pos t).le)
  let V : Vec3 → ℝ := fun v => v 0 * dens g - massFlux g
  let f : Vec3 → ℝ := fun v => deriv (fun s => phiII R χ₁ χ₄ δ₂ c.b ε s y v) t
  let k : Vec3 → ℝ := fun v => deriv (fun y' => phiII R χ₁ χ₄ δ₂ c.b ε t y' v) y
  have hVm : Measurable V := by
    exact ((tb_coord_cont 0).measurable.mul measurable_const).sub measurable_const
  obtain ⟨hVi, hV0⟩ := parts_centered hg
  refine parts_transport (V := V) (f := f) (k := k) hg hVm hVi hV0 U
    (T := 2 * K * R.rs ε t y * radR c.b ε t ^ 3)
    (L := 2 * K * R.rr t y * radR c.b ε t ^ 4) ?_ ?_
  · intro v
    refine (parts_min_cube (mul_nonneg hK0 hrs) hr0 (ht v)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : K ≤ 2 * K) hrs) (pow_nonneg hr0 _)
  · intro v
    rw [mul_assoc 2 K (R.rr t y)]
    exact parts_lip (f := k) (mul_nonneg hK0 (R.rr_nonneg t y)) hr hy hl v U

end GasFollowsEuler
