-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointMoments

public import GasFollowsEuler.Steps.TwoPointParts

import GasFollowsEuler.Steps.TwoPressAuxB

import GasFollowsEuler.Steps.TwoMacroAux

import GasFollowsEuler.Steps.TwoTail

import GasFollowsEuler.Steps.ErrDenseAux

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound: tools for the Cases 1 and 2

The integrals with the correction in the units of the bulk, the flux of the mass near and far from the wave, and the rates of the
powers of the radius.
-/

namespace GasFollowsEuler

namespace OffAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The weight of the pairs -/

/-- `x min(1, x²)²`, the weight in the bound for the quadratic form of the correction. -/
noncomputable def pairW (x : ℝ) : ℝ := x * min 1 (x ^ 2) ^ 2

lemma min_sq_nonneg (x : ℝ) : 0 ≤ min 1 (x ^ 2) := le_min zero_le_one (sq_nonneg x)

lemma pairW_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pairW x := mul_nonneg hx (sq_nonneg _)

lemma pairW_le {x : ℝ} (hx : 0 ≤ x) : pairW x ≤ x := by
  unfold pairW
  exact mul_le_of_le_one_right hx (pow_le_one₀ (min_sq_nonneg x) (min_le_left _ _))

lemma pairW_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : pairW x ≤ pairW y := by
  unfold pairW
  have h2 : min 1 (x ^ 2) ≤ min 1 (y ^ 2) := min_le_min le_rfl (pow_le_pow_left₀ hx h 2)
  exact mul_le_mul h (pow_le_pow_left₀ (min_sq_nonneg x) h2 2) (sq_nonneg _) (hx.trans h)

lemma pairW_two {x : ℝ} (hx : 0 ≤ x) : pairW (2 * x) ≤ 32 * pairW x := by
  unfold pairW
  have h1 : min 1 ((2 * x) ^ 2) ≤ 4 * min 1 (x ^ 2) := by
    rcases le_total 1 (x ^ 2) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by norm_num)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by nlinarith)
  calc 2 * x * min 1 ((2 * x) ^ 2) ^ 2 ≤ 2 * x * (4 * min 1 (x ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (min_sq_nonneg _) h1 2) (by positivity)
    _ = 32 * (x * min 1 (x ^ 2) ^ 2) := by ring

lemma pairW_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs : s ≤ a + b) :
    pairW s ≤ 32 * (pairW a + pairW b) := by
  rcases le_total a b with h | h
  · have h1 := (pairW_mono hs0 (show s ≤ 2 * b by linarith)).trans (pairW_two hb)
    linarith [pairW_nonneg ha]
  · have h1 := (pairW_mono hs0 (show s ≤ 2 * a by linarith)).trans (pairW_two ha)
    linarith [pairW_nonneg hb]

lemma pairW_meas : Measurable pairW := by unfold pairW; fun_prop

lemma norm_sub_ang (U v : Vec3) : ‖v - U‖ ≤ (1 + ‖U‖) * ang v ^ 2 := by
  have h1 := norm_sub_le v U
  have h2 := norm_le_ang v
  have h3 := one_le_ang v
  have h4 := norm_nonneg U
  have h5 : 1 ≤ ang v ^ 2 := one_le_ang_sq v
  have h6 : ang v ≤ ang v ^ 2 := by nlinarith
  have h7 : ‖U‖ * 1 ≤ ‖U‖ * ang v ^ 2 := mul_le_mul_of_nonneg_left h5 h4
  linarith

lemma pairW_int {f : Vec3 → ℝ} (hf : VelFin f) (U : Vec3) : Integrable fun v => pairW ‖v - U‖ * f v := by
  refine velFin_int hf (φ := fun v => pairW ‖v - U‖) (pairW_meas.comp (by fun_prop)) (C := 1 + ‖U‖) (by positivity) fun v => ?_
  rw [abs_of_nonneg (pairW_nonneg (norm_nonneg _))]
  exact (pairW_le (norm_nonneg _)).trans (norm_sub_ang U v)

/-- The integral over the pairs is at most the one over single velocities relative to any center `U`. -/
lemma pair_integral {f : Vec3 → ℝ} (hf : VelFin f) (U : Vec3) :
    (∫ p : Vec3 × Vec3, ‖p.1 - p.2‖ * min 1 (‖p.1 - p.2‖ ^ 2) ^ 2 * (f p.1 * f p.2)) ≤
      64 * dens f * ∫ v, pairW ‖v - U‖ * f v := by
  have i1 := pairW_int hf U
  have h1 : Integrable (fun p : Vec3 × Vec3 => (pairW ‖p.1 - U‖ * f p.1) * f p.2) (volume.prod volume) := i1.mul_prod hf.integrable
  have h2 : Integrable (fun p : Vec3 × Vec3 => f p.1 * (pairW ‖p.2 - U‖ * f p.2)) (volume.prod volume) := hf.integrable.mul_prod i1
  have e1 : (∫ p : Vec3 × Vec3, (pairW ‖p.1 - U‖ * f p.1) * f p.2 ∂(volume.prod volume)) =
      (∫ v, pairW ‖v - U‖ * f v) * dens f := integral_prod_mul (fun v => pairW ‖v - U‖ * f v) f
  have e2 : (∫ p : Vec3 × Vec3, f p.1 * (pairW ‖p.2 - U‖ * f p.2) ∂(volume.prod volume)) =
      dens f * ∫ v, pairW ‖v - U‖ * f v := integral_prod_mul f (fun v => pairW ‖v - U‖ * f v)
  have h3 : (∫ p : Vec3 × Vec3, ‖p.1 - p.2‖ * min 1 (‖p.1 - p.2‖ ^ 2) ^ 2 * (f p.1 * f p.2)) ≤
      ∫ p : Vec3 × Vec3, (32 * ((pairW ‖p.1 - U‖ * f p.1) * f p.2) + 32 * (f p.1 * (pairW ‖p.2 - U‖ * f p.2)))
        ∂(volume.prod volume) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) ((h1.const_mul 32).add (h2.const_mul 32))
      (Eventually.of_forall fun p => ?_)
    · exact mul_nonneg (pairW_nonneg (norm_nonneg _)) (mul_nonneg (hf.nonneg _) (hf.nonneg _))
    · have h4 : ‖p.1 - p.2‖ ≤ ‖p.1 - U‖ + ‖p.2 - U‖ := by
        have := norm_sub_le (p.1 - U) (p.2 - U)
        rwa [sub_sub_sub_cancel_right] at this
      have h5 := pairW_add (norm_nonneg (p.1 - U)) (norm_nonneg (p.2 - U)) (norm_nonneg (p.1 - p.2)) h4
      have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (hf.nonneg p.1) (hf.nonneg p.2))
      change pairW ‖p.1 - p.2‖ * (f p.1 * f p.2) ≤ _
      refine h6.trans (le_of_eq ?_)
      ring
  refine h3.trans (le_of_eq ?_)
  rw [integral_add (h1.const_mul 32) (h2.const_mul 32), integral_const_mul, integral_const_mul, e1, e2]
  ring

/-! ### The units of the bulk -/

/-- A function of the distance to the center of the bulk, in the units of the bulk. -/
lemma bulk_radial {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) (φ : ℝ → ℝ) :
    ∫ v, φ ‖v - bulkCenter f‖ * f v = dens f * ∫ z, φ (bulkRadius f * ‖z‖) * bulkScale f z := by
  have hr := bulkRadius_pos hf.nonneg hρ
  rw [integral_rescale hρ (bulkCenter f) hr (fun v => φ ‖v - bulkCenter f‖)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change φ ‖bulkCenter f + bulkRadius f • z - bulkCenter f‖ * _ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rfl

/-- The flux relative to the mean velocity, in the units of the bulk. -/
lemma bulk_transport {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) :
    (∫ v, |v 0 * dens f - massFlux f| * min 1 ‖v - bulkCenter f‖ * f v) = dens f ^ 2 * bulkRadius f *
      ∫ z, |z 0 - massFlux (bulkScale f)| * min 1 (bulkRadius f * ‖z‖) * bulkScale f z := by
  have hr := bulkRadius_pos hf.nonneg hρ
  have hn := isNormal_bulkScale hf hρ
  have e0 : massFlux f = dens f * (bulkCenter f 0 + bulkRadius f * massFlux (bulkScale f)) := by
    unfold massFlux
    rw [integral_rescale hρ (bulkCenter f) hr (fun v => v 0)]
    congr 1
    have e1 : (fun w => (bulkCenter f + bulkRadius f • w) 0 * rescale (bulkCenter f) (bulkRadius f) f w) =
        fun w => bulkCenter f 0 * bulkScale f w + bulkRadius f * (w 0 * bulkScale f w) := by
      funext w
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change _ * bulkScale f w = _
      ring
    rw [e1, integral_add (hn.integrable.const_mul _) ((PressAux.coord_int hn.fin).const_mul _), integral_const_mul, integral_const_mul]
    have e2 : (∫ w, bulkScale f w) = 1 := hn.mass
    rw [e2, mul_one]
  rw [integral_rescale hρ (bulkCenter f) hr (fun v => |v 0 * dens f - massFlux f| * min 1 ‖v - bulkCenter f‖),
    show dens f ^ 2 * bulkRadius f * (∫ z, |z 0 - massFlux (bulkScale f)| * min 1 (bulkRadius f * ‖z‖) * bulkScale f z) =
      dens f * ((dens f * bulkRadius f) * ∫ z, |z 0 - massFlux (bulkScale f)| * min 1 (bulkRadius f * ‖z‖) * bulkScale f z) by ring,
    ← integral_const_mul (dens f * bulkRadius f)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change |(bulkCenter f + bulkRadius f • z) 0 * dens f - massFlux f| * min 1 ‖bulkCenter f + bulkRadius f • z - bulkCenter f‖ *
    bulkScale f z = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, e0]
  have e3 : (bulkCenter f + bulkRadius f • z) 0 * dens f - dens f * (bulkCenter f 0 + bulkRadius f * massFlux (bulkScale f)) =
      (dens f * bulkRadius f) * (z 0 - massFlux (bulkScale f)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e3, abs_mul, abs_of_pos (mul_pos hρ hr)]
  ring

lemma abs_coord_norm (v : Vec3) : |v 0| ≤ ‖v‖ := by
  have h1 : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, norm_sq_vec3]
    linarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  exact le_of_sq_le_sq h1 (norm_nonneg v)

lemma massFlux_first {g : Vec3 → ℝ} (hg : IsNormal g) : |massFlux g| ≤ firstMoment g := by
  unfold massFlux firstMoment
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (tb_norm_int hg.fin) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg v)]
  exact mul_le_mul_of_nonneg_right (abs_coord_norm v) (hg.nonneg v)

/-- The production in the units of the bulk, as a real number. -/
lemma prod_split {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) (hD : entProd f ≠ ⊤) :
    entProd (bulkScale f) ≠ ⊤ ∧ (entProd f).toReal = dens f ^ 2 * bulkRadius f * (entProd (bulkScale f)).toReal := by
  have hr := bulkRadius_pos hf.nonneg hρ
  have hW : 0 < dens f ^ 2 * bulkRadius f := by positivity
  refine ⟨fun h => ?_, ?_⟩
  · rw [entProd_bulkScale hf hρ, h, ENNReal.mul_top (by simpa using hW)] at hD
    exact hD rfl
  · rw [entProd_bulkScale hf hρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hW.le]

lemma quarter {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (h : ε ≤ q ^ 4) : ε ^ (1 / 4 : ℝ) ≤ q ∧ (ε ≤ 1 → Real.sqrt ε ≤ ε ^ (1 / 4 : ℝ)) := by
  constructor
  · calc ε ^ (1 / 4 : ℝ) ≤ (q ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hε.le h (by norm_num)
      _ = q := by rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq.le]; norm_num
  · intro h1
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε h1 (by norm_num)

/-- Without smallness: both integrals are at most `C (ρ² r_b + 𝔇(f))`. -/
lemma much_integrals :
    ∃ C ≥ (1 : ℝ), ∀ f : Vec3 → ℝ, VelFin f → 0 < dens f → entProd f ≠ ⊤ →
      dens f * (∫ v, pairW ‖v - bulkCenter f‖ * f v) ≤ C * (dens f ^ 2 * bulkRadius f + (entProd f).toReal) ∧
      (∫ v, |v 0 * dens f - massFlux f| * min 1 ‖v - bulkCenter f‖ * f v) ≤
        C * (dens f ^ 2 * bulkRadius f + (entProd f).toReal) := by
  obtain ⟨C, hC, hm⟩ := firstMoment_le
  refine ⟨2 * C, by linarith, fun f hf hρ hD => ?_⟩
  have hr := bulkRadius_pos hf.nonneg hρ
  have hn := isNormal_bulkScale hf hρ
  have hW : 0 < dens f ^ 2 * bulkRadius f := by positivity
  have hDb : entProd (bulkScale f) ≠ ⊤ := by
    intro h
    rw [entProd_bulkScale hf hρ, h, ENNReal.mul_top (by simpa using hW)] at hD
    exact hD rfl
  have hDe : (entProd f).toReal = dens f ^ 2 * bulkRadius f * (entProd (bulkScale f)).toReal := by
    rw [entProd_bulkScale hf hρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hW.le]
  have hd0 : 0 ≤ (entProd (bulkScale f)).toReal := ENNReal.toReal_nonneg
  have h1 : firstMoment (bulkScale f) ≤ C * (1 + (entProd (bulkScale f)).toReal) := by
    have h2 := hm _ hn
    rw [← ENNReal.ofReal_toReal hDb, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hd0,
      ← ENNReal.ofReal_mul (by linarith)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have h3 : dens f ^ 2 * bulkRadius f * firstMoment (bulkScale f) ≤ C * (dens f ^ 2 * bulkRadius f + (entProd f).toReal) := by
    rw [hDe]
    calc _ ≤ dens f ^ 2 * bulkRadius f * (C * (1 + (entProd (bulkScale f)).toReal)) := mul_le_mul_of_nonneg_left h1 hW.le
      _ = _ := by ring
  have h0 : 0 ≤ C * (dens f ^ 2 * bulkRadius f + (entProd f).toReal) := by
    have : 0 ≤ (entProd f).toReal := ENNReal.toReal_nonneg
    positivity
  have m0 := firstMoment_nonneg hn.nonneg
  constructor
  · rw [bulk_radial hf hρ pairW]
    have h4 : (∫ z, pairW (bulkRadius f * ‖z‖) * bulkScale f z) ≤ bulkRadius f * firstMoment (bulkScale f) := by
      unfold firstMoment
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (pairW_nonneg (by positivity)) (hn.nonneg z))
        ((tb_norm_int hn.fin).const_mul _) (Eventually.of_forall fun z => ?_)
      change _ ≤ bulkRadius f * (‖z‖ * bulkScale f z)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pairW_le (by positivity)) (hn.nonneg z)
    calc dens f * (dens f * ∫ z, pairW (bulkRadius f * ‖z‖) * bulkScale f z)
        ≤ dens f * (dens f * (bulkRadius f * firstMoment (bulkScale f))) := by gcongr
      _ = dens f ^ 2 * bulkRadius f * firstMoment (bulkScale f) := by ring
      _ ≤ _ := by linarith
  · rw [bulk_transport hf hρ]
    have h5 := massFlux_first hn
    have h4 : (∫ z, |z 0 - massFlux (bulkScale f)| * min 1 (bulkRadius f * ‖z‖) * bulkScale f z) ≤ 2 * firstMoment (bulkScale f) := by
      have i2 : Integrable fun z => ‖z‖ * bulkScale f z + firstMoment (bulkScale f) * bulkScale f z :=
        (tb_norm_int hn.fin).add (hn.integrable.const_mul _)
      have e2 : (∫ z, bulkScale f z) = 1 := hn.mass
      have e3 : (∫ z, (‖z‖ * bulkScale f z + firstMoment (bulkScale f) * bulkScale f z)) = 2 * firstMoment (bulkScale f) := by
        rw [integral_add (tb_norm_int hn.fin) (hn.integrable.const_mul _), integral_const_mul, e2]
        change firstMoment (bulkScale f) + _ = _
        ring
      rw [← e3]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (le_min zero_le_one (by positivity))) (hn.nonneg z)) i2 (Eventually.of_forall fun z => ?_)
      change |z 0 - massFlux (bulkScale f)| * min 1 (bulkRadius f * ‖z‖) * bulkScale f z ≤
        ‖z‖ * bulkScale f z + firstMoment (bulkScale f) * bulkScale f z
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hn.nonneg z)
      calc _ ≤ |z 0 - massFlux (bulkScale f)| * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
        _ ≤ |z 0| + |massFlux (bulkScale f)| := by rw [mul_one]; exact abs_sub _ _
        _ ≤ _ := add_le_add (abs_coord_norm z) h5
    calc _ ≤ dens f ^ 2 * bulkRadius f * (2 * firstMoment (bulkScale f)) := mul_le_mul_of_nonneg_left h4 hW.le
      _ = 2 * (dens f ^ 2 * bulkRadius f * firstMoment (bulkScale f)) := by ring
      _ ≤ _ := by linarith

/-! ### The flux of the mass relative to the wave -/

/-- The density and the flux: with `𝖾` far from the wave and with `𝖾^{1/2}` near it. -/
lemma flux_dev {c : RefList} (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ∀ g : Vec3 → ℝ, VelFin g →
      0 ≤ velEnt g (R.gas t y) ∧ dens g ≤ C * (1 + velEnt g (R.gas t y)) ∧
      |massFlux g - dens g * R.u t y| ≤ C * (1 + velEnt g (R.gas t y)) ∧
      (velEnt g (R.gas t y) ≤ 1 → |massFlux g - dens g * R.u t y| ≤ C * Real.sqrt (velEnt g (R.gas t y))) := by
  obtain ⟨K, hK, h⟩ := point_moments hc
  have hB := hc.one_le_B
  have hKB : K ≤ (1 + c.B) * K := by nlinarith
  refine ⟨(1 + c.B) * K, by linarith, fun ε R t y hR g hg => ?_⟩
  obtain ⟨e0, h1, -, h3⟩ := h ε R t y hR g hg
  have d0 : 0 ≤ dens g := integral_nonneg hg.nonneg
  have h1e : 0 ≤ 1 + velEnt g (R.gas t y) := by linarith
  have hT : 0 ≤ dens g * tempV g := by
    refine mul_nonneg d0 ?_
    unfold tempV
    exact mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v))
  have h2 : K * (1 + velEnt g (R.gas t y)) ≤ (1 + c.B) * K * (1 + velEnt g (R.gas t y)) := mul_le_mul_of_nonneg_right hKB h1e
  have a0 := abs_nonneg (massFlux g - dens g * R.u t y)
  have h1' : dens g + dens g * tempV g + |massFlux g - dens g * R.u t y| ≤ K * (1 + velEnt g (R.gas t y)) := by
    have : dens g * (1 + tempV g) = dens g + dens g * tempV g := by ring
    linarith
  refine ⟨e0, by linarith, by linarith, fun he => ?_⟩
  have hτ : 0 < R.τ t y := hc.m_pos.trans_le hR.box_τ.1
  have hθ : 0 < R.θ t y := hc.m_pos.trans_le hR.box_θ.1
  have hρS : 0 < (R.state t y).ρ := inv_pos.2 hτ
  have hθS : 0 < (R.state t y).θ := hθ
  have hM : VelFin (R.gas t y) := velFin_gas hρS hθS
  -- the wave has the mean velocity `ū`
  have e1 : massFlux (R.gas t y) = dens (R.gas t y) * R.u t y := by
    have h4 : ∫ v, (R.state t y).gas v • v = (R.state t y).ρ • ((R.state t y).u • e1) := integral_maxwellian_smul hθS _
    have h5 : dens (R.gas t y) = (R.state t y).ρ := integral_maxwellian hθS _
    have h6 := congrArg (fun z : Vec3 => z 0) h4
    have i1 : Integrable fun v : Vec3 => (R.state t y).gas v • v := PressAux.vf_smul hM
    have h7 : (∫ v, (R.state t y).gas v • v) 0 = massFlux (R.gas t y) := by
      have := ErrDenseAux.integral_smul_apply i1 0
      rw [this]
      unfold massFlux
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      change (R.state t y).gas v * v 0 = v 0 * (R.state t y).gas v
      ring
    have h8 : ((R.state t y).ρ • ((R.state t y).u • e1) : Vec3) 0 = (R.state t y).ρ * R.u t y := by
      have : (e1 : Vec3) 0 = 1 := by simp [e1, stdBasis]
      simp only [PiLp.smul_apply, smul_eq_mul, this, mul_one]
      rfl
    rw [← h7, h5, ← h8]
    exact h6
  have i0 := PressAux.coord_int hg
  have i1 := PressAux.coord_int hM
  have e2 : massFlux g - dens g * R.u t y = ∫ v, (v 0 - R.u t y) * (g v - R.gas t y v) := by
    have e3 : (fun v : Vec3 => (v 0 - R.u t y) * (g v - R.gas t y v)) =
        fun v => (v 0 * g v - R.u t y * g v) - (v 0 * R.gas t y v - R.u t y * R.gas t y v) := by
      funext v; ring
    have i3 : Integrable fun v : Vec3 => v 0 * g v - R.u t y * g v := i0.sub (hg.integrable.const_mul _)
    have i4 : Integrable fun v : Vec3 => v 0 * R.gas t y v - R.u t y * R.gas t y v := i1.sub (hM.integrable.const_mul _)
    rw [e3, integral_sub i3 i4,
      integral_sub i0 (hg.integrable.const_mul _), integral_sub i1 (hM.integrable.const_mul _), integral_const_mul, integral_const_mul]
    change _ = massFlux g - R.u t y * dens g - (massFlux (R.gas t y) - R.u t y * dens (R.gas t y))
    rw [e1]; ring
  have i2 : Integrable fun v => ang v ^ 2 * |g v - R.gas t y v| := ang_sq_diff_int hρS hθS hg
  rw [e2, ← Real.norm_eq_abs]
  calc _ ≤ ∫ v, (1 + c.B) * (ang v ^ 2 * |g v - R.gas t y v|) := by
        refine norm_integral_le_of_norm_le (i2.const_mul _) (Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h4 := abs_coord_ang v 0
        have h5 := one_le_ang_sq v
        calc |v 0 - R.u t y| ≤ |v 0| + |R.u t y| := abs_sub _ _
          _ ≤ 1 * ang v ^ 2 + c.B * ang v ^ 2 := add_le_add h4 (by nlinarith [hR.box_u])
          _ = _ := by ring
    _ = (1 + c.B) * ∫ v, ang v ^ 2 * |g v - R.gas t y v| := integral_const_mul _ _
    _ ≤ (1 + c.B) * (K * Real.sqrt (velEnt g (R.gas t y))) := mul_le_mul_of_nonneg_left (h3 he) (by linarith)
    _ = _ := by ring

/-! ### The rates -/

lemma b_pos {c : RefList} (hc : c.Good) : 0 < c.b := by
  unfold RefList.b
  exact div_pos hc.ϖ_pos (by norm_num)

lemma b_le {c : RefList} (hc : c.Good) : c.b ≤ 1 / 400 := by
  unfold RefList.b
  linarith [hc.ϖ_le]

/-- `A R²⁴ ≤ C ε^{1/2}` and `A² R²⁴ ≤ C A^{3/2}`. -/
lemma slope_rates {c : RefList} (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      slopeA ε t * radR c.b ε t ^ 24 ≤ C * Real.sqrt ε ∧
      slopeA ε t ^ 2 * radR c.b ε t ^ 24 ≤ C * slopeA ε t ^ (3 / 2 : ℝ) ∧ slopeA ε t ^ 2 ≤ slopeA ε t ^ (3 / 2 : ℝ) := by
  obtain ⟨K, hK, hp⟩ := radius_pow hc
  refine ⟨K, hK, fun ε hε t ht => ?_⟩
  have hA := slopeA_pos hε.1 t
  have hAe := slopeA_le hε.1 t
  have hA1 := hAe.trans hε.2
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h1 : radR c.b ε t ^ 24 ≤ K * slopeA ε t ^ (-(1 / 2) : ℝ) := by
    refine (hp ε hε t ht 24 (by decide)).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact Real.rpow_le_rpow_of_exponent_ge hA hA1 (by norm_num)
  have e1 : slopeA ε t * slopeA ε t ^ (-(1 / 2) : ℝ) = slopeA ε t ^ (1 / 2 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (slopeA ε t)]
    rw [← Real.rpow_add hA]; norm_num
  have e2 : slopeA ε t ^ 2 * slopeA ε t ^ (-(1 / 2) : ℝ) = slopeA ε t ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (slopeA ε t) 2, ← Real.rpow_add hA]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ slopeA ε t * (K * slopeA ε t ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left h1 hA.le
      _ = K * slopeA ε t ^ (1 / 2 : ℝ) := by rw [← e1]; ring
      _ ≤ K * Real.sqrt ε := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.le hAe (by norm_num)) hK0
  · calc _ ≤ slopeA ε t ^ 2 * (K * slopeA ε t ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by rw [← e2]; ring
  · rw [← Real.rpow_natCast (slopeA ε t) 2]
    exact Real.rpow_le_rpow_of_exponent_ge hA hA1 (by norm_num)

/-! ### All terms except for the pressure -/

/-- The balance at one point before the cases: `𝖳` in terms of the pressure, the entropy flux and the two integrals. -/
lemma point_terms {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ∀ f : Vec3 → ℝ, VelFin f → entProd f ≠ ⊤ →
      pointT R χ₁ χ₄ δ₂ c.b ε t y f - R.θ t y * (entProd f).toReal ≤
        -(R.a t y * pressZ (R.τ t y) (R.ent t y) f) + C * R.a t y * (dens f * |entFlux f|) - 3 / 4 * R.θ t y * (entProd f).toReal +
          C * R.a t y ^ 2 * radR c.b ε t ^ 6 * (dens f * ∫ v, pairW ‖v - bulkCenter f‖ * f v) +
          C * R.rs ε t y * radR c.b ε t ^ 3 * dens f +
          C * R.rr t y * radR c.b ε t ^ 4 * (∫ v, |v 0 * dens f - massFlux f| * min 1 ‖v - bulkCenter f‖ * f v) +
          |massFlux f - dens f * R.u t y| * |R.r₀ t y| := by
  obtain ⟨C₁, hC₁, hq⟩ := quadForm_upper hc h₁ h₄ hδ
  obtain ⟨C₂, hC₂, hd⟩ := deriv_upper hc h₁ h₄ hδ
  have hC := hc.one_le_C
  refine ⟨c.C + 64 * C₁ + C₂, by linarith, fun ε R t y hR f hf hD => ?_⟩
  obtain ⟨-, -, q1⟩ := hq ε R t y hR f hf
  have q2 := collision_upper hc h₁ h₄ hδ ε R t y hR hf hD
  have q3 := hd ε R t y hR f hf (bulkCenter f)
  have q4 := pair_integral hf (bulkCenter f)
  have ha := hR.a_nonneg
  have hr0 : 0 ≤ radR c.b ε t := zero_le_one.trans (one_le_radR (b_pos hc) ⟨hR.ε_pos, hR.ε_le⟩ hR.t_nonneg)
  have hρ : 0 ≤ dens f := integral_nonneg hf.nonneg
  have hrr := R.rr_nonneg t y
  have hrs : 0 ≤ R.rs ε t y := add_nonneg hrr (mul_nonneg ha (slopeA_pos hR.ε_pos t).le)
  set I₁ := ∫ v, pairW ‖v - bulkCenter f‖ * f v with hI₁
  set I₂ := ∫ v, |v 0 * dens f - massFlux f| * min 1 ‖v - bulkCenter f‖ * f v with hI₂
  have i1 : 0 ≤ I₁ := integral_nonneg fun v => mul_nonneg (pairW_nonneg (norm_nonneg _)) (hf.nonneg v)
  have i2 : 0 ≤ I₂ := integral_nonneg fun v =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (le_min zero_le_one (norm_nonneg _))) (hf.nonneg v)
  have hb : |R.b t y| ≤ c.C * R.a t y := by
    have := hR.slopes
    linarith [abs_nonneg (deriv (R.τ t) y), abs_nonneg (R.r₀ t y)]
  have t1 : dens f * R.b t y * entFlux f ≤ c.C * R.a t y * (dens f * |entFlux f|) := by
    calc _ ≤ |dens f * R.b t y * entFlux f| := le_abs_self _
      _ = |R.b t y| * (dens f * |entFlux f|) := by rw [abs_mul, abs_mul, abs_of_nonneg hρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  have t2 : quadForm (R.θ t y) (phiII R χ₁ χ₄ δ₂ c.b ε t y) f ≤ 64 * C₁ * R.a t y ^ 2 * radR c.b ε t ^ 6 * (dens f * I₁) := by
    refine q1.trans ?_
    calc _ ≤ C₁ * R.a t y ^ 2 * radR c.b ε t ^ 6 * (64 * dens f * I₁) := mul_le_mul_of_nonneg_left q4 (by positivity)
      _ = _ := by ring
  have t3 := (neg_abs_le (∫ v, f v * phiIIDeriv R χ₁ χ₄ δ₂ c.b ε t y (fun v => v 0 * dens f - massFlux f) v))
  have t4 : -((massFlux f - dens f * R.u t y) * R.r₀ t y) ≤ |massFlux f - dens f * R.u t y| * |R.r₀ t y| := by
    rw [← abs_mul]; exact neg_le_of_neg_le (by simpa using neg_abs_le ((massFlux f - dens f * R.u t y) * R.r₀ t y))
  rw [pointT_eq]
  have m1 : c.C * R.a t y * (dens f * |entFlux f|) ≤ (c.C + 64 * C₁ + C₂) * R.a t y * (dens f * |entFlux f|) := by
    gcongr; linarith
  have m2 : 64 * C₁ * R.a t y ^ 2 * radR c.b ε t ^ 6 * (dens f * I₁) ≤
      (c.C + 64 * C₁ + C₂) * R.a t y ^ 2 * radR c.b ε t ^ 6 * (dens f * I₁) := by
    gcongr; linarith
  have m3 : C₂ * R.rs ε t y * radR c.b ε t ^ 3 * dens f ≤ (c.C + 64 * C₁ + C₂) * R.rs ε t y * radR c.b ε t ^ 3 * dens f := by
    gcongr; linarith
  have m4 : C₂ * R.rr t y * radR c.b ε t ^ 4 * I₂ ≤ (c.C + 64 * C₁ + C₂) * R.rr t y * radR c.b ε t ^ 4 * I₂ := by
    gcongr; linarith
  linarith only [t1, t2, t3, t4, q2, q3, m1, m2, m3, m4]

end OffAux

end GasFollowsEuler
