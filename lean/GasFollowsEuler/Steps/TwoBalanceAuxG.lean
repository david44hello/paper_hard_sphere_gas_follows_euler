-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBalanceAuxF

import Mathlib.Tactic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the correction and the error of a gas near the wave
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

variable {c : RefList} {δ₁ ε p W t : ℝ} {J : Set ℝ} {R : Ref} {g : Phase → ℝ} {Yc : ℝ → ℝ}

/-- `∫ M̄ φ dv` is small, because without the cut-off it is zero. -/
lemma gas_phi (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) {δ₂ : ℝ}
    (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ε ≤ ε₁ →
      |∫ v, R.gas t y v * phiII R χ₁ χ₄ δ₂ c.b ε t y v| ≤ C * R.a t y * ε ^ (1 / 4 : ℝ) := by
  obtain ⟨hb, hb4, -⟩ := b_bounds hc
  have hb1 : c.b ≤ 1 := by linarith
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hC := hc.one_le_C
  set α : ℝ := 1 / (4 * c.b) with hα
  have hα0 : 0 < α := by positivity
  obtain ⟨C₁, hC₁, e₁⟩ := ErrAux.std_cutAt_small h₁.toIsLinSolution hα0.le
  obtain ⟨C₄, hC₄, e₄⟩ := ErrAux.std_cutAt_small h₄.toIsLinSolution hα0.le
  have hδ0 := hδ.1
  have hε₁ : 0 < δ₂ ^ (1 / c.b) := Real.rpow_pos_of_pos hδ0 _
  refine ⟨δ₂ ^ (1 / c.b), ⟨hε₁, Real.rpow_le_one hδ0.le hδ.2.le (by positivity)⟩,
    1 + c.m⁻¹ * (c.B * C₁ + c.C * C₄) * δ₂ ^ (-α), ?_, fun ε R t y h hε => ?_⟩
  · have : 0 ≤ c.m⁻¹ * (c.B * C₁ + c.C * C₄) * δ₂ ^ (-α) := by positivity
    linarith
  have hεI : ε ∈ Ioc (0 : ℝ) 1 := ⟨h.ε_pos, h.ε_le⟩
  have hA := slopeA_pos h.ε_pos t
  have hAε := slopeA_le h.ε_pos t
  have hR := (radR_bounds hb hb1 hεI h.t_nonneg).1
  have hAb : 0 < slopeA ε t ^ (-c.b) := Real.rpow_pos_of_pos hA _
  -- the radius is at least one
  have hρ1 : 1 ≤ δ₂ * radR c.b ε t := by
    have h1 : slopeA ε t ^ c.b ≤ δ₂ := by
      calc _ ≤ (δ₂ ^ (1 / c.b)) ^ c.b := Real.rpow_le_rpow hA.le (hAε.trans hε) hb.le
        _ = δ₂ := by rw [← Real.rpow_mul hδ0.le, one_div, inv_mul_cancel₀ hb.ne', Real.rpow_one]
    calc (1 : ℝ) = slopeA ε t ^ c.b * slopeA ε t ^ (-c.b) := by rw [← Real.rpow_add hA]; simp
      _ ≤ δ₂ * radR c.b ε t := mul_le_mul h1 hR hAb.le hδ0.le
  have hρα : (δ₂ * radR c.b ε t) ^ (-α) ≤ δ₂ ^ (-α) * ε ^ (1 / 4 : ℝ) := by
    have hR0 := radR_pos hb hεI h.t_nonneg
    rw [Real.mul_rpow hδ0.le hR0.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hδ0.le _)
    calc _ ≤ (slopeA ε t ^ (-c.b)) ^ (-α) := Real.rpow_le_rpow_of_nonpos hAb hR (by linarith)
      _ = slopeA ε t ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul hA.le]; congr 1; rw [hα]; field_simp
      _ ≤ _ := Real.rpow_le_rpow hA.le hAε (by norm_num)
  have hθ : 0 < R.θ t y := hm.trans_le h.box_θ.1
  have hτ : 0 < R.τ t y := hm.trans_le h.box_τ.1
  have ha := h.a_nonneg
  have hsθ : Real.sqrt (R.θ t y) ≤ c.B := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, h.box_θ.2.trans ?_⟩
    nlinarith
  have hba : |R.b t y| ≤ c.C * R.a t y := by
    linarith [h.slopes, abs_nonneg (deriv (R.τ t) y), abs_nonneg (R.r₀ t y)]
  obtain ⟨i₁, b₁⟩ := e₁ _ hρ1
  obtain ⟨i₄, b₄⟩ := e₄ _ hρ1
  have key : (∫ v, R.gas t y v * phiII R χ₁ χ₄ δ₂ c.b ε t y v) =
      (R.τ t y)⁻¹ * (-(Real.sqrt (R.θ t y) * R.a t y) * (∫ z, stdGas z * cutAt (δ₂ * radR c.b ε t) χ₁ z) -
        R.b t y * ∫ z, stdGas z * cutAt (δ₂ * radR c.b ε t) χ₄ z) := by
    have h1 := ErrAux.integral_gas_comp (ρ := (R.τ t y)⁻¹) (u := R.u t y) hθ (fun w =>
      -(Real.sqrt (R.θ t y) * R.a t y * cutAt (δ₂ * radR c.b ε t) χ₁ w) - R.b t y * cutAt (δ₂ * radR c.b ε t) χ₄ w)
    have h2 : (∫ v, R.gas t y v * phiII R χ₁ χ₄ δ₂ c.b ε t y v) = _ := h1
    rw [h2]
    congr 1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i₁.const_mul _) (i₄.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  rw [key, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
  have hρ0 : 0 ≤ (δ₂ * radR c.b ε t) ^ (-α) := Real.rpow_nonneg (by linarith) _
  have hδα : 0 ≤ δ₂ ^ (-α) := Real.rpow_nonneg hδ0.le _
  have hε4 : 0 ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg h.ε_pos.le _
  have s1 : |-(Real.sqrt (R.θ t y) * R.a t y) * (∫ z, stdGas z * cutAt (δ₂ * radR c.b ε t) χ₁ z) -
        R.b t y * ∫ z, stdGas z * cutAt (δ₂ * radR c.b ε t) χ₄ z| ≤
      c.B * R.a t y * (C₁ * (δ₂ * radR c.b ε t) ^ (-α)) + c.C * R.a t y * (C₄ * (δ₂ * radR c.b ε t) ^ (-α)) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hsθ ha) b₁ (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hba b₄ (abs_nonneg _) (by positivity)
  calc _ ≤ c.m⁻¹ * (c.B * R.a t y * (C₁ * (δ₂ * radR c.b ε t) ^ (-α)) + c.C * R.a t y * (C₄ * (δ₂ * radR c.b ε t) ^ (-α))) :=
        mul_le_mul (inv_anti₀ hm h.box_τ.1) s1 (abs_nonneg _) (by positivity)
    _ = c.m⁻¹ * (c.B * C₁ + c.C * C₄) * R.a t y * (δ₂ * radR c.b ε t) ^ (-α) := by ring
    _ ≤ c.m⁻¹ * (c.B * C₁ + c.C * C₄) * R.a t y * (δ₂ ^ (-α) * ε ^ (1 / 4 : ℝ)) := by gcongr
    _ = c.m⁻¹ * (c.B * C₁ + c.C * C₄) * δ₂ ^ (-α) * R.a t y * ε ^ (1 / 4 : ℝ) := by ring
    _ ≤ _ := by gcongr; linarith

/-- The bound for `∫ g φ dv` at one point. -/
lemma phi_point (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) {δ₂ : ℝ}
    (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) {κ₀ : ℝ} (hκ : κ₀ ∈ Ioc (0 : ℝ) 1) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ε ≤ ε₁ → ∀ g : Vec3 → ℝ, VelFin g →
      (velEnt g (R.gas t y) ≤ κ₀ → |∫ v, g v * phiII R χ₁ χ₄ δ₂ c.b ε t y v| ≤
        C * (R.a t y * radR c.b ε t) * Real.sqrt (velEnt g (R.gas t y)) + C * R.a t y * ε ^ (1 / 4 : ℝ)) ∧
      (κ₀ < velEnt g (R.gas t y) → |∫ v, g v * phiII R χ₁ χ₄ δ₂ c.b ε t y v| ≤
        C * (slopeA ε t * radR c.b ε t ^ 3) * velEnt g (R.gas t y)) := by
  obtain ⟨hb, hb4, -⟩ := b_bounds hc
  obtain ⟨ε₁, hε₁, C₁, hC₁, k₁⟩ := gas_phi hc h₁ h₄ hδ
  obtain ⟨C₂, hC₂, k₂⟩ := phiII_bounds hc h₁ h₄ hδ
  obtain ⟨C₃, hC₃, k₃⟩ := point_moments hc
  have hC := hc.one_le_C
  have hκ0 := hκ.1
  have hκi : 1 ≤ κ₀⁻¹ := (one_le_inv₀ hκ0).2 hκ.2
  refine ⟨ε₁, hε₁, C₁ + C₂ * C₃ + C₂ * c.C * (C₃ * (κ₀⁻¹ + 1)), ?_, fun ε R t y h hε g hg => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have : 0 ≤ C₂ * C₃ + C₂ * c.C * (C₃ * (κ₀⁻¹ + 1)) := by positivity
    linarith
  all_goals
    have hεI : ε ∈ Ioc (0 : ℝ) 1 := ⟨h.ε_pos, h.ε_le⟩
    have hR1 := one_le_radR hb hεI h.t_nonneg
    have hA := slopeA_pos h.ε_pos t
    have ha := h.a_nonneg
    have hε4 : 0 ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg h.ε_pos.le _
    obtain ⟨-, hφ, -⟩ := k₂ ε R t y h
    obtain ⟨he0, hmom, -, hdiff⟩ := k₃ ε R t y h g hg
    have hbig : 0 ≤ C₂ * c.C * (C₃ * (κ₀⁻¹ + 1)) := by positivity
  · -- near the wave
    have hd := hdiff (he.trans hκ.2)
    obtain ⟨pg, hpg, Wg, hWg⟩ := hg
    have hphim : Continuous (phiII R χ₁ χ₄ δ₂ c.b ε t y) :=
      ErrAux.continuous_corrector h₁.smooth.continuous h₄.smooth.continuous _ _ _ _ _
    have hM := adm_inBox hc h
    have hMi : Integrable fun v => R.gas t y v * phiII R χ₁ χ₄ δ₂ c.b ε t y v := by
      refine (gas_integrable (box_pos hc).1 hM).mul_bdd (c := C₂ * R.a t y * radR c.b ε t ^ 3) hphim.aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs]
      refine (hφ v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (le_min (ang_pos v).le (by linarith)) (min_le_right _ _) 3
    have hgi : Integrable fun v => g v * phiII R χ₁ χ₄ δ₂ c.b ε t y v := by
      have hgint : Integrable g := VelFin.integrable ⟨pg, hpg, Wg, hWg⟩
      refine hgint.mul_bdd (c := C₂ * R.a t y * radR c.b ε t ^ 3) hphim.aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs]
      refine (hφ v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (le_min (ang_pos v).le (by linarith)) (min_le_right _ _) 3
    -- the integrability of the difference with the weight
    have hdi : Integrable fun v => ang v ^ 2 * |g v - R.gas t y v| := by
      set W' := max Wg 1 with hW'
      have hg' : VelAdm pg W' g := ⟨hWg.meas, hWg.nonneg, hWg.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
      have i1 := (EntAux.adm_moment hpg (by positivity) hg' (k := fun v => ang v ^ 2) (K := 1) zero_le_one
        (EntAux.ang_meas.pow_const 2) (fun v => by rw [abs_of_nonneg (by positivity), one_mul])).1
      have i2 : Integrable fun v => ang v ^ 2 * R.gas t y v := by
        obtain ⟨K, hK, hKb⟩ := gas_upper (box_pos hc).1 (box_pos hc).2 (k := 7) (by norm_num)
        have hpos := fun v => gas_pos (box_pos hc).1 hM v
        refine (bnd_int (C := K) (q := 5) (by norm_num) ((EntAux.ang_meas.pow_const 2).mul (gas_meas _))
          (Eventually.of_forall fun v => ?_)).1
        change |ang v ^ 2 * (R.state t y).gas v| ≤ _
        rw [abs_of_nonneg (mul_nonneg (by positivity) (hpos v).le)]
        calc _ ≤ ang v ^ 2 * (K * ang v ^ (-7 : ℝ)) := by gcongr; exact hKb _ hM v
          _ = K * (ang v ^ 2 * ang v ^ (-7 : ℝ)) := by ring
          _ = _ := by rw [ang_sq_mul_rpow]; norm_num
      have i3 := (i1.sub i2).norm
      refine i3.congr (Eventually.of_forall fun v => ?_)
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ang v ^ 2)]
    have hsplit : (∫ v, g v * phiII R χ₁ χ₄ δ₂ c.b ε t y v) =
        (∫ v, (g v - R.gas t y v) * phiII R χ₁ χ₄ δ₂ c.b ε t y v) + ∫ v, R.gas t y v * phiII R χ₁ χ₄ δ₂ c.b ε t y v := by
      rw [← integral_add ?_ hMi]
      · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only; ring
      · refine (hgi.sub hMi).congr (Eventually.of_forall fun v => ?_)
        simp only [Pi.sub_apply]; ring
    have hfirst : |∫ v, (g v - R.gas t y v) * phiII R χ₁ χ₄ δ₂ c.b ε t y v| ≤
        C₂ * (R.a t y * radR c.b ε t) * (C₃ * Real.sqrt (velEnt g (R.gas t y))) := by
      calc _ ≤ ∫ v, C₂ * (R.a t y * radR c.b ε t) * (ang v ^ 2 * |g v - R.gas t y v|) := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (hdi.const_mul _) (Eventually.of_forall fun v => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : min (ang v) (radR c.b ε t) ^ 3 ≤ radR c.b ε t * ang v ^ 2 := by
              have h2 : 0 ≤ min (ang v) (radR c.b ε t) := le_min (ang_pos v).le (by linarith)
              calc _ = min (ang v) (radR c.b ε t) * min (ang v) (radR c.b ε t) ^ 2 := by ring
                _ ≤ _ := mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ h2 (min_le_left _ _) 2) (by positivity) (by linarith)
            calc _ ≤ |g v - R.gas t y v| * (C₂ * R.a t y * (radR c.b ε t * ang v ^ 2)) := by
                  refine mul_le_mul_of_nonneg_left ((hφ v).trans ?_) (abs_nonneg _)
                  exact mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = _ := by ring
        _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left hd (by positivity)
    rw [hsplit]
    have hs0 := Real.sqrt_nonneg (velEnt g (R.gas t y))
    have haR : 0 ≤ R.a t y * radR c.b ε t := mul_nonneg ha (by linarith)
    calc _ ≤ C₂ * (R.a t y * radR c.b ε t) * (C₃ * Real.sqrt (velEnt g (R.gas t y))) + C₁ * R.a t y * ε ^ (1 / 4 : ℝ) :=
          (abs_add_le _ _).trans (add_le_add hfirst (k₁ ε R t y h hε))
      _ = (C₂ * C₃) * (R.a t y * radR c.b ε t) * Real.sqrt (velEnt g (R.gas t y)) + C₁ * R.a t y * ε ^ (1 / 4 : ℝ) := by ring
      _ ≤ _ := by
          have : 0 ≤ C₂ * C₃ := by positivity
          gcongr <;> linarith
  · -- not near
    have hρ0 : 0 ≤ dens g := integral_nonneg hg.nonneg
    have hT : 0 ≤ tempV g := by
      unfold tempV
      refine mul_nonneg (inv_nonneg.mpr (by linarith)) (integral_nonneg fun v => mul_nonneg (by positivity) (hg.nonneg v))
    have hρ : dens g ≤ C₃ * (κ₀⁻¹ + 1) * velEnt g (R.gas t y) := by
      have h1 : dens g ≤ C₃ * (1 + velEnt g (R.gas t y)) := by
        have : 0 ≤ dens g * tempV g := mul_nonneg hρ0 hT
        linarith [hmom, abs_nonneg (massFlux g - dens g * R.u t y)]
      have h2 : 1 ≤ κ₀⁻¹ * velEnt g (R.gas t y) := by
        rw [← div_eq_inv_mul, one_le_div hκ0]; exact he.le
      calc _ ≤ C₃ * (κ₀⁻¹ * velEnt g (R.gas t y) + velEnt g (R.gas t y)) := h1.trans (by gcongr)
        _ = _ := by ring
    calc _ ≤ ∫ v, C₂ * R.a t y * radR c.b ε t ^ 3 * g v := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hg.integrable.const_mul _) (Eventually.of_forall fun v => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg v), mul_comm]
          refine mul_le_mul_of_nonneg_right ((hφ v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (hg.nonneg v)
          exact pow_le_pow_left₀ (le_min (ang_pos v).le (by linarith)) (min_le_right _ _) 3
      _ = C₂ * R.a t y * radR c.b ε t ^ 3 * dens g := integral_const_mul _ _
      _ ≤ C₂ * (c.C * slopeA ε t) * radR c.b ε t ^ 3 * (C₃ * (κ₀⁻¹ + 1) * velEnt g (R.gas t y)) := by
          have := h.a_le
          have : 0 < radR c.b ε t := by linarith
          gcongr
      _ = C₂ * c.C * (C₃ * (κ₀⁻¹ + 1)) * (slopeA ε t * radR c.b ε t ^ 3) * velEnt g (R.gas t y) := by ring
      _ ≤ _ := by
          have : 0 < radR c.b ε t := by linarith
          have : 0 ≤ C₂ * C₃ := by positivity
          gcongr; linarith

end TwoBal

end GasFollowsEuler
