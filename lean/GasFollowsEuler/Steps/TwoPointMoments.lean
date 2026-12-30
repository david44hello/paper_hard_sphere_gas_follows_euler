-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointDefs

import GasFollowsEuler.Steps.TwoMacro

import GasFollowsEuler.Steps.TwoPressAux

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound: what is used of the entropy at one point

The inequalities (10.5), and the compact set for a gas near the wave.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma pm_inBox {c : RefList} (hc : c.Good) {ε : ℝ} {R : Ref} {t y : ℝ} (h : AdmAt c ε R t y) :
    (R.state t y).InBox (min c.m c.B⁻¹) (max c.B c.m⁻¹) := by
  have hm := hc.m_pos
  have hτ : 0 < R.τ t y := hm.trans_le h.box_τ.1
  refine ⟨(min_le_right _ _).trans (inv_anti₀ hτ h.box_τ.2), (inv_anti₀ hm h.box_τ.1).trans (le_max_right _ _),
    h.box_u.trans (le_max_left _ _), (min_le_left _ _).trans h.box_θ.1, h.box_θ.2.trans (le_max_left _ _)⟩

private lemma pm_pos {c : RefList} (hc : c.Good) : 0 < min c.m c.B⁻¹ :=
  lt_min hc.m_pos (inv_pos.2 (by linarith [hc.one_le_B]))

/-- (10.5). The constant depends only on the list. -/
theorem point_moments {c : RefList} (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ∀ g : Vec3 → ℝ, VelFin g →
      0 ≤ velEnt g (R.gas t y) ∧
      dens g * (1 + tempV g) + |massFlux g - dens g * R.u t y| ≤ C * (1 + velEnt g (R.gas t y)) ∧
      bulkRadius g ≤ C * Real.sqrt (tempV g) ∧
      (velEnt g (R.gas t y) ≤ 1 → (∫ v, ang v ^ 2 * |g v - R.gas t y v|) ≤ C * Real.sqrt (velEnt g (R.gas t y))) := by
  obtain ⟨K, hK, h⟩ := moment_le (B := max c.B c.m⁻¹) (pm_pos hc)
  have hB := hc.one_le_B
  have hK0 : 0 < K := by linarith
  refine ⟨(3 + c.B) * K + 4, by nlinarith, fun ε R t y hR g hg => ?_⟩
  have hbox := pm_inBox hc hR
  obtain ⟨h1, h2, -⟩ := h _ hbox g hg
  have e0 : 0 ≤ velEnt g (R.gas t y) := (integrable_velEnt (pm_pos hc) hbox hg).2.1
  change _ ≤ K * (velEnt g (R.gas t y) + Real.sqrt (velEnt g (R.gas t y))) at h1
  change _ ≤ K * (1 + velEnt g (R.gas t y)) at h2
  rw [wInt_two] at h1
  change (∫ v, ang v ^ 2 * |g v - R.gas t y v|) ≤ _ at h1
  set e := velEnt g (R.gas t y) with he
  set A := ∫ v, ang v ^ 2 * g v with hA
  have hq0 := Real.sqrt_nonneg e
  have hg0 := hg.nonneg
  have i2 : Integrable fun v => ang v ^ 2 * g v := velFin_int hg (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  have hA0 : 0 ≤ A := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg0 v)
  have d0 : 0 ≤ dens g := integral_nonneg hg0
  have d1 : dens g ≤ A := integral_mono hg.integrable i2 fun v => by
    have := one_le_ang_sq v
    have := hg0 v
    change g v ≤ ang v ^ 2 * g v
    nlinarith
  have d2 : dens g * tempV g ≤ A := by
    rcases d0.eq_or_lt with hd | hd
    · rw [← hd, zero_mul]; exact hA0
    · have h3 := energy_split hg hd 0
      have h4 : (∫ v, ‖v - 0‖ ^ 2 * g v) ≤ A := by
        refine integral_mono (velFin_int hg (φ := fun v => ‖v - 0‖ ^ 2) (by fun_prop) zero_le_one fun v => ?_) i2 fun v => ?_
        · rw [sub_zero, one_mul, abs_of_nonneg (sq_nonneg _), ang_sq]; linarith
        · refine mul_le_mul_of_nonneg_right ?_ (hg0 v)
          rw [sub_zero, ang_sq]; linarith
      have h5 : 0 ≤ dens g * ‖meanV g - 0‖ ^ 2 := mul_nonneg d0 (sq_nonneg _)
      have h6 : 0 ≤ dens g * tempV g := by
        refine mul_nonneg d0 ?_
        unfold tempV
        exact mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg0 v))
      nlinarith
  have d3 : |massFlux g - dens g * R.u t y| ≤ (1 + c.B) * A := by
    have i0 : Integrable fun v : Vec3 => v 0 * g v :=
      velFin_int hg (φ := fun v : Vec3 => v 0) (by fun_prop) zero_le_one fun v => abs_coord_ang v 0
    have h3 : massFlux g - dens g * R.u t y = ∫ v, (v 0 * g v - R.u t y * g v) := by
      rw [integral_sub i0 (hg.integrable.const_mul _), integral_const_mul]
      unfold massFlux dens
      ring
    rw [h3, hA, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i2.const_mul _) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hg0 v), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 v)
    have h4 := abs_coord_ang v 0
    have h5 := one_le_ang_sq v
    have h6 := hR.box_u
    calc |v 0 - R.u t y| ≤ |v 0| + |R.u t y| := abs_sub _ _
      _ ≤ 1 * ang v ^ 2 + c.B * ang v ^ 2 := add_le_add h4 (by nlinarith)
      _ = (1 + c.B) * ang v ^ 2 := by ring
  refine ⟨e0, ?_, ?_, fun h1e => ?_⟩
  · calc dens g * (1 + tempV g) + |massFlux g - dens g * R.u t y| ≤ (A + A) + (1 + c.B) * A := by
          refine add_le_add ?_ d3
          rw [mul_add, mul_one]; exact add_le_add d1 d2
      _ = (3 + c.B) * A := by ring
      _ ≤ (3 + c.B) * (K * (1 + e)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ ((3 + c.B) * K + 4) * (1 + e) := by nlinarith
  · have hs := Real.sqrt_nonneg (tempV g)
    rcases d0.eq_or_lt with hd | hd
    · rw [bulkRadius_eq_zero hg0 hd.symm]
      positivity
    · refine (PressAux.radius_le_temp hg hd).trans (mul_le_mul_of_nonneg_right ?_ hs)
      have : 0 < (3 + c.B) * K := by positivity
      linarith
  · have h3 : e ≤ Real.sqrt e := by
      have h4 := Real.sq_sqrt e0
      have h5 : Real.sqrt e ≤ 1 := Real.sqrt_le_one.2 h1e
      nlinarith
    calc (∫ v, ang v ^ 2 * |g v - R.gas t y v|) ≤ K * (e + Real.sqrt e) := h1
      _ ≤ (2 * K) * Real.sqrt e := by nlinarith
      _ ≤ ((3 + c.B) * K + 4) * Real.sqrt e := mul_le_mul_of_nonneg_right (by nlinarith) hq0

/-- If the gas is near the wave, its density and its radius are in a compact set. -/
theorem near_box {c : RefList} (hc : c.Good) :
    ∃ κ₀ ∈ Ioc (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ∀ g : Vec3 → ℝ, VelFin g → NearWave κ₀ R t y g →
        K⁻¹ ≤ dens g ∧ dens g ≤ K ∧ K⁻¹ ≤ bulkRadius g ∧ bulkRadius g ≤ K ∧ ‖bulkCenter g‖ ≤ K ∧
          K⁻¹ ≤ tempV g ∧ tempV g ≤ K := by
  obtain ⟨κ, hκ, K, hK, h⟩ := near_params (B := max c.B c.m⁻¹) (pm_pos hc)
  refine ⟨κ / 2, ⟨half_pos hκ.1, by linarith [hκ.2, hκ.1]⟩, K, hK, fun ε R t y hR g hg hn => ?_⟩
  have h1 : velEnt g (R.state t y).gas < κ := lt_of_le_of_lt hn (half_lt_self hκ.1)
  obtain ⟨a1, a2, a3, a4, -⟩ := h _ (pm_inBox hc hR) g hg h1
  exact ⟨a1.1, a1.2, a2.1, a2.2, a3, a4.1, a4.2⟩

end GasFollowsEuler
