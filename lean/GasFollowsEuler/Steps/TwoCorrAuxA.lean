-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoRef

public import GasFollowsEuler.Steps.CorrLinear

public import GasFollowsEuler.Steps.CorrCancel

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the correction of an admissible reference

The lemmas of Part I on the cut-off, now for every radius `ρ ≥ δ` with a fixed number `δ > 0`, and the bounds of the reference at a point.
-/

namespace GasFollowsEuler.CorrTwo

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux

open scoped ENNReal Topology

/-- The correction for the reference `F` at `(t, y)` with any radius `ρ`. -/
noncomputable def cor (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ρ t y : ℝ) (v : Vec3) : ℝ :=
  corrector χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) (F.u t y) v

lemma cutN_le_const₂ {m ρ : ℝ} (hm : 0 ≤ m) (hρ : 0 < ρ) (w : Vec3) : cutN m ρ w ≤ (1 + 2 * ρ) ^ m := by
  unfold cutN
  split_ifs with h
  · have h1 := ang_le_one_add w
    exact Real.rpow_le_rpow (ang_pos w).le (by linarith) hm
  · positivity

/-- All functions in the derivative of the cut-off function are bounded by `⟨w⟩^m` on its support. -/
lemma cut_bounds₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) :
    ∃ K ≥ (1 : ℝ), ∀ ρ ≥ δ, ∀ w, |χ w| ≤ K * ang w ^ m ∧ |cutAt ρ χ w| ≤ K * cutN m ρ w ∧
      |cutDir ρ χ w w| ≤ K * cutN m ρ w ∧ |cutDir ρ χ w e1| ≤ K * cutN m ρ w ∧
      |cutG ρ χ w| ≤ (if ρ ≤ ‖w‖ then K * cutN m ρ w else 0) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨E, hE1, hE⟩ := cutEta_deriv_bound
  have hC0 : 0 ≤ C := by
    have h1 := (hC 0).1
    have h2 := (abs_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos (ang_pos _) _)
  have hEC : 0 ≤ E * C := by positivity
  set N := 8 + 8 / δ with hNdef
  have hN0 : 0 < N := by positivity
  have hN8 : 8 ≤ N := by have : 0 < 8 / δ := by positivity
                         linarith
  have hNd : 8 / δ ≤ N := by linarith
  have hENC : 0 ≤ E * N * C := by positivity
  refine ⟨E * N * C + C + 1, by linarith, fun ρ hρ w => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hp : 0 ≤ ang w ^ m := Real.rpow_nonneg (ang_pos w).le _
  have hcN := cutN_nonneg m ρ w
  obtain ⟨hc1, hc2, hc3⟩ := hC w
  have hq1 : ‖w‖ ≤ 2 * ρ → |2 * ‖w‖ ^ 2 / ρ ^ 2| ≤ N := by
    intro hw
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : ‖w‖ ^ 2 ≤ (2 * ρ) ^ 2 := by gcongr
    have h2 : 8 * ρ ^ 2 ≤ N * ρ ^ 2 := by gcongr
    linarith
  have hq2 : ‖w‖ ≤ 2 * ρ → |2 * inner ℝ w w / ρ ^ 2| ≤ N := by
    intro hw
    rw [real_inner_self_eq_norm_sq]
    exact hq1 hw
  have hq3 : ‖w‖ ≤ 2 * ρ → |2 * inner ℝ w e1 / ρ ^ 2| ≤ N := by
    intro hw
    have h1 : |inner ℝ w e1| ≤ ‖w‖ := by
      simpa [e1_norm] using abs_real_inner_le_norm w e1
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ρ ^ 2), div_le_iff₀ (by positivity)]
    simp only [abs_two]
    have h2 : 8 * ρ ≤ N * ρ ^ 2 := by
      have h3 : 8 ≤ 8 / δ * ρ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      calc 8 * ρ ≤ 8 / δ * ρ * ρ := by gcongr
        _ = 8 / δ * ρ ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hfe : |fderiv ℝ χ w e1| ≤ C * ang w ^ m := by
    have h1 := (fderiv ℝ χ w).le_opNorm e1
    rw [e1_norm, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans hc2
  have hdrop : (if ρ ≤ ‖w‖ then E * N * C * cutN m ρ w else 0) ≤ E * N * C * cutN m ρ w := by
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hc1.trans ?_
    gcongr
    linarith
  · rw [cutAt_eq hρ0]
    refine (cutEta_mul_le hρ0 hc1).trans ?_
    gcongr
    linarith
  · unfold cutDir
    refine (abs_add_le _ _).trans ?_
    have h1 := (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq2).trans hdrop
    have h2 := cutEta_mul_le hρ0 hc3
    nlinarith
  · unfold cutDir
    refine (abs_add_le _ _).trans ?_
    have h1 := (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq3).trans hdrop
    have h2 := cutEta_mul_le hρ0 hfe
    nlinarith
  · unfold cutG
    refine (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq1).trans ?_
    split_ifs
    · gcongr
      linarith
    · exact le_rfl

/-- What the cut-off changes vanishes for `|w| < ρ`. -/
lemma cut_diff_bound₂ {δ : ℝ} (hδ : 0 < δ) {m K ρ : ℝ} (hρ : δ ≤ ρ) {χ : Vec3 → ℝ} (h1 : ∀ w, |χ w| ≤ K * ang w ^ m)
    (h2 : ∀ w, |cutAt ρ χ w| ≤ K * cutN m ρ w) (w : Vec3) :
    |χ w - cutAt ρ χ w| ≤ if ρ ≤ ‖w‖ then 2 * K * ang w ^ m else 0 := by
  have hK := growth_const_nonneg h1
  split_ifs with h
  · refine (asub (h1 w) (h2 w)).trans ?_
    have := mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK
    linarith
  · have hρ0 : 0 < ρ := by linarith
    have : ‖w‖ ^ 2 / ρ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := norm_nonneg w
      push Not at h
      gcongr
    rw [cutAt_eq hρ0, cutEta_eq_one this, one_mul, sub_self, abs_zero]

/-- `𝓛_M χ^R` is `ζ` up to a small error. -/
lemma linSol_error₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) :
    ∃ K ≥ (1 : ℝ), ∀ ρ ≥ δ, ∀ w, |ζ w - linL stdGas (cutAt ρ χ) w| ≤ K * ang w ^ (m + 1) *
      ((if ρ / 2 ≤ ‖w‖ then 1 else 0) + Real.exp (-(ρ ^ 2 / 16))) := by
  obtain ⟨K, hK, hb⟩ := cut_bounds₂ hδ h
  have hK0 : 0 ≤ K := by linarith
  have hG := gMom_nonneg (m + 1)
  refine ⟨1 + 8 * gMom (m + 1) * (2 * K), by have : 0 ≤ 8 * gMom (m + 1) * (2 * K) := by positivity
                                             linarith, fun ρ hρ w => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have c1 : Measurable χ := h.smooth.continuous.measurable
  have c2 : Measurable (cutAt ρ χ) := (cutAt_contDiff hρ0 h.smooth).continuous.measurable
  have b1 : ∀ w, |χ w| ≤ K * ang w ^ m := fun w => (hb ρ hρ w).1
  have b2 : ∀ w, |cutAt ρ χ w| ≤ K * cutN m ρ w := fun w => (hb ρ hρ w).2.1
  have b2' : ∀ w, |cutAt ρ χ w| ≤ K * ang w ^ m := fun w =>
    (b2 w).trans (mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK0)
  have e := linL_comb hm c1 c2 b1 b2' 1 (-1) w
  have e2 : (fun v => 1 * χ v + -1 * cutAt ρ χ v) = fun v => χ v - cutAt ρ χ v := by
    funext v
    ring
  rw [e2, h.eq w] at e
  have t := linL_tail hm (by positivity : 0 ≤ 2 * K) hρ0.le (c1.sub c2) (cut_diff_bound₂ hδ hρ b1 b2) w
  have e3 : ζ w - linL stdGas (cutAt ρ χ) w = linL stdGas (fun v => χ v - cutAt ρ χ v) w := by
    rw [e]
    ring
  rw [e3]
  refine t.trans ?_
  have hw := ang_pos w
  have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then 1 else 0 := by split_ifs <;> norm_num
  gcongr
  linarith

/-- The correction as a function of the scaled velocity. -/
lemma corr_scaled₂ (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ρ t y : ℝ) (v : Vec3) :
    cor F χ₁ χ₄ ρ t y v = (fun w => -(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w +
      -F.b t y * cutAt ρ χ₄ w) (scaledV (F.θ t y) (F.u t y) v) := by
  unfold cor corrector scaledV
  ring

lemma cutAt_bdd₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) {ρ : ℝ} (hρ : δ ≤ ρ) :
    ∃ K, ∀ w, |cutAt ρ χ w| ≤ K := by
  obtain ⟨K, hK, hb⟩ := cut_bounds₂ hδ h
  exact ⟨K * (1 + 2 * ρ) ^ m, fun w => (hb ρ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_const₂ hm (hδ.trans_le hρ) w) (by linarith))⟩

/-- `𝓛_{M̄} φ` in terms of the two solutions with the cut-off. -/
lemma linL_corr₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁) (h₄ : IsLinSolution m ζ₄ χ₄)
    (F : Ref) {ρ t y : ℝ} (hρ : δ ≤ ρ) (hθ : 0 < F.θ t y) (v : Vec3) :
    linL (F.gas t y) (cor F χ₁ χ₄ ρ t y) v = (F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) (scaledV (F.θ t y) (F.u t y) v) +
        -F.b t y * linL stdGas (cutAt ρ χ₄) (scaledV (F.θ t y) (F.u t y) v)) := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨K₁, _, hb₁⟩ := cut_bounds₂ hδ h₁
  obtain ⟨K₄, _, hb₄⟩ := cut_bounds₂ hδ h₄
  have b1 : ∀ w, |cutAt ρ χ₁ w| ≤ K₁ * ang w ^ m := fun w => (hb₁ _ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_ang m _ w) (by linarith))
  have b4 : ∀ w, |cutAt ρ χ₄ w| ≤ K₄ * ang w ^ m := fun w => (hb₄ _ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_ang m _ w) (by linarith))
  have e : cor F χ₁ χ₄ ρ t y = fun v => _ := funext fun v => corr_scaled₂ F χ₁ χ₄ ρ t y v
  rw [e, gas_eq, linL_scaled hθ _ _ (fun w => -(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w +
      -F.b t y * cutAt ρ χ₄ w), linL_comb hm (cutAt_contDiff hρ0 h₁.smooth).continuous.measurable
    (cutAt_contDiff hρ0 h₄.smooth).continuous.measurable b1 b4]

lemma corr_measurable_bdd₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁)
    (h₄ : IsLinSolution m ζ₄ χ₄) (F : Ref) {ρ t y : ℝ} (hρ : δ ≤ ρ) :
    Measurable (cor F χ₁ χ₄ ρ t y) ∧ ∃ K, ∀ v, |cor F χ₁ χ₄ ρ t y v| ≤ K := by
  have hρ0 : 0 < ρ := by linarith
  have e : cor F χ₁ χ₄ ρ t y = fun v => _ := funext fun v => corr_scaled₂ F χ₁ χ₄ ρ t y v
  have hs : Measurable (scaledV (F.θ t y) (F.u t y)) := by unfold scaledV; fun_prop
  obtain ⟨K₁, hK₁⟩ := cutAt_bdd₂ hδ hm h₁ hρ
  obtain ⟨K₄, hK₄⟩ := cutAt_bdd₂ hδ hm h₄ hρ
  constructor
  · rw [e]
    exact (((cutAt_contDiff hρ0 h₁.smooth).continuous.measurable.const_mul _).add
      ((cutAt_contDiff hρ0 h₄.smooth).continuous.measurable.const_mul _)).comp hs
  · refine ⟨|-(Real.sqrt (F.θ t y) * F.a t y)| * K₁ + |-F.b t y| * K₄, fun v => ?_⟩
    rw [corr_scaled₂]
    exact aadd (amul le_rfl (hK₁ _)) (amul le_rfl (hK₄ _))

/-- A moment changes little by the cut-off. -/
lemma bracket_err₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ δ,
    ∀ q : Vec3 → ℝ, Continuous q → (∀ w, |q w| ≤ 3 * ang w ^ (3 : ℝ)) →
      Integrable (fun w => stdGas w * (q w * χ w)) ∧ Integrable (fun w => stdGas w * (q w * cutAt ρ χ w)) ∧
      |(∫ w, stdGas w * (q w * cutAt ρ χ w)) - ∫ w, stdGas w * (q w * χ w)| ≤ C * epsR ρ := by
  obtain ⟨K, hK, hb⟩ := cut_bounds₂ hδ h
  have hK0 : 0 ≤ K := by linarith
  have hG := gMom_nonneg (3 + m)
  refine ⟨1 + 2 * gMom (3 + m) * (3 * (2 * K)), ?_, fun ρ hρ q hq hqb => ?_⟩
  · have : 0 ≤ 2 * gMom (3 + m) * (3 * (2 * K)) := by positivity
    linarith
  have hρ0 : 0 < ρ := by linarith
  have cχ := h.smooth.continuous
  have cX := (cutAt_contDiff hρ0 h.smooth).continuous
  have b1 : ∀ w, |χ w| ≤ K * ang w ^ m := fun w => (hb ρ hρ w).1
  have b2 : ∀ w, |cutAt ρ χ w| ≤ K * cutN m ρ w := fun w => (hb ρ hρ w).2.1
  have b2' : ∀ w, |cutAt ρ χ w| ≤ K * ang w ^ m := fun w =>
    (b2 w).trans (mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK0)
  have hadd : ∀ w : Vec3, ang w ^ (3 + m) = ang w ^ (3 : ℝ) * ang w ^ m := fun w => Real.rpow_add (ang_pos w) _ _
  have i1 : Integrable (fun w => stdGas w * (q w * χ w)) := by
    refine gauss_int (k := 3 + m) (K := 3 * K) (by linarith) (hq.mul cχ).measurable fun w => ?_
    rw [hadd]
    exact (amul (hqb w) (b1 w)).trans (le_of_eq (by ring))
  have i2 : Integrable (fun w => stdGas w * (q w * cutAt ρ χ w)) := by
    refine gauss_int (k := 3 + m) (K := 3 * K) (by linarith) (hq.mul cX).measurable fun w => ?_
    rw [hadd]
    exact (amul (hqb w) (b2' w)).trans (le_of_eq (by ring))
  refine ⟨i1, i2, ?_⟩
  rw [abs_sub_comm, ← integral_sub i1 i2]
  have e : ∀ w, stdGas w * (q w * χ w) - stdGas w * (q w * cutAt ρ χ w) = stdGas w * (q w * (χ w - cutAt ρ χ w)) :=
    fun w => by ring
  simp_rw [e]
  have he := epsR_pos ρ
  refine (gauss_tail2 (k := 3 + m) (K := 3 * (2 * K)) (by linarith) (by positivity) hρ0.le fun w => ?_).trans ?_
  · have hw := ang_pos w
    refine (amul (hqb w) (cut_diff_bound₂ hδ hρ b1 b2 w)).trans ?_
    rw [hadd]
    by_cases hS : ρ ≤ ‖w‖
    · rw [ite_eq_left hS, ite_eq_left (by linarith : ρ / 2 ≤ ‖w‖)]
      calc _ = 3 * (2 * K) * (ang w ^ (3 : ℝ) * ang w ^ m) * 1 := by ring
        _ ≤ _ := by gcongr; linarith
    · rw [ite_eq_right hS, mul_zero]
      have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then 1 else 0 := by split_ifs <;> norm_num
      positivity
  · gcongr
    linarith

lemma mom_facts₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ δ,
    |∫ w, stdGas w * cutAt ρ χ w| ≤ C * epsR ρ ∧ |∫ w, stdGas w * (w 0 * cutAt ρ χ w)| ≤ C * epsR ρ ∧
    |∫ w, stdGas w * (‖w‖ ^ 2 * cutAt ρ χ w)| ≤ C * epsR ρ ∧
    |(∫ w, stdGas w * (w 0 ^ 2 * cutAt ρ χ w)) - zMom zeta₁ χ| ≤ C * epsR ρ ∧
    |(∫ w, stdGas w * (w 0 * ‖w‖ ^ 2 * cutAt ρ χ w)) - 2 * zMom zeta₄ χ| ≤ C * epsR ρ ∧
    Integrable (fun w => stdGas w * cutG ρ χ w) ∧ |∫ w, stdGas w * cutG ρ χ w| ≤ C * epsR ρ := by
  obtain ⟨C, hC, hbr⟩ := bracket_err₂ hδ hm h
  obtain ⟨K, hK, hb⟩ := cut_bounds₂ hδ h
  have hK0 : 0 ≤ K := by linarith
  have hG := gMom_nonneg m
  refine ⟨C + 2 * gMom m * K, by have : 0 ≤ 2 * gMom m * K := by positivity
                                 linarith, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have he := epsR_pos ρ
  have hle : C * epsR ρ ≤ (C + 2 * gMom m * K) * epsR ρ := by
    have : 0 ≤ 2 * gMom m * K := by positivity
    gcongr
    linarith
  have hle2 : 2 * gMom m * K * epsR ρ ≤ (C + 2 * gMom m * K) * epsR ρ := by
    gcongr
    linarith
  have c0 := continuous_coord 0
  have cn : Continuous fun w : Vec3 => ‖w‖ ^ 2 := by fun_prop
  obtain ⟨o0, o1, o2⟩ := h.orth
  obtain ⟨j1, k1, f1⟩ := hbr ρ hρ (fun _ => 1) continuous_const (fun w => (poly_bounds w).1)
  obtain ⟨j2, k2, f2⟩ := hbr ρ hρ (fun w => w 0) c0 (fun w => (poly_bounds w).2.1)
  obtain ⟨j3, k3, f3⟩ := hbr ρ hρ (fun w => ‖w‖ ^ 2) cn (fun w => (poly_bounds w).2.2.1)
  obtain ⟨j4, k4, f4⟩ := hbr ρ hρ (fun w => w 0 ^ 2) (c0.pow 2) (fun w => (poly_bounds w).2.2.2.1)
  obtain ⟨j5, k5, f5⟩ := hbr ρ hρ (fun w => w 0 * ‖w‖ ^ 2) (c0.mul cn) (fun w => (poly_bounds w).2.2.2.2.1)
  obtain ⟨j6, _, _⟩ := hbr ρ hρ zeta₁ continuous_zeta₁ (fun w => (poly_bounds w).2.2.2.2.2.1)
  obtain ⟨j7, _, _⟩ := hbr ρ hρ zeta₄ continuous_zeta₄ (fun w => (poly_bounds w).2.2.2.2.2.2)
  have z1 : ∫ w, stdGas w * (1 * χ w) = 0 := by simpa using o0
  have z2 : ∫ w, stdGas w * (w 0 * χ w) = 0 := by
    rw [← o1 0]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  have z3 : ∫ w, stdGas w * (‖w‖ ^ 2 * χ w) = 0 := by
    rw [← o2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  have z4 : ∫ w, stdGas w * (w 0 ^ 2 * χ w) = zMom zeta₁ χ := by
    have e := int_comb4 (f := fun w => stdGas w * (w 0 ^ 2 * χ w)) j6 j3 (integrable_zero _ _ _) (integrable_zero _ _ _)
      1 (1 / 3) 0 0 (fun w => by unfold zeta₁; ring)
    rw [e, z3]
    unfold zMom
    ring
  have z5 : ∫ w, stdGas w * (w 0 * ‖w‖ ^ 2 * χ w) = 2 * zMom zeta₄ χ := by
    have e := int_comb4 (f := fun w => stdGas w * (w 0 * ‖w‖ ^ 2 * χ w)) j7 j2 (integrable_zero _ _ _)
      (integrable_zero _ _ _) 2 5 0 0 (fun w => by unfold zeta₄; ring)
    rw [e, z2]
    unfold zMom
    ring
  rw [z1, sub_zero] at f1
  rw [z2, sub_zero] at f2
  rw [z3, sub_zero] at f3
  rw [z4] at f4
  rw [z5] at f5
  simp only [one_mul] at f1
  have cG := cutG_continuous hρ0 h.smooth.continuous
  have bG : ∀ w, |cutG ρ χ w| ≤ if ρ ≤ ‖w‖ then K * cutN m ρ w else 0 := fun w => (hb ρ hρ w).2.2.2.2
  refine ⟨f1.trans hle, f2.trans hle, f3.trans hle, f4.trans hle, f5.trans hle, ?_, ?_⟩
  · refine gauss_int hm cG.measurable (K := K) fun w => (bG w).trans ?_
    have h1 := cutN_le_ang m ρ w
    have hw := Real.rpow_nonneg (ang_pos w).le m
    split_ifs
    · gcongr
    · positivity
  · refine (gauss_tail2 hm hK0 hρ0.le fun w => (bG w).trans ?_).trans hle2
    have h1 := cutN_le_ang m ρ w
    have hw := Real.rpow_nonneg (ang_pos w).le m
    by_cases hS : ρ ≤ ‖w‖
    · rw [ite_eq_left hS, ite_eq_left (by linarith : ρ / 2 ≤ ‖w‖)]
      calc _ ≤ K * ang w ^ m * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := by gcongr; linarith
    · rw [ite_eq_right hS]
      have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then 1 else 0 := by split_ifs <;> norm_num
      positivity

/-- The moments of the four functions in the derivative of the correction. -/
lemma part_facts₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ δ,
    ∀ x₁ x₂ x₃ x₄ B : ℝ, |x₁| ≤ B → |x₂| ≤ B → |x₃| ≤ B → |x₄| ≤ B →
      Integrable (fun w => stdGas w *
        (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1 + x₄ * cutG ρ χ w)) ∧
      |∫ w, stdGas w * (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1 + x₄ * cutG ρ χ w)| ≤
        C * B * epsR ρ ∧
      Integrable (fun w => stdGas w * (w 0 * (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1))) ∧
      |(∫ w, stdGas w * (w 0 * (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1))) -
        (x₂ * (2 * zMom zeta₄ χ) + x₃ * zMom zeta₁ χ)| ≤ C * B * epsR ρ := by
  obtain ⟨C, hC, hf⟩ := mom_facts₂ hδ hm h
  refine ⟨8 * C, by linarith, fun ρ hρ x₁ x₂ x₃ x₄ B h1 h2 h3 h4 => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have he := epsR_pos ρ
  obtain ⟨f0, f1, f2, f3, f4, iG, f5⟩ := hf ρ hρ
  have hX := cutAt_contDiff hρ0 h.smooth
  have hc := cutAt_compactSupport hρ0 χ
  obtain ⟨p1, p2, p3, p4⟩ := gauss_ibp_all hX hc
  have cX := hX.continuous
  have cM := continuous_stdGas
  have c0 := continuous_coord 0
  have cF : Continuous fun w => fderiv ℝ (cutAt ρ χ) w := hX.continuous_fderiv (by norm_num)
  have cF1 : Continuous fun w => fderiv ℝ (cutAt ρ χ) w w := cF.clm_apply continuous_id
  have cF2 : Continuous fun w => fderiv ℝ (cutAt ρ χ) w e1 := cF.clm_apply continuous_const
  have sF1 : HasCompactSupport fun w => fderiv ℝ (cutAt ρ χ) w w := by
    refine (hc.fderiv (𝕜 := ℝ)).mono fun w hw => ?_
    intro h0
    refine hw ?_
    simp only [h0]
    rfl
  have sF2 : HasCompactSupport fun w => fderiv ℝ (cutAt ρ χ) w e1 := hc.fderiv_apply (𝕜 := ℝ) e1
  have i1 : Integrable fun w => stdGas w * cutAt ρ χ w := (cM.mul cX).integrable_of_hasCompactSupport hc.mul_left
  have i2 : Integrable fun w => stdGas w * fderiv ℝ (cutAt ρ χ) w w :=
    (cM.mul cF1).integrable_of_hasCompactSupport sF1.mul_left
  have i3 : Integrable fun w => stdGas w * fderiv ℝ (cutAt ρ χ) w e1 :=
    (cM.mul cF2).integrable_of_hasCompactSupport sF2.mul_left
  have k1 : Integrable fun w => stdGas w * (w 0 * cutAt ρ χ w) :=
    (cM.mul (c0.mul cX)).integrable_of_hasCompactSupport hc.mul_left.mul_left
  have k2 : Integrable fun w => stdGas w * (w 0 * fderiv ℝ (cutAt ρ χ) w w) :=
    (cM.mul (c0.mul cF1)).integrable_of_hasCompactSupport sF1.mul_left.mul_left
  have k3 : Integrable fun w => stdGas w * (w 0 * fderiv ℝ (cutAt ρ χ) w e1) :=
    (cM.mul (c0.mul cF2)).integrable_of_hasCompactSupport sF2.mul_left.mul_left
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  have hE : 0 ≤ C * epsR ρ := by positivity
  simp_rw [← cutDir_eq_fderiv hρ0 h.smooth]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((((i1.const_mul x₁).add (i2.const_mul x₂)).add (i3.const_mul x₃)).add (iG.const_mul x₄)).congr
      (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply]
    ring
  · rw [int_comb4 i1 i2 i3 iG x₁ x₂ x₃ x₄ (fun w => by ring), p1, p2]
    have h3' : |(3 : ℝ)| ≤ 3 := by norm_num
    refine (aadd (aadd (aadd (amul h1 f0) (amul h2 (asub f2 (amul h3' f0)))) (amul h3 f1)) (amul h4 f5)).trans ?_
    nlinarith [mul_nonneg hB hE]
  · refine (((k1.const_mul x₁).add (k2.const_mul x₂)).add (k3.const_mul x₃)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply]
    ring
  · rw [int_comb4 k1 k2 k3 (integrable_zero _ _ _) x₁ x₂ x₃ 0 (fun w => by ring), p3, p4]
    have h4' : |(4 : ℝ)| ≤ 4 := by norm_num
    set J0 := ∫ w, stdGas w * cutAt ρ χ w
    set J1 := ∫ w, stdGas w * (w 0 * cutAt ρ χ w)
    set J3 := ∫ w, stdGas w * (w 0 * ‖w‖ ^ 2 * cutAt ρ χ w)
    set J2 := ∫ w, stdGas w * (w 0 ^ 2 * cutAt ρ χ w)
    have e : x₁ * J1 + x₂ * (J3 - 4 * J1) + x₃ * (J2 - J0) + 0 * (∫ w : Vec3, (0 : Vec3 → ℝ) w) -
        (x₂ * (2 * zMom zeta₄ χ) + x₃ * zMom zeta₁ χ) =
        x₁ * J1 + x₂ * ((J3 - 2 * zMom zeta₄ χ) - 4 * J1) + x₃ * ((J2 - zMom zeta₁ χ) - J0) := by ring
    rw [e]
    refine (aadd (aadd (amul h1 f1) (amul h2 (asub f4 (amul h4' f1)))) (amul h3 (asub f3 f0))).trans ?_
    nlinarith [mul_nonneg hB hE]

/-- `∫ M χ_i^R 𝓛_M χ_j^R dv` is `∫ M χ_i ζ_j dv` up to a small error. -/
lemma pair_err₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ ζ' χ χ' : Vec3 → ℝ} (h : IsLinSolution m ζ χ) (h' : IsLinSolution m ζ' χ')
    (cζ : Continuous ζ') (bζ : ∀ w, |ζ' w| ≤ 3 * ang w ^ (3 : ℝ)) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ δ,
      Integrable (fun w => stdGas w * (cutAt ρ χ w * linL stdGas (cutAt ρ χ') w)) ∧
      |(∫ w, stdGas w * (cutAt ρ χ w * linL stdGas (cutAt ρ χ') w)) - zMom ζ' χ| ≤ C * epsR ρ := by
  obtain ⟨C, hC, hbr⟩ := bracket_err₂ hδ hm h
  obtain ⟨K, hK, hb⟩ := cut_bounds₂ hδ h
  obtain ⟨E, hE, hbE⟩ := linSol_error₂ hδ hm h'
  have hK0 : 0 ≤ K := by linarith
  have hE0 : 0 ≤ E := by linarith
  set k := m + (m + 1) with hk
  have hk0 : 0 ≤ k := by linarith
  have hG := gMom_nonneg k
  refine ⟨C + 2 * gMom k * (K * E), by have : 0 ≤ 2 * gMom k * (K * E) := by positivity
                                       linarith, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have he := epsR_pos ρ
  obtain ⟨_, i2, f⟩ := hbr ρ hρ ζ' cζ bζ
  have cX := (cutAt_contDiff hρ0 h.smooth).continuous.measurable
  have mL := measurable_linL continuous_stdGas.measurable (cutAt_contDiff hρ0 h'.smooth).continuous.measurable
  have b2 : ∀ w, |cutAt ρ χ w| ≤ K * ang w ^ m := fun w =>
    (hb ρ hρ w).2.1.trans (mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK0)
  have b3 : ∀ w, |cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w)| ≤
      K * E * ang w ^ k * ((if ρ / 2 ≤ ‖w‖ then 1 else 0) + epsR ρ) := by
    intro w
    refine (amul (b2 w) (hbE ρ hρ w)).trans (le_of_eq ?_)
    rw [hk, Real.rpow_add (ang_pos w) m (m + 1)]
    unfold epsR
    ring
  have i3 : Integrable (fun w => stdGas w * (cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w))) := by
    refine gauss_int (K := K * E * (1 + epsR ρ)) hk0 (cX.mul (cζ.measurable.sub mL)) fun w => (b3 w).trans ?_
    have hw := Real.rpow_nonneg (ang_pos w).le k
    have : (if ρ / 2 ≤ ‖w‖ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    calc _ ≤ K * E * ang w ^ k * (1 + epsR ρ) := by gcongr
      _ = _ := by ring
  have t := gauss_tail2 hk0 (by positivity : 0 ≤ K * E) hρ0.le b3
  have e : ∀ w, stdGas w * (cutAt ρ χ w * linL stdGas (cutAt ρ χ') w) =
      stdGas w * (ζ' w * cutAt ρ χ w) - stdGas w * (cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w)) := fun w => by ring
  simp_rw [e]
  refine ⟨i2.sub i3, ?_⟩
  rw [integral_sub i2 i3]
  set P := ∫ w, stdGas w * (ζ' w * cutAt ρ χ w)
  set Q := ∫ w, stdGas w * (cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w))
  change |P - zMom ζ' χ| ≤ _ at f
  have e2 : P - Q - zMom ζ' χ = (P - zMom ζ' χ) - Q := by ring
  rw [e2]
  exact (asub f t).trans (le_of_eq (by ring))

/-- The bounds of an admissible reference at a point. -/
lemma ref_at₂ {c : RefList} (hc : c.Good) : ∃ K ≥ (1 : ℝ), ∀ (ε : ℝ) (F : Ref) (t y : ℝ), AdmAt c ε F t y →
    ∃ at' bt θt ut ay by' : ℝ, RefAt K F (F.a t y) (F.rr t y) t y at' bt θt ut ay by' := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hC := hc.one_le_C
  refine ⟨c.C + c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2), ?_, ?_⟩
  · have : 0 < c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2) := by positivity
    linarith
  intro ε F t y H
  set K := c.C + c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2) with hK
  have hK1 : c.C ≤ K := by
    have : 0 < c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2) := by positivity
    linarith
  have hu := H.smooth_u
  have hθ := H.smooth_θ
  have hτ := H.smooth_τ
  have hA0 := H.a_nonneg
  have hsl := H.slopes
  have hrl : F.a t y ^ 2 + Ref.second F.τ t y + Ref.second F.u t y + Ref.second F.θ t y ≤ F.rr t y := le_rfl
  obtain ⟨hτ1, hτ2⟩ := H.box_τ
  obtain ⟨hθ1, hθ2⟩ := H.box_θ
  have hτ0 : 0 < F.τ t y := by linarith
  have hθ0 : 0 < F.θ t y := by linarith
  have hda := partial_hasDerivAt (k := F.a) ((slope_contDiffAt hu).differentiableAt (by norm_num))
  have hdb := partial_hasDerivAt (k := F.b) ((slope_contDiffAt hθ).differentiableAt (by norm_num))
  have hdθ := partial_hasDerivAt (k := F.θ) (hθ.differentiableAt (by norm_num))
  have hdu := partial_hasDerivAt (k := F.u) (hu.differentiableAt (by norm_num))
  have hdτ := partial_hasDerivAt (k := F.τ) (hτ.differentiableAt (by norm_num))
  have n1 := abs_nonneg (F.a t y)
  have n2 := abs_nonneg (F.b t y)
  have n3 := abs_nonneg (deriv (F.τ t) y)
  have hr0' := abs_nonneg (F.r₀ t y)
  have hCa : F.a t y ≤ c.C * F.a t y := le_mul_of_one_le_left hA0 hC
  have ha : |F.a t y| ≤ c.C * F.a t y := by rwa [abs_of_nonneg hA0]
  have hb : |F.b t y| ≤ c.C * F.a t y := by linarith
  have hτy : |deriv (F.τ t) y| ≤ c.C * F.a t y := by linarith
  have hsτ : 0 ≤ Ref.second F.τ t y := by unfold Ref.second; positivity
  have hsu : 0 ≤ Ref.second F.u t y := by unfold Ref.second; positivity
  have hsθ : 0 ≤ Ref.second F.θ t y := by unfold Ref.second; positivity
  have hr0 := abs_nonneg (F.r₀ t y)
  have hA2 : 0 ≤ F.a t y ^ 2 := sq_nonneg _
  have hKA : c.C * F.a t y ≤ K * F.a t y := by gcongr
  have hp : 0 < F.pres t y := div_pos hθ0 hτ0
  have hp2 : F.pres t y ≤ c.B / c.m := by unfold Ref.pres; gcongr
  -- the derivative of the pressure
  have hdp : HasDerivAt (F.pres t) ((F.b t y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2) y :=
    hdθ.2.div hdτ.2 hτ0.ne'
  have hpy : |deriv (F.pres t) y| ≤ (c.C / c.m + c.B * c.C / c.m ^ 2) * F.a t y := by
    rw [hdp.deriv]
    have e : (F.b t y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2 =
        F.b t y / F.τ t y - F.θ t y * deriv (F.τ t) y / F.τ t y ^ 2 := by
      field_simp
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos hτ0, abs_of_pos hθ0, abs_of_pos (by positivity : 0 < F.τ t y ^ 2)]
    calc _ ≤ c.C * F.a t y / c.m + c.B * (c.C * F.a t y) / c.m ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨_, _, _, _, _, _, ⟨hda.1, hdb.1, hdθ.1, hdu.1, hda.2, hdb.2, hdθ.2, hdu.2, hA0, by linarith, ?_,
    ha.trans hKA, hb.trans hKA, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine H.a_le.trans (le_trans ?_ hK1)
    exact mul_le_of_le_one_right (by linarith) ((slopeA_le H.ε_pos t).trans H.ε_le)
  · rw [H.energy, abs_mul, abs_mul, abs_of_pos hp]
    have : |(-(2 / 3) : ℝ)| = 2 / 3 := by rw [abs_neg]; exact abs_of_pos (by norm_num)
    rw [this]
    calc _ ≤ 1 * (c.B / c.m) * (c.C * F.a t y) := by gcongr; norm_num
      _ = c.C * (c.B / c.m) * F.a t y := by ring
      _ ≤ K * F.a t y := by
        gcongr
        have : 0 < (c.C / c.m + c.B * c.C / c.m ^ 2) := by positivity
        rw [hK]; linarith
  · have e : deriv (fun s => F.u s y) t = F.r₀ t y - deriv (F.pres t) y := by unfold Ref.r₀; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 : |F.r₀ t y| ≤ c.C * F.a t y := by linarith
    have h2 : 0 ≤ c.C * (c.B / c.m) * F.a t y := by positivity
    calc _ ≤ c.C * F.a t y + (c.C / c.m + c.B * c.C / c.m ^ 2) * F.a t y := add_le_add h1 hpy
      _ ≤ K * F.a t y := by rw [hK]; linarith
  · have : |deriv (fun s => F.a s y) t| ≤ Ref.second F.u t y := by
      change |deriv (fun s => deriv (F.u s) y) t| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.u s' y) s) t)
      have := abs_nonneg (deriv (deriv (F.u t)) y)
      linarith
    linarith
  · have : |deriv (fun s => F.b s y) t| ≤ Ref.second F.θ t y := by
      change |deriv (fun s => deriv (F.θ s) y) t| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.θ s' y) s) t)
      have := abs_nonneg (deriv (deriv (F.θ t)) y)
      linarith
    linarith
  · have : |deriv (F.a t) y| ≤ Ref.second F.u t y := by
      change |deriv (deriv (F.u t)) y| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.u s' y) s) t)
      have := abs_nonneg (deriv (fun s => deriv (F.u s) y) t)
      linarith
    linarith
  · have : |deriv (F.b t) y| ≤ Ref.second F.θ t y := by
      change |deriv (deriv (F.θ t)) y| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.θ s' y) s) t)
      have := abs_nonneg (deriv (fun s => deriv (F.θ s) y) t)
      linarith
    linarith

/-- The bound for the derivatives of the correction at a point. The number `Λ` bounds the logarithmic derivative of the radius. -/
lemma corrD_bound₂ {L K P A r a b θ lam a' b' θ' u' N Λ : ℝ} {χ₁ χ₄ : Vec3 → ℝ} {ρ : ℝ} {w : Vec3}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hP : 1 ≤ P) (hN : 0 ≤ N) (hA : 0 ≤ A) (hAr : A ^ 2 ≤ r)
    (hθ : |Real.sqrt θ| ≤ L ∧ ∀ x X : ℝ, |x| ≤ X → |x / (2 * Real.sqrt θ)| ≤ L * X ∧ |x / (2 * θ)| ≤ L * X ∧
      |x / Real.sqrt θ| ≤ L * X)
    (ha : |a| ≤ K * A) (hb : |b| ≤ K * A) (hθ' : |θ'| ≤ K * A) (hu' : |u'| ≤ K * A) (ha' : |a'| ≤ r) (hb' : |b'| ≤ r)
    (hlam : |lam| ≤ Λ)
    (h₁ : |cutAt ρ χ₁ w| ≤ P * N ∧ |cutDir ρ χ₁ w w| ≤ P * N ∧ |cutDir ρ χ₁ w e1| ≤ P * N ∧ |cutG ρ χ₁ w| ≤ P * N)
    (h₄ : |cutAt ρ χ₄ w| ≤ P * N ∧ |cutDir ρ χ₄ w w| ≤ P * N ∧ |cutDir ρ χ₄ w e1| ≤ P * N ∧ |cutG ρ χ₄ w| ≤ P * N) :
    |corrD χ₁ χ₄ ρ a b θ lam a' b' θ' u' w| ≤ 7 * L ^ 2 * K ^ 2 * P * r * N + 2 * L * K * P * A * Λ * N := by
  have hr : 0 ≤ r := (sq_nonneg A).trans hAr
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hlam
  obtain ⟨hs, hθ⟩ := hθ
  have hKA : 0 ≤ K * A := by positivity
  have c1 := aadd (amul (hθ θ' _ hθ').1 ha) (amul hs ha')
  have c2 := aneg (hθ θ' _ hθ').2.1
  have c3 := (hθ u' _ hu').2.2
  have d₁ := asub (asub (amul c2 h₁.2.1) (amul c3 h₁.2.2.1)) (amul hlam h₁.2.2.2)
  have d₄ := asub (asub (amul c2 h₄.2.1) (amul c3 h₄.2.2.1)) (amul hlam h₄.2.2.2)
  have t := asub (aneg (aadd (amul c1 h₁.1) (amul (amul hs ha) d₁))) (aadd (amul hb' h₄.1) (amul hb d₄))
  unfold corrD
  refine t.trans ?_
  have hPN : 0 ≤ P * N := by positivity
  have q1 : L * (K * A) * (K * A) * (P * N) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L * 1 * K ^ 2 * P * A ^ 2 * N := by ring
      _ ≤ L * L * K ^ 2 * P * r * N := by gcongr
      _ = _ := by ring
  have q2 : L * r * (P * N) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L * 1 * 1 ^ 2 * P * r * N := by ring
      _ ≤ L * L * K ^ 2 * P * r * N := by gcongr
      _ = _ := by ring
  have q3 : L * (K * A) * (L * (K * A) * (P * N)) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L ^ 2 * K ^ 2 * P * A ^ 2 * N := by ring
      _ ≤ _ := by gcongr
  have q4 : r * (P * N) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = 1 ^ 2 * 1 ^ 2 * P * r * N := by ring
      _ ≤ _ := by gcongr
  have q5 : K * A * (L * (K * A) * (P * N)) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L * 1 * K ^ 2 * P * A ^ 2 * N := by ring
      _ ≤ L * L * K ^ 2 * P * r * N := by gcongr
      _ = _ := by ring
  have q6 : K * A * (Λ * (P * N)) ≤ L * K * P * A * Λ * N := by
    calc _ = 1 * K * P * A * Λ * N := by ring
      _ ≤ _ := by gcongr
  linarith

/-- `⟨w⟩^m` on the support of the cut-off with the radius `ρ ≤ R`. -/
lemma cutN_le₂ {m : ℝ} (hm : 0 ≤ m) (hm3 : m ≤ 3) {K ρ Rc : ℝ} (hK : 3 ≤ K) (hρ : ρ ≤ Rc) (hR : 1 ≤ Rc) {v w : Vec3}
    (h : ang w ≤ K * ang v) : cutN m ρ w ≤ K ^ 3 * min (ang v) Rc ^ m := by
  refine le_trans ?_ (cutN_le hm hm3 hK hR h)
  unfold cutN
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans (by linarith)) h2
  · exact Real.rpow_nonneg (ang_pos w).le _
  · exact le_rfl

end GasFollowsEuler.CorrTwo
