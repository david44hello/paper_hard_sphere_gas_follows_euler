-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomNearAuxB

public import BoltzmannRelaxation.Proofs.PartB_LinearDecayBase

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Linear

import all BoltzmannRelaxation.Proofs.PartB_LinearDecayBase

import Mathlib.Tactic

@[expose] public section

/-! # The linear homogeneous equation with a small source: a solution with zero moments becomes small -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Moments -/

lemma int_sq {p B : ℝ} (hp : 5 < p) {g : Vec3 → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ B) :
    Integrable (fun v => ang v ^ 2 * |g v|) ∧ ∫ v, ang v ^ 2 * |g v| ≤ B * ∫ v : Vec3, ang v ^ (-(p - 2)) := by
  have ha := linS_measurable_ang
  have h1 := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 2 by linarith)).const_mul B
  have h2 : ∀ᵐ w : Vec3, ang w ^ 2 * |g w| ≤ B * ang w ^ (-(p - 2)) := by
    filter_upwards [hb] with w hw
    have hw' := ang_pos w
    calc ang w ^ 2 * |g w| ≤ ang w ^ 2 * (B * ang w ^ (-p)) :=
          mul_le_mul_of_nonneg_left (hom_unweight.mp hw) (sq_nonneg _)
      _ = B * ang w ^ (-(p - 2)) := by
        rw [show -(p - 2) = 2 + -p by ring, Real.rpow_add hw', Real.rpow_two]; ring
  have h3 : Integrable fun w => ang w ^ 2 * |g w| := by
    refine h1.mono' ((ha.pow_const 2).mul hg.norm).aestronglyMeasurable ?_
    filter_upwards [h2] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact hw
  exact ⟨h3, by rw [← integral_const_mul]; exact integral_mono_ae h3 h1 h2⟩

lemma int_moments {p B : ℝ} (hp : 5 < p) {g : Vec3 → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ B) :
    Integrable g ∧ Integrable (fun v => g v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * g v) := by
  have h := (int_sq hp hg hb).1
  have h1 : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => one_le_pow₀ (one_le_ang v)
  refine ⟨h.mono' hg.aestronglyMeasurable (Eventually.of_forall fun v => ?_),
    h.mono' (hg.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_),
    h.mono' ((measurable_norm.pow_const 2).mul hg).aestronglyMeasurable (Eventually.of_forall fun v => ?_)⟩
  · rw [Real.norm_eq_abs]; exact le_mul_of_one_le_left (abs_nonneg _) (h1 v)
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [ang_sq]; nlinarith [sq_nonneg (‖v‖ - 1)]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [ang_sq]; linarith

lemma ZM.sub' {f g : Vec3 → ℝ} (hf : ZM f) (hg : ZM g)
    (hfi : Integrable f ∧ Integrable (fun v => f v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * f v))
    (hgi : Integrable g ∧ Integrable (fun v => g v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ZM fun v => 1 * f v + (-1) * g v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_add (hfi.1.const_mul 1) (hgi.1.const_mul (-1)), integral_const_mul, integral_const_mul,
      hf.1, hg.1]; ring
  · have e : (fun v : Vec3 => (1 * f v + (-1) * g v) • v) = fun v => f v • v - g v • v := by
      funext v; rw [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_smul]
    rw [e, integral_sub hfi.2.1 hgi.2.1, hf.2.1, hg.2.1, sub_zero]
  · have e : (fun v : Vec3 => ‖v‖ ^ 2 * (1 * f v + (-1) * g v)) = fun v => ‖v‖ ^ 2 * f v - ‖v‖ ^ 2 * g v := by
      funext v; ring
    rw [e, integral_sub hfi.2.2 hgi.2.2, hf.2.2, hg.2.2, sub_zero]

lemma coord_int {g : Vec3 → ℝ} (hi : Integrable fun v => g v • v) (j : Fin 3) :
    Integrable (fun v => g v * v j) ∧ ∫ v, g v * v j = (∫ v, g v • v) j := by
  let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  have h := L.integral_comp_comm hi
  have h2 := L.integrable_comp hi
  constructor
  · simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using h2
  · simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using h

private lemma raw_int {g : Vec3 → ℝ}
    (hi : Integrable g ∧ Integrable (fun v => g v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ZM g ↔ ∀ i : Fin 5, ∫ v, g v * linRawBasis 0 1 i v = 0 := by
  have e0 : ∀ j : Fin 3, ∫ v, g v * (v j - (0 : Vec3) j) = (∫ v, g v • v) j := by
    intro j
    rw [← (coord_int hi.2.1 j).2]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp
  have e4 : ∫ v, g v * (‖v - 0‖ ^ 2 - 3 * 1) = (∫ v, ‖v‖ ^ 2 * g v) - 3 * ∫ v, g v := by
    rw [← integral_const_mul, ← integral_sub hi.2.2 (hi.1.const_mul 3)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [sub_zero]; ring
  have e1 : ∫ v, g v * 1 = ∫ v, g v := by simp only [mul_one]
  constructor
  · intro h i
    match i with
    | ⟨0, _⟩ => exact e1.trans h.1
    | ⟨1, _⟩ => exact (e0 0).trans (by rw [h.2.1]; rfl)
    | ⟨2, _⟩ => exact (e0 1).trans (by rw [h.2.1]; rfl)
    | ⟨3, _⟩ => exact (e0 2).trans (by rw [h.2.1]; rfl)
    | ⟨4, _⟩ => exact e4.trans (by rw [h.1, h.2.2]; ring)
  · intro h
    have h0 : ∫ v, g v = 0 := e1.symm.trans (h ⟨0, by norm_num⟩)
    refine ⟨h0, ?_, ?_⟩
    · ext j
      fin_cases j
      · exact (e0 0).symm.trans (h ⟨1, by norm_num⟩)
      · exact (e0 1).symm.trans (h ⟨2, by norm_num⟩)
      · exact (e0 2).symm.trans (h ⟨3, by norm_num⟩)
    · have := e4.symm.trans (h ⟨4, by norm_num⟩)
      rw [h0] at this; linarith

private lemma basis_int {g : Vec3 → ℝ}
    (hi : Integrable g ∧ Integrable (fun v => g v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ZM g ↔ ∀ i : Fin 5, ∫ v, g v * linBasis 1 1 0 i v = 0 := by
  rw [raw_int hi]
  obtain ⟨_, _, hpos⟩ := linRawBasis_ortho_and_pos (u := 0) one_pos one_pos
  refine forall_congr' fun i => ?_
  have hα : (Real.sqrt (∫ w : Vec3, linRawBasis 0 1 i w ^ 2 * maxwellian 1 0 1 w))⁻¹ ≠ 0 :=
    (inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))).ne'
  have e : ∫ v, g v * linBasis 1 1 0 i v =
      (Real.sqrt (∫ w : Vec3, linRawBasis 0 1 i w ^ 2 * maxwellian 1 0 1 w))⁻¹ * ∫ v, g v * linRawBasis 0 1 i v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [linBasis]; ring
  rw [e, mul_eq_zero, or_iff_right hα]

/-- A Gaussian correction makes the moments zero. -/
private lemma correction {p : ℝ} (hp : 6 < p) :
    ∃ Cc > (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∃ B, ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ B) →
      ∀ κ ≥ 0, (∀ i : Fin 5, |∫ v, g v * linBasis 1 1 0 i v| ≤ κ) →
      ∃ P : Vec3 → ℝ, LinXBound stdGas (Cc * κ) P ∧ (∀ v, ang v ^ p * |P v| ≤ Cc * κ) ∧
        ZM fun v => 1 * g v + (-1) * P v := by
  obtain ⟨Cx, hCx, hxb⟩ := linBasis_xBound (u := 0) one_pos one_pos
  change ∀ i : Fin 5, LinXBound stdGas Cx (fun v => linBasis 1 1 0 i v * stdGas v) at hxb
  let Cq := Real.sqrt (nearEnvelope (2 * p) (1, 0, 1))
  have hCq : 0 ≤ Cq := Real.sqrt_nonneg _
  refine ⟨5 * Cx * (1 + Cq), by positivity, ?_⟩
  intro g hg hgb κ hκ hcκ
  let c : Fin 5 → ℝ := fun i => ∫ v, g v * linBasis 1 1 0 i v
  let P : Vec3 → ℝ := fun v => ∑ i, c i * (linBasis 1 1 0 i v * stdGas v)
  have hPm : Measurable P := Finset.measurable_sum _ fun i _ => (hxb i).1.const_mul _
  have hPX : LinXBound stdGas (5 * Cx * κ) P := by
    refine ⟨hPm, fun v => ?_⟩
    have hw := (linXWeight_pos (hom_std_pos v)).le
    calc linXWeight stdGas v * |P v| ≤ linXWeight stdGas v * ∑ i, |c i * (linBasis 1 1 0 i v * stdGas v)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
      _ = ∑ i, |c i| * (linXWeight stdGas v * |linBasis 1 1 0 i v * stdGas v|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul]; ring
      _ ≤ ∑ _i : Fin 5, κ * Cx := Finset.sum_le_sum fun i _ =>
          mul_le_mul (hcκ i) ((hxb i).2 v) (mul_nonneg hw (abs_nonneg _)) hκ
      _ = 5 * Cx * κ := by simp; ring
  have hPp : NearVBound p (Cq * (5 * Cx * κ)) P :=
    lin_xBound_to_nearVBound (u := 0) one_pos one_pos (by linarith) (by positivity) hPX
  have hle1 : 5 * Cx * κ ≤ 5 * Cx * (1 + Cq) * κ := by
    have : 0 ≤ 5 * Cx * Cq * κ := by positivity
    linarith
  have hle2 : Cq * (5 * Cx * κ) ≤ 5 * Cx * (1 + Cq) * κ := by
    have : 0 ≤ 5 * Cx * κ := by positivity
    linarith
  refine ⟨P, ⟨hPm, fun v => (hPX.2 v).trans hle1⟩, fun v => (hPp.2 v).trans hle2, ?_⟩
  obtain ⟨B, hB⟩ := hgb
  have hgi := int_moments (by linarith) hg hB
  have hPi := int_moments (p := p) (by linarith) hPm (Eventually.of_forall hPp.2)
  have hdb : ∀ᵐ v : Vec3, ang v ^ p * |1 * g v + (-1) * P v| ≤ B + Cq * (5 * Cx * κ) := by
    filter_upwards [hB] with v hv
    have h1 : |1 * g v + (-1) * P v| ≤ |g v| + |P v| := by
      rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (ang_pos v).le p)
    linarith [hPp.2 v]
  have hdi := int_moments (p := p) (by linarith) ((hg.const_mul 1).add (hPm.const_mul (-1))) hdb
  refine (basis_int hdi).mpr fun j => ?_
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound (u := 0) one_pos one_pos
  have hbm : ∀ i, Measurable (linBasis 1 1 0 i) := fun i =>
    measurable_const.mul (linRawBasis_cont 0 1 i).measurable
  have hmul : ∀ {f : Vec3 → ℝ} {A : ℝ}, Measurable f → (∀ᵐ v : Vec3, ang v ^ p * |f v| ≤ A) →
      Integrable fun v => f v * linBasis 1 1 0 j v := by
    intro f A hf hfb
    refine ((int_sq (by linarith) hf hfb).1.const_mul Ce).mono' (hf.mul (hbm j)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |f v| * (Ce * ang v ^ 2) := mul_le_mul_of_nonneg_left (hbd j v) (abs_nonneg _)
      _ = _ := by ring
  have i1 := hmul hg hB
  have i2 := hmul hPm (Eventually.of_forall hPp.2)
  have hiM : ∀ i, Integrable fun v => linBasis 1 1 0 i v * linBasis 1 1 0 j v * stdGas v := by
    intro i
    have h1 := lin_xBound_to_nearVBound (u := 0) one_pos one_pos (by linarith : 0 ≤ p) hCx.le (hxb i)
    have h2 := hmul h1.1 (Eventually.of_forall h1.2)
    refine h2.congr (Eventually.of_forall fun v => ?_)
    ring
  have hP : ∫ v, P v * linBasis 1 1 0 j v = c j := by
    have e : (fun v => P v * linBasis 1 1 0 j v) =
        fun v => ∑ i, c i * (linBasis 1 1 0 i v * linBasis 1 1 0 j v * stdGas v) := by
      funext v
      simp only [P]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e, integral_finsetSum _ fun i _ => (hiM i).const_mul _]
    simp only [integral_const_mul]
    have ho : ∀ i, ∫ v, linBasis 1 1 0 i v * linBasis 1 1 0 j v * stdGas v = if i = j then 1 else 0 :=
      fun i => linBasis_orthonormal (u := 0) one_pos one_pos i j
    simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e : (fun v => (1 * g v + (-1) * P v) * linBasis 1 1 0 j v) =
      fun v => g v * linBasis 1 1 0 j v - P v * linBasis 1 1 0 j v := by funext v; ring
  change ∫ v, (1 * g v + (-1) * P v) * linBasis 1 1 0 j v = 0
  rw [e, integral_sub i1 i2, hP, sub_self]

/-! ### The datum -/

/-- The datum is the sum of one with a Gaussian weight and one that is small in a weaker norm; both have zero moments. -/
private lemma split_datum {p p' : ℝ} (hp' : 6 < p') (hpp : p' < p) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ A₁ ≥ (1 : ℝ), ∀ D > 0, ∀ h : Vec3 → ℝ, Measurable h → (∀ᵐ v : Vec3, ang v ^ p * |h v| ≤ D) → ZM h →
      ∃ g : Vec3 → ℝ, Measurable g ∧ (∀ v, ang v ^ 2 / Real.sqrt (stdGas v) * |g v| ≤ A₁ * D) ∧ ZM g ∧
        ∀ᵐ v : Vec3, ang v ^ p * |1 * h v + (-1) * g v| ≤ (1 + δ) * D ∧
          ang v ^ p' * |1 * h v + (-1) * g v| ≤ δ * D := by
  have hMp := hom_std_pos
  have hpp' : 0 < p - p' := by linarith
  obtain ⟨Cc, hCc, hcorr⟩ := correction (by linarith : 6 < p)
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound (u := 0) one_pos one_pos
  let I := ∫ v : Vec3, ang v ^ (-(p' - 2))
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let X := (1 + Cc * (Ce * I)) / δ
  have hnum : 1 ≤ 1 + Cc * (Ce * I) := by
    have : 0 ≤ Cc * (Ce * I) := by positivity
    linarith
  have hX0 : 0 < X := div_pos (by linarith) hδ
  let N := X ^ (1 / (p - p'))
  have hN0 : 0 < N := Real.rpow_pos_of_pos hX0 _
  have hNX : N ^ (p - p') = X := by
    simp only [N]
    rw [← Real.rpow_mul hX0.le, one_div, inv_mul_cancel₀ hpp'.ne', Real.rpow_one]
  have hXδ : X⁻¹ * (1 + Cc * (Ce * I)) = δ := by simp only [X]; field_simp
  obtain ⟨Bw, hBw0, hBw⟩ : ∃ Bw > (0 : ℝ), ∀ v : Vec3, ang v ≤ N → linXWeight stdGas v ≤ Bw := by
    have hac : Continuous ang := by unfold ang angR; fun_prop
    have hc : Continuous (linXWeight stdGas) := by
      unfold linXWeight
      exact (hac.pow 2).div hom_std_cont.sqrt fun v => (Real.sqrt_pos.mpr (hMp v)).ne'
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Vec3) |N|).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun v hv => ?_⟩
    have h1 := hB v (by
      rw [mem_closedBall_zero_iff]; exact (norm_le_ang v).trans (hv.trans (le_abs_self N)))
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  refine ⟨Bw + 1, by linarith, ?_⟩
  intro D hD h hh hhb hz
  have ham := linS_measurable_ang
  let G : Set Vec3 := {v | ang v ≤ N ∧ ang v ^ p * |h v| ≤ D}
  have hGm : MeasurableSet G := (measurableSet_le ham measurable_const).inter
    (measurableSet_le ((ham.pow_const p).mul hh.norm) measurable_const)
  let g1 : Vec3 → ℝ := G.indicator h
  have hg1m : Measurable g1 := hh.indicator hGm
  have hg1b : ∀ v, ang v ^ p * |g1 v| ≤ D := fun v => by
    by_cases hv : v ∈ G
    · simp only [g1, indicator_of_mem hv]; exact hv.2
    · simp only [g1, indicator_of_notMem hv, abs_zero, mul_zero]; exact hD.le
  have hg1X : ∀ v, linXWeight stdGas v * |g1 v| ≤ Bw * D := fun v => by
    by_cases hv : v ∈ G
    · have h1 : |g1 v| ≤ D := (hom_unweight.mp (hg1b v)).trans (hom_bound_const (by linarith) hD.le v)
      exact mul_le_mul (hBw v hv.1) h1 (abs_nonneg _) hBw0.le
    · simp only [g1, indicator_of_notMem hv, abs_zero, mul_zero]; positivity
  -- the part that is cut off
  have hdiff : ∀ᵐ v : Vec3, ang v ^ p * |h v - g1 v| ≤ D ∧ ang v ^ p' * |h v - g1 v| ≤ X⁻¹ * D := by
    filter_upwards [hhb] with v hv
    have hav := ang_pos v
    by_cases hvN : ang v ≤ N
    · have hvG : v ∈ G := ⟨hvN, hv⟩
      have e : h v - g1 v = 0 := by simp only [g1, indicator_of_mem hvG]; ring
      rw [e]; simp only [abs_zero, mul_zero]; exact ⟨hD.le, by positivity⟩
    · have hvG : v ∉ G := fun hc => hvN hc.1
      have e : h v - g1 v = h v := by simp only [g1, indicator_of_notMem hvG]; ring
      rw [e]
      refine ⟨hv, ?_⟩
      have h1 : X ≤ ang v ^ (p - p') := by
        rw [← hNX]
        exact Real.rpow_le_rpow hN0.le (not_le.mp hvN).le hpp'.le
      have h2 : ang v ^ p = ang v ^ p' * ang v ^ (p - p') := by
        rw [← Real.rpow_add hav]; congr 1; ring
      rw [h2] at hv
      rw [← div_eq_inv_mul, le_div_iff₀ hX0]
      calc _ ≤ ang v ^ p' * |h v| * ang v ^ (p - p') :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg hav.le _) (abs_nonneg _))
        _ = ang v ^ p' * ang v ^ (p - p') * |h v| := by ring
        _ ≤ _ := hv
  have hdm : Measurable fun v => h v - g1 v := hh.sub hg1m
  obtain ⟨hdi, hdle⟩ := int_sq (p := p') (by linarith) hdm (hdiff.mono fun v hv => hv.2)
  have hbm : ∀ i, Measurable (linBasis 1 1 0 i) := fun i =>
    measurable_const.mul (linRawBasis_cont 0 1 i).measurable
  have hhi := int_moments (p := p) (by linarith) hh hhb
  have hcκ : ∀ i : Fin 5, |∫ v, g1 v * linBasis 1 1 0 i v| ≤ Ce * (X⁻¹ * D * I) := by
    intro i
    have hdom : ∀ v, ‖(h v - g1 v) * linBasis 1 1 0 i v‖ ≤ Ce * (ang v ^ 2 * |h v - g1 v|) := by
      intro v
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ |h v - g1 v| * (Ce * ang v ^ 2) := mul_le_mul_of_nonneg_left (hbd i v) (abs_nonneg _)
        _ = _ := by ring
    have i1 : Integrable fun v => (h v - g1 v) * linBasis 1 1 0 i v :=
      (hdi.const_mul Ce).mono' (hdm.mul (hbm i)).aestronglyMeasurable (Eventually.of_forall hdom)
    have i2 : Integrable fun v => h v * linBasis 1 1 0 i v := by
      refine ((int_sq (p := p) (by linarith) hh hhb).1.const_mul Ce).mono' (hh.mul (hbm i)).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ |h v| * (Ce * ang v ^ 2) := mul_le_mul_of_nonneg_left (hbd i v) (abs_nonneg _)
        _ = _ := by ring
    have h0 := (basis_int hhi).mp hz i
    have e : ∫ v, g1 v * linBasis 1 1 0 i v = -∫ v, (h v - g1 v) * linBasis 1 1 0 i v := by
      have e1 : (fun v => g1 v * linBasis 1 1 0 i v) =
          fun v => h v * linBasis 1 1 0 i v - (h v - g1 v) * linBasis 1 1 0 i v := by funext v; ring
      rw [e1, integral_sub i2 i1, h0, zero_sub]
    rw [e, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hdi.const_mul Ce) (Eventually.of_forall hdom)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hdle hCe.le
  obtain ⟨P, hPX, hPp, hPz⟩ := hcorr g1 hg1m ⟨D, Eventually.of_forall hg1b⟩ (Ce * (X⁻¹ * D * I)) (by positivity) hcκ
  have hκ : Cc * (Ce * (X⁻¹ * D * I)) = δ * D - X⁻¹ * D := by rw [← hXδ]; ring
  have hXD : 0 < X⁻¹ * D := by positivity
  rw [hκ] at hPX hPp
  refine ⟨fun v => 1 * g1 v + (-1) * P v, (hg1m.const_mul 1).add (hPX.1.const_mul (-1)), ?_, hPz, ?_⟩
  · intro v
    have hw := (linXWeight_pos (hMp v)).le
    have h1 : |1 * g1 v + (-1) * P v| ≤ |g1 v| + |P v| := by
      rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have h3 := hg1X v
    have h4 := hPX.2 v
    have h5 : δ * D ≤ D := mul_le_of_le_one_left hD.le hδ1
    change linXWeight stdGas v * _ ≤ _
    rw [mul_add] at h2
    linarith
  · filter_upwards [hdiff] with v hv
    have e : 1 * h v + (-1) * (1 * g1 v + (-1) * P v) = (h v - g1 v) + P v := by ring
    rw [e]
    have h1 := abs_add_le (h v - g1 v) (P v)
    have hq := Real.rpow_nonneg (ang_pos v).le p
    have hq' := Real.rpow_nonneg (ang_pos v).le p'
    have h2 := mul_le_mul_of_nonneg_left h1 hq
    have h3 := mul_le_mul_of_nonneg_left h1 hq'
    have h4 : ang v ^ p' * |P v| ≤ ang v ^ p * |P v| :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hpp.le) (abs_nonneg _)
    have h5 := hPp v
    rw [mul_add] at h2 h3
    constructor <;> linarith [hv.1, hv.2]

/-! ### Solutions with a source -/

/-- Solutions of the linear equation with a source `q`, `|q| ≤ ε ⟨v⟩^(1-p)`, on `[0, T]` with zero moments. -/
structure SrcCl (p T ε : ℝ) (h q : ℝ → Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  meas_q : Measurable (Function.uncurry q)
  bdd : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |h t v| ≤ B
  zm : ∀ t ∈ Icc 0 T, ZM (h t)
  src : ∀ t ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |q t v| ≤ ε * ang v
  sol : HomLinS 0 T h q

lemma SrcCl.shift {p T ε c : ℝ} {h q : ℝ → Vec3 → ℝ} (hh : SrcCl p (T + c) ε h q) (hc : 0 ≤ c) (hT : 0 ≤ T) :
    SrcCl p T ε (fun t => h (t + c)) (fun t => q (t + c)) := by
  have hmem : ∀ t ∈ Icc 0 T, t + c ∈ Icc 0 (T + c) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨B, hB⟩ := hh.bdd
  refine ⟨hh.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1 + c, q.2)),
    hh.meas_q.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1 + c, q.2)),
    ⟨B, fun t ht => hB _ (hmem t ht)⟩, fun t ht => hh.zm _ (hmem t ht), fun t ht => hh.src _ (hmem t ht), ?_⟩
  have h1 := hh.sol.sub (s₀ := 0 + c) (e' := T + c) (by linarith) (by linarith) le_rfl
  exact h1.shift

lemma SrcCl.sub_lin {p T ε : ℝ} (H : CitedInputs) (hp : 6 < p) (hT : 0 ≤ T) {h q b : ℝ → Vec3 → ℝ}
    (hh : SrcCl p T ε h q) (hbm : Measurable (Function.uncurry b)) (hbb : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ v : Vec3,
      ang v ^ p * |b t v| ≤ B) (hbz : ∀ t ∈ Icc 0 T, ZM (b t)) (hbs : HomLinS 0 T b fun _ _ => 0) :
    SrcCl p T ε (fun t v => 1 * h t v + (-1) * b t v) q := by
  obtain ⟨B1, hB1⟩ := hh.bdd
  obtain ⟨B2, hB2⟩ := hbb
  have hhm : ∀ s, Measurable (h s) := fun s => hh.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  have hbm' : ∀ s, Measurable (b s) := fun s => hbm.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  refine ⟨?_, hh.meas_q, ⟨B1 + B2, fun t ht => ?_⟩, fun t ht => ?_, hh.src, ?_⟩
  · have h1 : Measurable fun q : ℝ × Vec3 => h q.1 q.2 := hh.meas
    have h2 : Measurable fun q : ℝ × Vec3 => b q.1 q.2 := hbm
    exact (h1.const_mul 1).add (h2.const_mul (-1))
  · filter_upwards [hB1 t ht, hB2 t ht] with v h1 h2
    have h3 : |1 * h t v + (-1) * b t v| ≤ |h t v| + |b t v| := by
      rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; exact abs_sub _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (ang_pos v).le p)
    linarith
  · exact (hh.zm t ht).sub' (hbz t ht) (int_moments (by linarith) (hhm t) (hB1 t ht))
      (int_moments (by linarith) (hbm' t) (hB2 t ht))
  · obtain ⟨W, hW, hWb⟩ := hom_std_bound p (by linarith)
    let A := max W (max B1 B2)
    have hA : 0 ≤ A := hW.le.trans (le_max_left _ _)
    have hQ : ∀ s ∈ Icc 0 T, ∀ v, Qbilin stdGas (fun w => 1 * h s w + (-1) * b s w) v =
        1 * Qbilin stdGas (h s) v + (-1) * Qbilin stdGas (b s) v := by
      intro s hs v
      have hup : ∀ {B : ℝ} {f : Vec3 → ℝ}, B ≤ A → (∀ᵐ w : Vec3, ang w ^ p * |f w| ≤ B) →
          ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p) := by
        intro B f hB hf
        filter_upwards [hf] with w hw
        exact hom_unweight.mp (hw.trans hB)
      refine hom_Qbilin_lin H hp hA hom_std_cont.measurable (hhm s) (hbm' s) ?_
        (hup ((le_max_left _ _).trans (le_max_right _ _)) (hB1 s hs))
        (hup ((le_max_right _ _).trans (le_max_right _ _)) (hB2 s hs)) 1 (-1) v
      refine Eventually.of_forall fun w => ?_
      rw [abs_of_pos (hom_std_pos w)]
      exact (hWb w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (ang_pos w).le _))
    filter_upwards [hh.sol, hbs] with v h1 h2
    have hcg : ∀ s ∈ Icc 0 T, 2 * Qbilin stdGas (fun w => 1 * h s w + (-1) * b s w) v + q s v =
        (2 * Qbilin stdGas (h s) v + q s v) - (2 * Qbilin stdGas (b s) v + 0) := by
      intro s hs; rw [hQ s hs v]; ring
    constructor
    · refine (h1.1.sub h2.1).congr fun s hs => ?_
      rw [uIoc_of_le hT] at hs
      exact (hcg s ⟨hs.1.le, hs.2⟩).symm
    · intro s hs
      have hsub : uIcc 0 s ⊆ uIcc 0 T := by
        rw [uIcc_of_le hT, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
      have h3 : (∫ r in (0 : ℝ)..s, (2 * Qbilin stdGas (fun w => 1 * h r w + (-1) * b r w) v + q r v)) =
          (∫ r in (0 : ℝ)..s, (2 * Qbilin stdGas (h r) v + q r v)) -
            ∫ r in (0 : ℝ)..s, (2 * Qbilin stdGas (b r) v + 0) := by
        rw [← intervalIntegral.integral_sub (h1.1.mono_set hsub) (h2.1.mono_set hsub)]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hs.1] at hr
        exact hcg r ⟨hr.1, hr.2.trans hs.2⟩
      rw [h3, h1.2 s hs, h2.2 s hs]; ring

set_option maxHeartbeats 1600000 in
/-- After a fixed time a solution is the sum of one that decays exponentially and of one that is smaller. -/
private lemma src_step (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ T₀ > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∀ T ≥ T₀, ∀ ε ≥ (0 : ℝ),
      ∀ h q : ℝ → Vec3 → ℝ, SrcCl p T ε h q → ∀ D > 0,
      (∀ᵐ v : Vec3, ang v ^ p * |h 0 v| ≤ D) → ∃ r : ℝ → Vec3 → ℝ, SrcCl p T ε r q ∧
        (∀ t ≥ 0, ∀ᵐ v : Vec3, ang v ^ p * |h t v| ≤ C * Real.exp (-(lam * t)) * D + ang v ^ p * |r t v|) ∧
        ∀ᵐ v : Vec3, ang v ^ p * |r T₀ v| ≤ θ * D + C * ε := by
  obtain ⟨ν, hν, hνl⟩ := hom_std_nu
  obtain ⟨η, hη, Cd, hCd, hdec⟩ := homS_decay H hp hν hνl
  have hη0 := hη.1
  have hη1 := hη.2
  have hCd0 : 0 < Cd := by linarith
  let p' := (6 + p) / 2
  have hp' : 6 < p' := by simp only [p']; linarith
  have hpp' : p' < p := by simp only [p']; linarith
  obtain ⟨CS, hCS, hstab⟩ := homS_stab H hp'
  set I := ∫ w : Vec3, ang w ^ (-(p' - 1)) with hI
  have hIn : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let T₀ := Real.log (4 / η) / ν
  have h4η : 1 < 4 / η := by rw [lt_div_iff₀ hη0]; linarith
  have hT₀ : 0 < T₀ := div_pos (Real.log_pos h4η) hν
  have hexp : Real.exp (-(ν * (T₀ - 0))) = η / 4 := by
    have : ν * (T₀ - 0) = Real.log (4 / η) := by simp only [T₀]; field_simp; ring
    rw [this, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
  let E := CS * Real.exp (CS * T₀)
  have hE : 0 ≤ E := by positivity
  let X := Cd * (E * I) / η
  have hX : 0 ≤ X := by positivity
  let δ := η / 4 / (1 + X)
  have hδ : 0 < δ := by positivity
  have hδX : δ * (1 + X) = η / 4 := by simp only [δ]; field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [mul_nonneg hδ.le hX]
  obtain ⟨A₁, hA₁, hsplit⟩ := split_datum hp' hpp' hδ hδ1
  obtain ⟨lam, hlam, CF, hCF, hflow⟩ := flow_decay H hp
  let Cε := Cd / η * (E * I + 1)
  have hCε : 0 ≤ Cε := by positivity
  have hCA : 0 ≤ CF * A₁ := by positivity
  refine ⟨T₀, hT₀, 1 - η / 2, ⟨by linarith, by linarith⟩, 1 + CF * A₁ + Cε, by linarith, lam, hlam, ?_⟩
  intro T hT ε hε h q hh D hD h0
  have hT0 : 0 ≤ T := hT₀.le.trans hT
  have hh0 : Measurable (h 0) := hh.meas.comp (by fun_prop : Measurable fun w : Vec3 => ((0 : ℝ), w))
  obtain ⟨g0, hg0m, hg0X, hg0z, hg0d⟩ := hsplit D hD (h 0) hh0 h0 (hh.zm 0 ⟨le_rfl, hT0⟩)
  obtain ⟨b, hbm, hb0, hbz, hbs, hbb⟩ := hflow (A₁ * D) (by positivity) g0 hg0m hg0X hg0z
  let r : ℝ → Vec3 → ℝ := fun t v => 1 * h t v + (-1) * b t v
  have hr : SrcCl p T ε r q := hh.sub_lin H hp hT0 hbm
    ⟨CF * (A₁ * D), fun t ht => Eventually.of_forall fun v => (hbb t ht.1 v).trans (by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr ?_)
      have := mul_nonneg hlam.le ht.1; linarith)⟩ (fun t ht => hbz t ht.1) (hbs T hT0)
  have hrm : ∀ t, Measurable (r t) := fun t =>
    hr.meas.comp (by fun_prop : Measurable fun w : Vec3 => (t, w))
  refine ⟨r, hr, ?_, ?_⟩
  · intro t ht
    refine Eventually.of_forall fun v => ?_
    have h1 : |h t v| ≤ |b t v| + |r t v| := by
      have : h t v = b t v + r t v := by simp only [r]; ring
      calc |h t v| = |b t v + r t v| := by rw [this]
        _ ≤ _ := abs_add_le _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (ang_pos v).le p)
    have h3 := hbb t ht v
    have h4 : 0 ≤ (1 + Cε) * (Real.exp (-(lam * t)) * D) := by positivity
    rw [mul_add] at h2
    linarith
  · have hr0 : ∀ᵐ v : Vec3, ang v ^ p * |r 0 v| ≤ (1 + δ) * D ∧ ang v ^ p' * |r 0 v| ≤ δ * D := by
      simpa only [r, hb0] using hg0d
    have hsub : ∀ t ∈ Icc 0 T₀, t ∈ Icc 0 T := fun t ht => ⟨ht.1, ht.2.trans hT⟩
    have hwk : ∀ (x : ℝ) (v : Vec3), 0 ≤ x → ang v ^ p' * x ≤ ang v ^ p * x := fun x v hx =>
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hpp'.le) hx
    -- the weaker norm stays small
    have hweak : ∀ t ∈ Icc 0 T₀, ∀ᵐ v : Vec3, ang v ^ p' * |r t v| ≤ E * (δ * D + ε) := by
      intro t ht
      have h1 := hstab 0 T₀ r q hT₀.le hr.meas hr.meas_q
        (by
          obtain ⟨B, hB⟩ := hr.bdd
          refine ⟨B, fun s hs => ?_⟩
          filter_upwards [hB s (hsub s hs)] with v hv
          exact (hwk _ v (abs_nonneg _)).trans hv)
        (hr.sol.sub le_rfl hT₀.le hT) ε hε
        (fun s hs => by
          filter_upwards [hr.src s (hsub s hs)] with v hv
          exact (hwk _ v (abs_nonneg _)).trans hv)
        t ht (δ * D) (by positivity) (hr0.mono fun v hv => hv.2)
      filter_upwards [h1] with v hv
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
    let n := E * (δ * D + ε) * I
    have hn : ∀ t ∈ Icc 0 T₀, ∫ w, ang w * |r t w| ≤ n := by
      intro t ht
      refine linS_int_ang_le hp' (g := fun w => |r t w|) (hrm t).norm (fun w => abs_nonneg _) ?_
      filter_upwards [hweak t ht] with w hw
      exact hom_unweight.mp hw
    have hn0 : 0 ≤ n := by positivity
    let m := Cd * (n + ε) / η
    have hm0 : 0 ≤ m := by positivity
    have hmη : Cd * (n + ε) = η * m := by simp only [m]; field_simp
    have hmle : m = X * δ * D + Cε * ε := by simp only [m, n, X, Cε]; field_simp; ring
    let K := (1 + δ) * D + m
    have hD1 : 0 < (1 + δ) * D := by positivity
    have hK : 0 < K := by simp only [K]; linarith
    have hKη : (1 - η) * K + Cd * (n + ε) = K - η * ((1 + δ) * D) := by rw [hmη]; simp only [K]; ring
    have hdec' : ∀ s ∈ Icc 0 T₀, ∀ Y > 0, (∀ t ∈ Icc 0 T₀, ∀ᵐ v : Vec3, ang v ^ p * |r t v| ≤ Y) →
        ∀ᵐ v : Vec3, ang v ^ p * |r s v| ≤
            Real.exp (-(ν * (s - 0))) * ((1 + δ) * D) + ((1 - η) * Y + Cd * (n + ε)) ∧
          ang v ^ p * |r s v| ≤ max ((1 + δ) * D) ((1 - η) * Y + Cd * (n + ε)) := by
      intro s hs Y hY hrY
      exact hdec 0 s r q hs.1 hr.meas hr.meas_q (hr.sol.sub le_rfl hs.1 (hs.2.trans hT)) Y hY
        (fun t ht => hrY t ⟨ht.1, ht.2.trans hs.2⟩) n (fun t ht => hn t ⟨ht.1, ht.2.trans hs.2⟩) ε hε
        (fun t ht => hr.src t (hsub t ⟨ht.1, ht.2.trans hs.2⟩)) ((1 + δ) * D)
        (hr0.mono fun v hv => hv.1)
    have hsup : ∀ s ∈ Icc 0 T₀, ∀ᵐ v : Vec3, ang v ^ p * |r s v| ≤ K := by
      refine hom_absorb (θ := 1 - η) ⟨by linarith, by linarith⟩ ?_ ?_
      · obtain ⟨B, hB⟩ := hr.bdd
        refine ⟨B, fun s hs => ?_⟩
        filter_upwards [hB s (hsub s hs)] with v hv
        linarith
      · intro Y hY hrY s hs
        filter_upwards [hdec' s hs (K + Y) (by linarith) hrY] with v hv
        have h2 : 0 ≤ (1 - η) * Y := mul_nonneg (by linarith) hY.le
        refine hv.2.trans (max_le ?_ ?_)
        · have h1 : (1 + δ) * D ≤ K := le_add_of_nonneg_right hm0
          linarith
        · have h1 : 0 ≤ η * ((1 + δ) * D) := by positivity
          rw [mul_add]; linarith
    filter_upwards [hdec' T₀ ⟨hT₀.le, le_rfl⟩ K hK hsup] with v hv
    refine hv.1.trans ?_
    rw [hexp, hKη]
    have h1 : 0 ≤ (1 + CF * A₁) * ε := by positivity
    have h2 : (δ + X * δ) * D = η / 4 * D := by rw [← hδX]; ring
    have h3 : 0 ≤ η * δ * D := by positivity
    simp only [K]
    rw [hmle]
    linarith

/-- The iteration of the step. -/
private lemma src_iter (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ T₀ > (0 : ℝ), ∃ μ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ n : ℕ, ∃ c ≥ (0 : ℝ), ∀ ε ≥ (0 : ℝ),
      ∀ h q : ℝ → Vec3 → ℝ, SrcCl p (n * T₀) ε h q → ∀ D > 0, (∀ᵐ v : Vec3, ang v ^ p * |h 0 v| ≤ D) →
        ∀ᵐ v : Vec3, ang v ^ p * |h (n * T₀) v| ≤ μ ^ n * (1 + n * C) * D + c * ε := by
  obtain ⟨T₀, hT₀, θ, hθ, C, hC, lam, hlam, hstep⟩ := src_step H hp
  let μ := max θ (Real.exp (-(lam * T₀)))
  have hμ0 : 0 < μ := lt_of_lt_of_le hθ.1 (le_max_left _ _)
  have hμ1 : μ < 1 := max_lt hθ.2 (by
    have h1 := mul_pos hlam hT₀
    have h2 := Real.exp_lt_exp.mpr (show -(lam * T₀) < 0 by linarith)
    rwa [Real.exp_zero] at h2)
  refine ⟨T₀, hT₀, μ, ⟨hμ0, hμ1⟩, C, hC, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun ε hε h q hh D hD h0 => ?_⟩
    simpa using h0
  | succ n ih =>
    obtain ⟨c, hc, ih⟩ := ih
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨μ ^ n * (1 + n * C) * C + c, by positivity, fun ε hε h q hh D hD h0 => ?_⟩
    have hTe : ((n + 1 : ℕ) : ℝ) * T₀ = n * T₀ + T₀ := by push_cast; ring
    rw [hTe] at hh ⊢
    have hnT : 0 ≤ n * T₀ := by positivity
    obtain ⟨r, hr, hr1, hr2⟩ := hstep (n * T₀ + T₀) (by linarith) ε hε h q hh D hD h0
    have hD' : 0 < θ * D + C * ε := by
      have := mul_pos hθ.1 hD
      have : 0 ≤ C * ε := by positivity
      linarith
    have h1 := ih ε hε (fun t => r (t + T₀)) (fun t => q (t + T₀)) (hr.shift hT₀.le hnT) (θ * D + C * ε) hD'
      (by simpa only [zero_add] using hr2)
    filter_upwards [h1, hr1 (n * T₀ + T₀) (by linarith)] with v h2 h3
    have he : Real.exp (-(lam * (n * T₀ + T₀))) ≤ μ ^ (n + 1) := by
      have e : Real.exp (-(lam * (n * T₀ + T₀))) = Real.exp (-(lam * T₀)) ^ (n + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _
    have h4 : C * Real.exp (-(lam * (n * T₀ + T₀))) * D ≤ C * μ ^ (n + 1) * D := by gcongr
    have h5 : μ ^ n * (1 + n * C) * (θ * D + C * ε) ≤ μ ^ n * (1 + n * C) * (μ * D + C * ε) := by
      gcongr
      exact le_max_left _ _
    have h6 : C * μ ^ (n + 1) * D + μ ^ n * (1 + n * C) * (μ * D + C * ε) + c * ε =
        μ ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * C) * D + (μ ^ n * (1 + n * C) * C + c) * ε := by
      push_cast; ring
    linarith

/-- **The linear window:** after a fixed time the norm is at most a quarter of the one at the beginning, up to the source. -/
lemma linear_window (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ T > (0 : ℝ), ∃ c ≥ (0 : ℝ), ∀ ε ≥ (0 : ℝ), ∀ h q : ℝ → Vec3 → ℝ, SrcCl p T ε h q → ∀ D > 0,
      (∀ᵐ v : Vec3, ang v ^ p * |h 0 v| ≤ D) → ∀ᵐ v : Vec3, ang v ^ p * |h T v| ≤ 1 / 4 * D + c * ε := by
  obtain ⟨T₀, hT₀, μ, hμ, C, hC, hiter⟩ := src_iter H hp
  have hlim : Tendsto (fun n : ℕ => μ ^ n * (1 + n * C)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2
    have h2 := tendsto_self_mul_const_pow_of_lt_one hμ.1.le hμ.2
    have h3 := h1.add (h2.mul_const C)
    rw [zero_mul, zero_add] at h3
    refine h3.congr fun n => ?_
    ring
  obtain ⟨n, hn, hn1⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨c, hc, h⟩ := hiter n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  refine ⟨n * T₀, by positivity, c, hc, fun ε hε u q hu D hD h0 => ?_⟩
  filter_upwards [h ε hε u q hu D hD h0] with v hv
  have := mul_le_mul_of_nonneg_right hn.le hD.le
  linarith

end GasFollowsEuler.HomNear
