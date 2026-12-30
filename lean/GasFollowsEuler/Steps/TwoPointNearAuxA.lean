-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointMoments

public import GasFollowsEuler.Steps.TwoPointParts

public import GasFollowsEuler.Steps.TwoPressAuxB

public import GasFollowsEuler.Steps.TwoMacroAux

public import GasFollowsEuler.Steps.ErrDenseAux

public import GasFollowsEuler.Steps.ErrLinearAux

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

import all GasFollowsEuler.Steps.ChangeRef

import GasFollowsEuler.Steps.CorrLinearAux

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the pointwise bound near the wave

Integrals of `|g - M̄|` with weights that are cut off at the radius `R`, integrals over balls in the units of the bulk, and the tails of
Maxwellians.
-/

namespace GasFollowsEuler.NearAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma ang_ge_one (v : Vec3) : 1 ≤ ang v := one_le_ang v

/-- `∫ ⟨v⟩^k e^{⟨v⟩} M̄ dv` is bounded for the states in a box. -/
lemma exp_moment {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → Integrable (fun v => ang v ^ k * Real.exp (ang v) * S.gas v) ∧
      (∫ v, ang v ^ k * Real.exp (ang v) * S.gas v) ≤ C := by
  obtain ⟨c, hc, C, hC, hb⟩ := SFlow.box_gas_between hm hB
  have hB0 : 0 < B := by linarith
  -- the exponential is absorbed by a Gaussian with twice the temperature
  set q : ℝ := (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) / (2 * Real.pi * (4 * B)) ^ (-(3 : ℝ) / 2) with hq
  have hq0 : 0 < q := by positivity
  set E : ℝ := q * Real.exp (1 + 2 * B) with hE
  have hE0 : 0 < E := by positivity
  have hpt : ∀ v : Vec3, Real.exp (ang v) * maxwellian 1 0 (2 * B) v ≤ E * maxwellian 1 0 (4 * B) v := by
    intro v
    have h1 : ang v ≤ 1 + ‖v‖ := by
      have := ang_sq v
      have h0 := ang_ge_one v
      nlinarith [norm_nonneg v]
    have h2 : ang v + -‖v - 0‖ ^ 2 / (2 * (2 * B)) ≤ 1 + 2 * B + -‖v - 0‖ ^ 2 / (2 * (4 * B)) := by
      rw [sub_zero]
      have h3 : ‖v‖ ≤ 2 * B + ‖v‖ ^ 2 / (8 * B) := by
        have : 0 ≤ (‖v‖ - 4 * B) ^ 2 / (8 * B) := by positivity
        have e : (‖v‖ - 4 * B) ^ 2 / (8 * B) = ‖v‖ ^ 2 / (8 * B) - ‖v‖ + 2 * B := by field_simp; ring
        linarith
      have e1 : -‖v‖ ^ 2 / (2 * (2 * B)) = -(2 * (‖v‖ ^ 2 / (8 * B))) := by field_simp; ring
      have e2 : -‖v‖ ^ 2 / (2 * (4 * B)) = -(‖v‖ ^ 2 / (8 * B)) := by field_simp; ring
      rw [e1, e2]
      linarith
    have h4 : 0 < (2 * Real.pi * (4 * B)) ^ (-(3 : ℝ) / 2) := by positivity
    unfold maxwellian
    calc Real.exp (ang v) * (1 * (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - 0‖ ^ 2 / (2 * (2 * B))))
        = (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) * Real.exp (ang v + -‖v - 0‖ ^ 2 / (2 * (2 * B))) := by rw [Real.exp_add]; ring
      _ ≤ (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) * Real.exp (1 + 2 * B + -‖v - 0‖ ^ 2 / (2 * (4 * B))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
      _ = _ := by rw [hE, hq, Real.exp_add]; field_simp
  have hi := CorrAux.maxwellian_moment (k : ℝ) (Nat.cast_nonneg k) (m0 := 1) (temp := 4 * B) one_pos (by linarith) 0
  simp only [Real.rpow_natCast] at hi
  set J := ∫ v : Vec3, ang v ^ k * maxwellian 1 0 (4 * B) v with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => mul_nonneg (pow_nonneg (ang_pos v).le k) (maxwellian_pos one_pos (by linarith) 0 v).le
  have hCEJ : 0 ≤ C * E * J := by positivity
  refine ⟨1 + C * E * J, by linarith, fun S hS => ?_⟩
  have hS0 : ∀ v, 0 < S.gas v := SFlow.box_gas_pos hm hS
  have hle : ∀ v, ang v ^ k * Real.exp (ang v) * S.gas v ≤ C * E * (ang v ^ k * maxwellian 1 0 (4 * B) v) := by
    intro v
    have ha : 0 ≤ ang v ^ k := pow_nonneg (ang_pos v).le k
    calc _ ≤ ang v ^ k * Real.exp (ang v) * (C * maxwellian 1 0 (2 * B) v) :=
          mul_le_mul_of_nonneg_left (hb S hS v).2 (by positivity)
      _ = C * ang v ^ k * (Real.exp (ang v) * maxwellian 1 0 (2 * B) v) := by ring
      _ ≤ C * ang v ^ k * (E * maxwellian 1 0 (4 * B) v) := mul_le_mul_of_nonneg_left (hpt v) (by positivity)
      _ = _ := by ring
  have hmeas : Measurable fun v => ang v ^ k * Real.exp (ang v) * S.gas v :=
    ((measurable_ang.pow_const k).mul (Real.measurable_exp.comp measurable_ang)).mul (SFlow.gas_meas S)
  have hint : Integrable fun v => ang v ^ k * Real.exp (ang v) * S.gas v := by
    refine (hi.const_mul (C * E)).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le k) (Real.exp_pos _).le) (hS0 v).le)]
    exact hle v
  refine ⟨hint, (integral_mono hint (hi.const_mul (C * E)) hle).trans ?_⟩
  rw [integral_const_mul]
  linarith

/-- The weight `⟨v⟩ min(⟨v⟩, R)^k`. -/
noncomputable def cutW (k : ℕ) (r : ℝ) (v : Vec3) : ℝ := ang v * min (ang v) r ^ k

lemma cutW_meas (k : ℕ) (r : ℝ) : Measurable (cutW k r) :=
  measurable_ang.mul ((measurable_ang.min measurable_const).pow_const k)

lemma min_nonneg_ang {r : ℝ} (hr : 1 ≤ r) (v : Vec3) : 0 ≤ min (ang v) r := le_min (ang_pos v).le (by linarith)

lemma cutW_nonneg (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (v : Vec3) : 0 ≤ cutW k r v :=
  mul_nonneg (ang_pos v).le (pow_nonneg (min_nonneg_ang hr v) k)

lemma cutW_le (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (v : Vec3) : cutW k r v ≤ r ^ k * ang v := by
  unfold cutW
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (min_nonneg_ang hr v) (min_le_right _ _) k) (ang_pos v).le

lemma cutW_le' (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (v : Vec3) : cutW k r v ≤ ang v ^ (k + 1) := by
  unfold cutW
  rw [pow_succ, mul_comm (ang v ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (min_nonneg_ang hr v) (min_le_left _ _) k) (ang_pos v).le

/-- **The weighted distance to the wave.** For every `R ≥ 1` the integral of `⟨v⟩ min(⟨v⟩, R)^k |g - M̄|` is at most
`C (𝖾^{1/2} + R^k 𝖾)`: Young's inequality with a parameter that depends on `𝖾`. -/
theorem weighted_dist {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g → ∀ r ≥ (1 : ℝ),
      Integrable (fun v => cutW k r v * |g v - S.gas v|) ∧
      (∫ v, cutW k r v * |g v - S.gas v|) ≤ C * (Real.sqrt (velEnt g S.gas) + r ^ k * velEnt g S.gas) := by
  obtain ⟨C, hC, hmom⟩ := exp_moment hm hB (2 * k + 2)
  refine ⟨1 + C, by linarith, fun S hS g hg r hr => ?_⟩
  obtain ⟨hMi, hMb⟩ := hmom S hS
  obtain ⟨hhi, he0, -⟩ := velEnt_facts hm hS hg
  have hS0 : ∀ v, 0 < S.gas v := SFlow.box_gas_pos hm hS
  have hrk : 0 < r ^ k := by positivity
  set e := velEnt g S.gas with he
  have hmeas : Measurable fun v => cutW k r v * |g v - S.gas v| :=
    (cutW_meas k r).mul (continuous_abs.measurable.comp (hg.meas.sub (SFlow.gas_meas S)))
  -- the inequality with the parameter `s`
  have hpt : ∀ s : ℝ, 0 < s → s * r ^ k ≤ 1 → ∀ v, cutW k r v * |g v - S.gas v| ≤
      s⁻¹ * relDensity (g v) (S.gas v) + s * (ang v ^ (2 * k + 2) * Real.exp (ang v) * S.gas v) := by
    intro s hs hsr v
    set l := s * cutW k r v with hl
    have hw := cutW_nonneg k hr v
    have hl0 : 0 ≤ l := mul_nonneg hs.le hw
    have h1 := young_rel (hg.nonneg v) (hS0 v) hl0
    have h2 := exp_rem_le hl0
    have h3 : l ≤ ang v := by
      calc l ≤ s * (r ^ k * ang v) := mul_le_mul_of_nonneg_left (cutW_le k hr v) hs.le
        _ = s * r ^ k * ang v := by ring
        _ ≤ 1 * ang v := mul_le_mul_of_nonneg_right hsr (ang_pos v).le
        _ = ang v := one_mul _
    have h4 : l ^ 2 ≤ s ^ 2 * ang v ^ (2 * k + 2) := by
      have h5 := pow_le_pow_left₀ hw (cutW_le' k hr v) 2
      rw [hl, mul_pow]
      refine mul_le_mul_of_nonneg_left (h5.trans (le_of_eq ?_)) (sq_nonneg s)
      rw [← pow_mul]; congr 1; ring
    have h6 : Real.exp l - 1 - l ≤ s ^ 2 * ang v ^ (2 * k + 2) * Real.exp (ang v) :=
      h2.trans (mul_le_mul h4 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by have := ang_pos v; positivity))
    have h7 := mul_le_mul_of_nonneg_left h6 (hS0 v).le
    have h8 : cutW k r v * |g v - S.gas v| = s⁻¹ * (l * |g v - S.gas v|) := by rw [hl]; field_simp
    rw [h8]
    calc _ ≤ s⁻¹ * (relDensity (g v) (S.gas v) + S.gas v * (s ^ 2 * ang v ^ (2 * k + 2) * Real.exp (ang v))) :=
          mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (inv_pos.2 hs).le
      _ = _ := by field_simp
  have hnn : ∀ v, 0 ≤ cutW k r v * |g v - S.gas v| := fun v => mul_nonneg (cutW_nonneg k hr v) (abs_nonneg _)
  have hiR : ∀ s : ℝ, Integrable fun v => s⁻¹ * relDensity (g v) (S.gas v) + s * (ang v ^ (2 * k + 2) * Real.exp (ang v) * S.gas v) :=
    fun s => (hhi.const_mul _).add (hMi.const_mul _)
  have hint : Integrable fun v => cutW k r v * |g v - S.gas v| := by
    refine (hiR (r ^ k)⁻¹).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn v)]
    exact hpt _ (inv_pos.2 hrk) (by rw [inv_mul_cancel₀ hrk.ne']) v
  refine ⟨hint, ?_⟩
  have key : ∀ s : ℝ, 0 < s → s * r ^ k ≤ 1 → (∫ v, cutW k r v * |g v - S.gas v|) ≤ s⁻¹ * e + s * C := by
    intro s hs hsr
    refine (integral_mono hint (hiR s) (hpt s hs hsr)).trans ?_
    rw [integral_add (hhi.const_mul _) (hMi.const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hMb hs.le)
  have hsq := Real.sq_sqrt he0
  have hsn := Real.sqrt_nonneg e
  rcases le_total (Real.sqrt e * r ^ k) 1 with hsm | hla
  · rcases hsn.eq_or_lt with hz | hz
    · -- the entropy is zero
      have hz' : e = 0 := by rw [← hsq, ← hz]; ring
      rw [hz', Real.sqrt_zero, mul_zero, add_zero, mul_zero]
      refine le_of_forall_pos_le_add fun η hη => ?_
      set s := min (r ^ k)⁻¹ (η / C) with hs
      have hs0 : 0 < s := lt_min (inv_pos.2 hrk) (by positivity)
      have h1 := key s hs0 (by
        calc s * r ^ k ≤ (r ^ k)⁻¹ * r ^ k := mul_le_mul_of_nonneg_right (min_le_left _ _) hrk.le
          _ = 1 := inv_mul_cancel₀ hrk.ne')
      rw [hz', mul_zero, zero_add] at h1
      have h2 : s * C ≤ η := by
        calc s * C ≤ η / C * C := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          _ = η := by field_simp
      linarith
    · have h1 := key _ hz hsm
      have h2 : (Real.sqrt e)⁻¹ * e = Real.sqrt e := by
        nth_rewrite 2 [← hsq]; field_simp
      rw [h2] at h1
      have h3 : 0 ≤ (1 + C) * (r ^ k * e) := by positivity
      rw [mul_add]
      linarith
  · have h1 := key _ (inv_pos.2 hrk) (by rw [inv_mul_cancel₀ hrk.ne'])
    rw [inv_inv] at h1
    have h2 : (r ^ k)⁻¹ ≤ Real.sqrt e := by
      rw [inv_le_iff_one_le_mul₀ hrk]; exact hla
    have h3 : (r ^ k)⁻¹ * C ≤ Real.sqrt e * C := mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : 0 ≤ C * (r ^ k * e) := by positivity
    have e4 : (1 + C) * (Real.sqrt e + r ^ k * e) = Real.sqrt e + r ^ k * e + Real.sqrt e * C + C * (r ^ k * e) := by ring
    rw [e4]
    linarith

/-! ### Integrals in the units of a ball -/

lemma affine_int (U : Vec3) {r : ℝ} (hr : 0 < r) (F : Vec3 → ℝ) : ∫ v, F v = r ^ 3 * ∫ z, F (U + r • z) := by
  have h1 := Measure.integral_comp_smul (volume : Measure Vec3) (fun y => F (U + y)) r
  have h2 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [h2, integral_add_left_eq_self F U, abs_of_pos (by positivity), smul_eq_mul] at h1
  rw [h1]
  field_simp

/-- The integral over the ball with the center `U` and the radius `R r`, or over its complement. -/
lemma affine_set (U : Vec3) {r : ℝ} (hr : 0 < r) (R : ℝ) (F : Vec3 → ℝ) :
    (∫ v in Metric.closedBall U (R * r), F v) = r ^ 3 * ∫ z in Metric.closedBall (0 : Vec3) R, F (U + r • z) := by
  have hmem : ∀ z : Vec3, U + r • z ∈ Metric.closedBall U (R * r) ↔ z ∈ Metric.closedBall (0 : Vec3) R := fun z => by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_zero_right, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_comm]
    exact mul_le_mul_iff_left₀ hr
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, ← integral_indicator Metric.isClosed_closedBall.measurableSet,
    affine_int U hr]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Metric.closedBall (0 : Vec3) R
  · simp only [indicator_of_mem hz, indicator_of_mem ((hmem z).2 hz)]
  · simp only [indicator_of_notMem hz, indicator_of_notMem fun h => hz ((hmem z).1 h)]

lemma affine_compl (U : Vec3) {r : ℝ} (hr : 0 < r) (R : ℝ) (F : Vec3 → ℝ) :
    (∫ v in (Metric.closedBall U (R * r))ᶜ, F v) = r ^ 3 * ∫ z in (Metric.closedBall (0 : Vec3) R)ᶜ, F (U + r • z) := by
  have hmem : ∀ z : Vec3, U + r • z ∈ (Metric.closedBall U (R * r))ᶜ ↔ z ∈ (Metric.closedBall (0 : Vec3) R)ᶜ := fun z => by
    rw [mem_compl_iff, mem_compl_iff, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_zero_right, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    exact not_congr (mul_le_mul_iff_left₀ hr)
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl, ← integral_indicator Metric.isClosed_closedBall.measurableSet.compl,
    affine_int U hr]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (Metric.closedBall (0 : Vec3) R)ᶜ
  · simp only [indicator_of_mem hz, indicator_of_mem ((hmem z).2 hz)]
  · simp only [indicator_of_notMem hz, indicator_of_notMem fun h => hz ((hmem z).1 h)]

lemma maxwellian_scaled {ρ α θ r : ℝ} (hr : 0 < r) (hθ : 0 < θ) (Uc U z : Vec3) :
    r ^ 3 * maxwellian (ρ * α) (Uc + r • U) (r ^ 2 * θ) (Uc + r • z) = ρ * maxwellian α U θ z := by
  have h1 : Uc + r • z - (Uc + r • U) = r • (z - U) := by rw [smul_sub]; abel
  have h2 : (2 * Real.pi * (r ^ 2 * θ)) ^ (-(3 : ℝ) / 2) = (r ^ 3)⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by
    rw [show 2 * Real.pi * (r ^ 2 * θ) = r ^ 2 * (2 * Real.pi * θ) by ring, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le]
    norm_num
  unfold maxwellian
  rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h3 : -(r * ‖z - U‖) ^ 2 / (2 * (r ^ 2 * θ)) = -‖z - U‖ ^ 2 / (2 * θ) := by field_simp
  rw [h3]
  field_simp

lemma ang_affine {K : ℝ} (hK : 1 ≤ K) {U : Vec3} {r : ℝ} (hU : ‖U‖ ≤ K) (hr0 : 0 ≤ r) (hr : r ≤ K) (z : Vec3) :
    ang (U + r • z) ≤ 3 * K * ang z := by
  have h1 : ‖U + r • z‖ ≤ K + K * ‖z‖ := by
    refine (norm_add_le _ _).trans (add_le_add hU ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg z)
  have h2 : ang (U + r • z) ≤ 1 + ‖U + r • z‖ := by
    have := ang_sq (U + r • z)
    nlinarith [norm_nonneg (U + r • z), ang_ge_one (U + r • z)]
  have h3 := norm_le_ang z
  have h4 := ang_ge_one z
  have h5 : K * ‖z‖ ≤ K * ang z := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h6 : K ≤ K * ang z := le_mul_of_one_le_right (by linarith) h4
  nlinarith

/-- The tail of a Maxwellian with parameters in a compact set, outside of the ball with the center `U` and the radius `R r`. -/
lemma ball_tail {P K : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (N k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (ρ : ℝ) (V : Vec3) (θ : ℝ), ErrDenseAux.ParBox P ρ V θ → ∀ (U : Vec3) (r : ℝ), ‖U‖ ≤ K → K⁻¹ ≤ r →
      ∀ R ≥ (1 : ℝ), Integrable (fun v => ang v ^ k * maxwellian ρ V θ v) ∧
        (∫ v, ang v ^ k * maxwellian ρ V θ v) ≤ C ∧
        (∫ v in (Metric.closedBall U (R * r))ᶜ, ang v ^ k * maxwellian ρ V θ v) ≤ C * (R ^ N)⁻¹ := by
  have hP0 : 0 < P := by linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨K₁, hK₁, hb⟩ := ErrDenseAux.maxwellian_le_ang hP (q := (N + k + 4 : ℕ)) (Nat.cast_nonneg _)
  have hJi := integrable_ang_rpow_neg (α := (4 : ℝ)) (by norm_num)
  set J := ∫ v : Vec3, ang v ^ (-(4 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  set Z := (2 * K ^ 2) ^ N with hZ
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by nlinarith)
  have hZJ : 0 ≤ Z * (K₁ * J) := by positivity
  refine ⟨1 + Z * (K₁ * J), by linarith, ?_⟩
  intro ρ V θ hbox U r hU hr R hR
  have hρ : 0 < ρ := (inv_pos.2 hP0).trans_le hbox.ρ_ge
  have hθ : 0 < θ := (inv_pos.2 hP0).trans_le hbox.θ_ge
  have hM0 : ∀ v, 0 < maxwellian ρ V θ v := maxwellian_pos hρ hθ V
  have hle : ∀ j ≤ N, ∀ v, ang v ^ (j + k) * maxwellian ρ V θ v ≤ K₁ * ang v ^ (-(4 : ℝ)) := by
    intro j hj v
    have ha := ang_pos v
    calc _ ≤ ang v ^ (N + k) * (K₁ * ang v ^ (-((N + k + 4 : ℕ) : ℝ))) :=
          mul_le_mul (pow_le_pow_right₀ (ang_ge_one v) (by omega)) (hb ρ V θ hbox v) (hM0 v).le (by positivity)
      _ = K₁ * (ang v ^ ((N + k : ℕ) : ℝ) * ang v ^ (-((N + k + 4 : ℕ) : ℝ))) := by rw [Real.rpow_natCast]; ring
      _ = _ := by
          rw [← Real.rpow_add ha]
          congr 2
          push_cast
          ring
  have hmeas : ∀ j : ℕ, Measurable fun v => ang v ^ j * maxwellian ρ V θ v := fun j =>
    (measurable_ang.pow_const j).mul (ErrDenseAux.measurable_maxwellian _ _ _)
  have hint : ∀ j ≤ N, Integrable fun v => ang v ^ (j + k) * maxwellian ρ V θ v := fun j hj => by
    refine (hJi.const_mul K₁).mono' (hmeas _).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le _) (hM0 v).le)]
    exact hle j hj v
  have hbd : ∀ j ≤ N, (∫ v, ang v ^ (j + k) * maxwellian ρ V θ v) ≤ K₁ * J := fun j hj => by
    refine (integral_mono (hint j hj) (hJi.const_mul K₁) (hle j hj)).trans ?_
    rw [integral_const_mul]
  have h0 := hint 0 (Nat.zero_le _)
  have h0' := hbd 0 (Nat.zero_le _)
  rw [zero_add] at h0 h0'
  have hKJ : 0 ≤ K₁ * J := by positivity
  refine ⟨h0, h0'.trans (by nlinarith), ?_⟩
  have hRN : 0 < R ^ N := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hRN, mul_comm, ← integral_const_mul]
  have hpt : ∀ v ∈ (Metric.closedBall U (R * r))ᶜ, R ^ N * (ang v ^ k * maxwellian ρ V θ v) ≤
      Z * (ang v ^ (N + k) * maxwellian ρ V θ v) := by
    intro v hv
    rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hv
    have h1 : R ≤ 2 * K ^ 2 * ang v := by
      have h2 : R * K⁻¹ ≤ ‖v - U‖ := (mul_le_mul_of_nonneg_left hr (by linarith)).trans hv.le
      have h3 : ‖v - U‖ ≤ ang v + K := (norm_sub_le _ _).trans (add_le_add (norm_le_ang v) hU)
      have h4 : R ≤ K * (ang v + K) := by
        have h5 := mul_le_mul_of_nonneg_left (h2.trans h3) hK0.le
        have h6 : K * (R * K⁻¹) = R := by field_simp
        rwa [h6] at h5
      have h7 := ang_ge_one v
      nlinarith [mul_nonneg (sub_nonneg.2 hK) hK0.le, mul_nonneg (mul_nonneg hK0.le hK0.le) (sub_nonneg.2 h7),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hK) hK0.le) (ang_pos v).le]
    have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ R) h1 N
    rw [mul_pow] at h2
    calc _ ≤ (2 * K ^ 2) ^ N * ang v ^ N * (ang v ^ k * maxwellian ρ V θ v) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg (ang_pos v).le _) (hM0 v).le)
      _ = _ := by rw [hZ, pow_add]; ring
  have hNi := (hint N le_rfl).const_mul Z
  calc _ ≤ ∫ v in (Metric.closedBall U (R * r))ᶜ, Z * (ang v ^ (N + k) * maxwellian ρ V θ v) :=
        setIntegral_mono_on (h0.const_mul _).integrableOn hNi.integrableOn Metric.isClosed_closedBall.measurableSet.compl hpt
    _ ≤ ∫ v, Z * (ang v ^ (N + k) * maxwellian ρ V θ v) :=
        setIntegral_le_integral hNi (Eventually.of_forall fun v =>
          mul_nonneg (by linarith) (mul_nonneg (pow_nonneg (ang_pos v).le _) (hM0 v).le))
    _ ≤ Z * (K₁ * J) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hbd N le_rfl) (by linarith)
    _ ≤ _ := by linarith

end GasFollowsEuler.NearAux
