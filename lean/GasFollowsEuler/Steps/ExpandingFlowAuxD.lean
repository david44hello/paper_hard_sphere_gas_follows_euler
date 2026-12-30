-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxC

public import GasFollowsEuler.Steps.BurgersX

@[expose] public section

/-!
# The decay of the slopes and of the second derivatives of an expanding solution
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- An expanding solution: both functions `r`, `s` do not decrease in `y`, and the speed is `K₀ c⁴` on the range of `c`. -/
structure ExpSol (F : ℝ → ℝ) (c₀ V K₀ a b L δ : ℝ) (r s : ℝ → ℝ → ℝ) : Prop where
  speed : Speed F c₀ V
  sol : GSol F δ r s
  δ_pos : 0 < δ
  a_pos : 0 < a
  K_pos : 0 < K₀
  L_nonneg : 0 ≤ L
  law : ∀ c ∈ Ioo a b, F c = K₀ * c ^ 4
  range : ∀ y y', (r 0 y - s 0 y') / 6 ∈ Ioo a b
  flat : ∀ y, L ≤ |y| → deriv (r 0) y = 0 ∧ deriv (s 0) y = 0
  mono : ∀ y, 0 ≤ deriv (r 0) y ∧ 0 ≤ deriv (s 0) y
  rangeT : ∀ t > -δ, ∀ y, (r t y - s t y) / 6 ∈ Ioo a b

/-- Powers of `1 + s` and `1 + t` for `s = t - T`. -/
theorem shift_rpow {T t s e : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hs : 0 ≤ s) (h : 1 + t ≤ (1 + T) * (1 + s)) (he : e ≤ 0)
    (he' : -1 ≤ e) : (1 + s) ^ e ≤ (1 + T) * (1 + t) ^ e := by
  have h1 : (1 + t) / (1 + T) ≤ 1 + s := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 0 < (1 + t) / (1 + T) := by positivity
  calc (1 + s) ^ e ≤ ((1 + t) / (1 + T)) ^ e := Real.rpow_le_rpow_of_nonpos h2 h1 he
    _ = (1 + T) ^ (-e) * (1 + t) ^ e := by
        rw [Real.div_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith)]
        ring
    _ ≤ (1 + T) ^ (1 : ℝ) * (1 + t) ^ e := by
        have : 0 ≤ (1 + t) ^ e := Real.rpow_nonneg (by linarith) _
        have : (1 + T) ^ (-e) ≤ (1 + T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        gcongr
    _ = _ := by rw [Real.rpow_one]

theorem lintegral_le_of_support {f : ℝ → ℝ} {B M : ℝ} (hB : ∀ y, f y ≤ B) (hB0 : 0 ≤ B) (hM : ∀ y, M < |y| → f y = 0) (hM0 : 0 ≤ M) :
    (∫⁻ y, ENNReal.ofReal (f y)) ≤ ENNReal.ofReal (B * (2 * M)) := by
  have h1 : ∀ y, ENNReal.ofReal (f y) ≤ (Icc (-M) M).indicator (fun _ => ENNReal.ofReal B) y := by
    intro y
    by_cases hy : y ∈ Icc (-M) M
    · rw [indicator_of_mem hy]; exact ENNReal.ofReal_le_ofReal (hB y)
    · rw [indicator_of_notMem hy, hM y (by
        by_contra hcon
        exact hy (abs_le.1 (not_lt.1 hcon)))]
      simp
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul hB0]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ}

theorem GSol.mirror (h : GSol F δ r s) : GSol F δ (fun t y => -s t (-y)) (fun t y => -r t (-y)) := by
  refine ⟨?_, ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Function.uncurry s (q.1, -q.2)) (Ioi (-δ) ×ˢ univ) :=
      ContDiffOn.comp h.smooth_s (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
    exact h1.neg
  · have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Function.uncurry r (q.1, -q.2)) (Ioi (-δ) ×ˢ univ) :=
      ContDiffOn.comp h.smooth_r (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
    exact h1.neg
  · rw [deriv_neg_reflect]
    refine ((h.eq_s t ht (-y)).fun_neg).congr_deriv ?_
    ring_nf
  · rw [deriv_neg_reflect]
    refine ((h.eq_r t ht (-y)).fun_neg).congr_deriv ?_
    ring_nf

theorem ExpSol.mirror (h : ExpSol F c₀ V K₀ a b L δ r s) :
    ExpSol F c₀ V K₀ a b L δ (fun t y => -s t (-y)) (fun t y => -r t (-y)) := by
  refine ⟨h.speed, h.sol.mirror, h.δ_pos, h.a_pos, h.K_pos, h.L_nonneg, h.law, fun y y' => ?_, fun y hy => ?_, fun y => ?_,
    fun t ht y => ?_⟩
  · have := h.range (-y') (-y)
    rwa [show (-s 0 (-y) - -r 0 (-y')) / 6 = (r 0 (-y') - s 0 (-y)) / 6 by ring]
  · rw [deriv_neg_reflect, deriv_neg_reflect]
    exact (h.flat (-y) (by rwa [abs_neg])).symm
  · rw [deriv_neg_reflect, deriv_neg_reflect]
    exact (h.mono (-y)).symm
  · have := h.rangeT t ht (-y)
    rwa [show (-s t (-y) - -r t (-y)) / 6 = (r t (-y) - s t (-y)) / 6 by ring]

theorem ExpSol.rsol (h : ExpSol F c₀ V K₀ a b L δ r s) (T : ℝ) : RSol F T r s := h.sol.rsol h.δ_pos T

theorem mem_slab {t : ℝ} (ht : 0 ≤ t) : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith⟩

theorem ExpSol.foot_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ∃ x, y - V * t ≤ x ∧ x ≤ y - c₀ * t ∧ r t y = r 0 x ∧ ∃ e > (0 : ℝ), deriv (r t) y = e * deriv (r 0) x :=
  (h.rsol (t + 1)).foot_r h.speed (mem_slab ht) y

theorem ExpSol.foot_s (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ∃ x, y + c₀ * t ≤ x ∧ x ≤ y + V * t ∧ s t y = s 0 x ∧ ∃ e > (0 : ℝ), deriv (s t) y = e * deriv (s 0) x :=
  (h.rsol (t + 1)).foot_s h.speed (mem_slab ht) y

theorem ExpSol.range_t (h : ExpSol F c₀ V K₀ a b L δ r s) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (y y' : ℝ) :
    (r t y - s t' y') / 6 ∈ Ioo a b := by
  obtain ⟨x₁, -, -, e₁, -⟩ := h.foot_r ht y
  obtain ⟨x₂, -, -, e₂, -⟩ := h.foot_s ht' y'
  rw [e₁, e₂]; exact h.range _ _

theorem ExpSol.slope_nonneg (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : 0 ≤ deriv (r t) y := by
  obtain ⟨x, -, -, -, e, he, h1⟩ := h.foot_r ht y
  rw [h1]; exact mul_nonneg he.le (h.mono x).1

theorem ExpSol.slope_nonneg_s (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : 0 ≤ deriv (s t) y := by
  obtain ⟨x, -, -, -, e, he, h1⟩ := h.foot_s ht y
  rw [h1]; exact mul_nonneg he.le (h.mono x).2

theorem ExpSol.smooth_slice (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ (⊤ : ℕ∞) (r t) :=
  (h.rsol (t + 1)).smooth_r.slice (mem_slab ht)

theorem ExpSol.hasDeriv_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    HasDerivAt (r t) (deriv (r t) y) y := (((h.smooth_slice ht).differentiable (by simp)) y).hasDerivAt

theorem ExpSol.hasDeriv_ry (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    HasDerivAt (deriv (r t)) (deriv (deriv (r t)) y) y :=
  ((((contDiff_infty_iff_deriv).1 (h.smooth_slice ht)).2.differentiable (by simp)) y).hasDerivAt

theorem ExpSol.monotone_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) : Monotone (r t) :=
  monotone_of_deriv_nonneg (fun y => (h.hasDeriv_r ht y).differentiableAt) (h.slope_nonneg ht)

/-- `r` is constant on the left side of the wave. -/
theorem ExpSol.left_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : y ≤ c₀ * t - L) :
    r t y = r 0 (-L) := by
  obtain ⟨x, -, h2, h3, -⟩ := h.foot_r ht y
  rw [h3]
  exact flat_left (fun y => (h.hasDeriv_r le_rfl y).differentiableAt)
    (fun x hx => (h.flat x (by rw [le_abs]; right; linarith)).1) x (by linarith)

/-- `r` is constant on the right side of the wave. -/
theorem ExpSol.right_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : L + V * t ≤ y) :
    r t y = r 0 L := by
  obtain ⟨x, h1, -, h3, -⟩ := h.foot_r ht y
  rw [h3]
  exact flat_right (fun y => (h.hasDeriv_r le_rfl y).differentiableAt)
    (fun x hx => (h.flat x (by rw [le_abs]; left; exact hx)).1) x (by linarith)

theorem ExpSol.right_s (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : L - c₀ * t ≤ y) :
    s t y = s 0 L := by
  have := h.mirror.left_r ht (y := -y) (by linarith)
  simp only [neg_neg] at this
  exact neg_injective this

theorem ExpSol.left_s (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : y ≤ -(L + V * t)) :
    s t y = s 0 (-L) := by
  have := h.mirror.right_r ht (y := -y) (by linarith)
  simp only [neg_neg] at this
  exact neg_injective this

theorem ExpSol.flat_t (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : L + V * t ≤ |y|) :
    deriv (r t) y = 0 :=
  (h.rsol (t + 1)).flat_r h.speed (fun y hy => (h.flat y hy).1) (mem_slab ht) hy

theorem ExpSol.flat_t2 (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : L + V * t < |y|) :
    deriv (deriv (r t)) y = 0 := by
  have h1 : deriv (r t) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
    exact h.flat_t ht (le_of_lt hz)
  rw [h1.deriv_eq]; simp

theorem ExpSol.law_deriv (h : ExpSol F c₀ V K₀ a b L δ r s) {c : ℝ} (hc : c ∈ Ioo a b) :
    deriv F c = 4 * K₀ * c ^ 3 ∧ deriv (deriv F) c = 12 * K₀ * c ^ 2 := by
  have h1 : ∀ x ∈ Ioo a b, deriv F x = 4 * K₀ * x ^ 3 := by
    intro x hx
    have e1 : F =ᶠ[𝓝 x] fun c => K₀ * c ^ 4 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using h.law z hz
    rw [e1.deriv_eq, (((hasDerivAt_pow 4 x).const_mul K₀)).deriv]
    push_cast; ring
  refine ⟨h1 c hc, ?_⟩
  have e2 : deriv F =ᶠ[𝓝 c] fun c => 4 * K₀ * c ^ 3 := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with z hz using h1 z hz
  rw [e2.deriv_eq, (((hasDerivAt_pow 3 c).const_mul (4 * K₀))).deriv]
  push_cast; ring

/-- The time after which the two waves are separated. -/
noncomputable def sepTime (c₀ L : ℝ) : ℝ := 2 * L / c₀ + 1

theorem ExpSol.sepTime_ge (h : ExpSol F c₀ V K₀ a b L δ r s) : 1 ≤ sepTime c₀ L := by
  have h1 := h.L_nonneg
  have h2 := h.speed.pos
  have : 0 ≤ 2 * L / c₀ := by positivity
  unfold sepTime; linarith

theorem ExpSol.sepTime_mul (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : sepTime c₀ L ≤ t) : 2 * L ≤ c₀ * t := by
  have h2 := h.speed.pos
  have h3 : c₀ * (2 * L / c₀ + 1) = 2 * L + c₀ := by field_simp
  have := mul_le_mul_of_nonneg_left ht h2.le
  unfold sepTime at this; linarith

/-- The datum of Burgers' equation at the time `sepTime`: the speed, if `s` has its value on the right side. -/
noncomputable def lateDatum (F : ℝ → ℝ) (T s₁ : ℝ) (r : ℝ → ℝ → ℝ) (y : ℝ) : ℝ := F ((r T y - s₁) / 6)

/-- After the separation `r` is constant along straight lines. -/
theorem ExpSol.late_lines (h : ExpSol F c₀ V K₀ a b L δ r s) {T t : ℝ} (hT : sepTime c₀ L ≤ T) (ht : T ≤ t) (z : ℝ) :
    r t (z + (t - T) * lateDatum F T (s 0 L) r z) = r T z := by
  have hT0 : 0 ≤ T := by linarith [h.sepTime_ge]
  have ht0 : 0 ≤ t := hT0.trans ht
  have hTL := h.sepTime_mul hT
  have hL := h.L_nonneg
  have key : ∀ z ≥ -L, r t (z + (t - T) * lateDatum F T (s 0 L) r z) = r T z := by
    intro z hz
    obtain ⟨η, h1, h2, h3, h4, -⟩ := (h.rsol (t + 1)).char_r h.speed hT0 le_rfl ht (by linarith : t < t + 1) z
    have mT : T ∈ Icc T t := ⟨le_rfl, ht⟩
    have mt : t ∈ Icc T t := ⟨ht, le_rfl⟩
    have hs : ∀ τ ∈ Icc T t, s τ (η τ) = s 0 L := by
      intro τ hτ
      have h5 := (h4 T mT τ hτ hτ.1).1
      rw [h1] at h5
      refine h.right_s (hT0.trans hτ.1) ?_
      have h6 : 0 ≤ c₀ * (τ - T) := mul_nonneg h.speed.pos.le (by linarith [hτ.1])
      have h7 : c₀ * T ≤ c₀ * τ := mul_le_mul_of_nonneg_left hτ.1 h.speed.pos.le
      linarith
    have h5 : ∀ τ ∈ Icc T t, HasDerivWithinAt (fun τ => η τ - (τ - T) * lateDatum F T (s 0 L) r z) 0 (Icc T t) τ := by
      intro τ hτ
      have h6 := h2 τ hτ
      rw [hs τ hτ, h3 τ hτ] at h6
      have h7 := (((hasDerivAt_id τ).sub_const T).mul_const (lateDatum F T (s 0 L) r z)).hasDerivWithinAt (s := Icc T t)
      refine (h6.fun_sub h7).congr_deriv ?_
      simp [lateDatum]
    have h6 := constant_of_has_deriv_right_zero (fun τ hτ => (h5 τ hτ).continuousWithinAt)
      (fun x hx => (h5 x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)) t mt
    simp only [h1, sub_self, zero_mul, sub_zero] at h6
    have h7 : z + (t - T) * lateDatum F T (s 0 L) r z = η t := by linarith
    rw [h7, h3 t mt]
  rcases le_total (-L) z with hz | hz
  · exact key z hz
  · have e1 : r T z = r 0 (-L) := h.left_r hT0 (by linarith)
    have e2 : r T (-L) = r 0 (-L) := h.left_r hT0 (by linarith)
    have e3 := key (-L) le_rfl
    have e4 : lateDatum F T (s 0 L) r z = lateDatum F T (s 0 L) r (-L) := by simp only [lateDatum, e1, e2]
    rw [e1]
    refine le_antisymm ?_ ?_
    · rw [← e2, ← e3, e4]
      exact h.monotone_r ht0 (by linarith)
    · have hx := h.monotone_r ht0 (min_le_left (z + (t - T) * lateDatum F T (s 0 L) r z) (c₀ * t - L))
      rwa [h.left_r ht0 (min_le_right _ _)] at hx

theorem ExpSol.lateDatum_props (h : ExpSol F c₀ V K₀ a b L δ r s) {T : ℝ} (hT : 0 ≤ T) :
    ContDiff ℝ (⊤ : ℕ∞) (lateDatum F T (s 0 L) r) ∧ Monotone (lateDatum F T (s 0 L) r) ∧
      ∀ y, L + V * T ≤ |y| → deriv (lateDatum F T (s 0 L) r) y = 0 := by
  have hD : ∀ y, HasDerivAt (lateDatum F T (s 0 L) r) (deriv F ((r T y - s 0 L) / 6) * (deriv (r T) y / 6)) y :=
    fun y => ((h.speed.smooth.differentiable (by simp)) _).hasDerivAt.comp y
      (((h.hasDeriv_r hT y).sub_const (s 0 L)).div_const 6)
  refine ⟨h.speed.smooth.comp (((h.smooth_slice hT).sub contDiff_const).div_const 6), ?_, fun y hy => ?_⟩
  · refine monotone_of_deriv_nonneg (fun y => (hD y).differentiableAt) fun y => ?_
    rw [(hD y).deriv, (h.law_deriv (h.range_t hT le_rfl y L)).1]
    have h1 := h.slope_nonneg hT y
    have h2 := h.a_pos.trans (h.range_t hT le_rfl y L).1
    have h3 := h.K_pos
    positivity
  · rw [(hD y).deriv, h.flat_t hT hy]; simp

theorem ExpSol.late_surj (h : ExpSol F c₀ V K₀ a b L δ r s) {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) (y : ℝ) :
    ∃ z, z + (t - T) * lateDatum F T (s 0 L) r z = y := by
  have hc : Continuous fun z => z + (t - T) * lateDatum F T (s 0 L) r z :=
    continuous_id.add (continuous_const.mul (h.lateDatum_props hT).1.continuous)
  have h0 : 0 ≤ t - T := by linarith
  refine hc.surjective ?_ ?_ y
  · refine tendsto_atTop_mono (f := fun z => z) (fun z => ?_) tendsto_id
    have := mul_nonneg h0 (h.speed.pos.le.trans (h.speed.lower ((r T z - s 0 L) / 6)))
    simp only [lateDatum]; linarith
  · have h1 : ∀ z, z + (t - T) * lateDatum F T (s 0 L) r z ≤ z + (t - T) * V := fun z => by
      have := mul_le_mul_of_nonneg_left (h.speed.upper ((r T z - s 0 L) / 6)) h0
      simp only [lateDatum]; linarith
    exact tendsto_atBot_mono h1 (tendsto_atBot_add_const_right _ _ tendsto_id)

set_option maxHeartbeats 2000000 in
/-- The bounds for the derivatives of `r`. -/
theorem ExpSol.estimates (h : ExpSol F c₀ V K₀ a b L δ r s) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (∀ t ≥ 0, ∀ y, deriv (r t) y ≤ C₀ / (1 + t)) ∧ ∀ k ≥ (2 : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (0 : ℝ),
      (∀ y, |deriv (deriv (r t)) y| + deriv (r t) y ^ 2 ≤ C * (1 + t) ^ (-(1 / 2) : ℝ)) ∧
      (∫⁻ y, ENNReal.ofReal (|deriv (deriv (r t)) y| + deriv (r t) y ^ 2)) ≤
        ENNReal.ofReal (C * (1 + t) ^ (-1 + 1 / (k : ℝ))) := by
  set T := sepTime c₀ L with hTdef
  have hT1 : 1 ≤ T := h.sepTime_ge
  have hT0 : 0 ≤ T := by linarith
  have hV0 := h.speed.V_pos
  have hL0 := h.L_nonneg
  set M : ℝ := L + V * T with hM
  have hM0 : 0 ≤ M := by positivity
  -- the early times
  obtain ⟨P, hP0, hP⟩ := (h.rsol (T + 1)).slope_bounded h.speed (L := L) (fun y hy => (h.flat y hy).1) (by linarith : T < T + 1)
  obtain ⟨P₂, hP₂⟩ := ((isCompact_Icc (a := 0) (b := T)).prod (isCompact_Icc (a := -M)
    (b := M))).exists_bound_of_continuousOn
    ((ContDiffOn.continuousOn (h.rsol (T + 1)).smooth_r.dy.dy).mono
      (prod_mono (Icc_subset_Ico_right (by linarith)) (subset_univ _)))
  have hP₂0 : 0 ≤ P₂ := (norm_nonneg _).trans (hP₂ (0, 0) ⟨⟨le_rfl, hT0⟩, ⟨by linarith, hM0⟩⟩)
  have hMt : ∀ t ≤ T, L + V * t ≤ M := fun t ht => by
    have := mul_le_mul_of_nonneg_left ht hV0.le; linarith
  have hP₂' : ∀ t ∈ Icc 0 T, ∀ y, |deriv (deriv (r t)) y| ≤ P₂ := by
    intro t ht y
    by_cases hy : y ∈ Icc (-M) M
    · exact hP₂ (t, y) ⟨ht, hy⟩
    · rw [h.flat_t2 ht.1 ((hMt t ht.2).trans_lt (by
        by_contra hcon
        exact hy (abs_le.1 (not_lt.1 hcon)))), abs_zero]
      exact hP₂0
  -- the late times
  obtain ⟨hφ, hφm, hφ0⟩ := h.lateDatum_props hT0
  obtain ⟨C, w, δ', hδ', -, -, hw, -, hw1, hw2⟩ := burgers_expanding hφ hφm hφ0
  have hwW : ∀ t ≥ T, w (t - T) = fun y => F ((r t y - s 0 L) / 6) := by
    intro t ht
    funext y
    obtain ⟨z, hz⟩ := h.late_surj hT0 ht y
    rw [← hz, hw (t - T) (by linarith) z, h.late_lines le_rfl ht z]
    rfl
  obtain ⟨A, hA0, hA⟩ := flat_bounded (h.smooth_slice le_rfl) fun y hy => (h.flat y hy).1
  have hrA : ∀ t ≥ 0, ∀ y, |r t y| ≤ A := by
    intro t ht y
    obtain ⟨x, -, -, e, -⟩ := h.foot_r ht y
    rw [e]; exact (hA x).1
  have ha := h.a_pos
  have hK := h.K_pos
  have hab : a < b := (h.range 0 0).1.trans (h.range 0 0).2
  have hb0 : 0 < b := ha.trans hab
  set m : ℝ := 4 * K₀ * a ^ 3 with hm
  have hm0 : 0 < m := by positivity
  set K₂ : ℝ := 12 * K₀ * b ^ 2 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hWy : ∀ t ≥ 0, ∀ y, HasDerivAt (fun y => F ((r t y - s 0 L) / 6))
      (deriv F ((r t y - s 0 L) / 6) * (deriv (r t) y / 6)) y := fun t ht y =>
    ((h.speed.smooth.differentiable (by simp)) _).hasDerivAt.comp y (((h.hasDeriv_r ht y).sub_const (s 0 L)).div_const 6)
  have hWyy : ∀ t ≥ 0, ∀ y, deriv (deriv (fun y => F ((r t y - s 0 L) / 6))) y =
      deriv (deriv F) ((r t y - s 0 L) / 6) * (deriv (r t) y / 6) * (deriv (r t) y / 6) +
        deriv F ((r t y - s 0 L) / 6) * (deriv (deriv (r t)) y / 6) := by
    intro t ht y
    have e1 : deriv (fun y => F ((r t y - s 0 L) / 6)) = fun y => deriv F ((r t y - s 0 L) / 6) * (deriv (r t) y / 6) :=
      funext fun y => (hWy t ht y).deriv
    rw [e1]
    have e2 := ((((contDiff_infty_iff_deriv).1 h.speed.smooth).2.differentiable (by simp))
      ((r t y - s 0 L) / 6)).hasDerivAt.comp y (((h.hasDeriv_r ht y).sub_const (s 0 L)).div_const 6)
    exact (e2.fun_mul ((h.hasDeriv_ry ht y).div_const 6)).deriv
  have hF'm : ∀ t ≥ 0, ∀ y, m ≤ deriv F ((r t y - s 0 L) / 6) := by
    intro t ht y
    have hc := h.range_t ht le_rfl y L
    rw [(h.law_deriv hc).1, hm]
    have := hc.1.le
    gcongr
  have hF''m : ∀ t ≥ 0, ∀ y, |deriv (deriv F) ((r t y - s 0 L) / 6)| ≤ K₂ := by
    intro t ht y
    have hc := h.range_t ht le_rfl y L
    have h1 := hc.2.le
    have h2 := (ha.trans hc.1).le
    rw [(h.law_deriv hc).2, abs_of_nonneg (by positivity), hK₂]
    gcongr
  have hry : ∀ t ≥ T, ∀ y, deriv (r t) y ≤ 6 / m * deriv (w (t - T)) y := by
    intro t ht y
    have ht0 := hT0.trans ht
    rw [hwW t ht, (hWy t ht0 y).deriv]
    have h1 := h.slope_nonneg ht0 y
    have h2 := hF'm t ht0 y
    calc deriv (r t) y = 6 / m * (m * (deriv (r t) y / 6)) := by field_simp
      _ ≤ _ := by gcongr
  have hC0 : 0 ≤ C 0 := by
    have := (hw1 0 le_rfl 0).1.trans (hw1 0 le_rfl 0).2
    simpa using this
  have hryy : ∀ t ≥ T, ∀ y, |deriv (deriv (r t)) y| ≤
      6 / m * (|deriv (deriv (w (t - T))) y| + K₂ * deriv (r t) y ^ 2) := by
    intro t ht y
    have ht0 := hT0.trans ht
    have h1 := hWyy t ht0 y
    rw [← hwW t ht] at h1
    have h2 := hF'm t ht0 y
    have h3 := hF''m t ht0 y
    have h4 : m * |deriv (deriv (r t)) y| ≤ 6 * (|deriv (deriv (w (t - T))) y| + K₂ * deriv (r t) y ^ 2) := by
      have h5 : deriv F ((r t y - s 0 L) / 6) * deriv (deriv (r t)) y =
          6 * (deriv (deriv (w (t - T))) y - deriv (deriv F) ((r t y - s 0 L) / 6) * (deriv (r t) y ^ 2 / 36)) := by
        rw [h1]; ring
      have h6 : |deriv F ((r t y - s 0 L) / 6) * deriv (deriv (r t)) y| =
          deriv F ((r t y - s 0 L) / 6) * |deriv (deriv (r t)) y| := by
        rw [abs_mul, abs_of_nonneg (hm0.le.trans h2)]
      calc m * |deriv (deriv (r t)) y| ≤ deriv F ((r t y - s 0 L) / 6) * |deriv (deriv (r t)) y| := by gcongr
        _ = |6 * (deriv (deriv (w (t - T))) y - deriv (deriv F) ((r t y - s 0 L) / 6) * (deriv (r t) y ^ 2 / 36))| := by
          rw [← h6, h5]
        _ ≤ 6 * (|deriv (deriv (w (t - T))) y| + |deriv (deriv F) ((r t y - s 0 L) / 6)| * (deriv (r t) y ^ 2 / 36)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          have := abs_sub (deriv (deriv (w (t - T))) y)
            (deriv (deriv F) ((r t y - s 0 L) / 6) * (deriv (r t) y ^ 2 / 36))
          rw [abs_mul (deriv (deriv F) ((r t y - s 0 L) / 6)), abs_of_nonneg (by positivity : 0 ≤ deriv (r t) y ^ 2 / 36)]
            at this
          linarith
        _ ≤ 6 * (|deriv (deriv (w (t - T))) y| + K₂ * (deriv (r t) y ^ 2)) := by
          have : deriv (r t) y ^ 2 / 36 ≤ deriv (r t) y ^ 2 := by nlinarith [sq_nonneg (deriv (r t) y)]
          gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]; linarith
  set C₀ : ℝ := (1 + T) * P + (1 + T) * (6 / m * C 0) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hsl : ∀ t ≥ 0, ∀ y, deriv (r t) y ≤ C₀ / (1 + t) := by
    intro t ht y
    have h1t : 0 < 1 + t := by linarith
    rw [le_div_iff₀ h1t]
    rcases le_total t T with htT | htT
    · have h1 := (le_abs_self _).trans (hP t ⟨ht, htT⟩ y)
      have h2 : deriv (r t) y * (1 + t) ≤ P * (1 + T) := by gcongr
      have h3 : 0 ≤ (1 + T) * (6 / m * C 0) := by positivity
      rw [hC₀]; linarith
    · have h1 := (hry t htT y).trans (mul_le_mul_of_nonneg_left (hw1 (t - T) (by linarith) y).2 (by positivity))
      have h2 : 0 < 1 + (t - T) := by linarith
      have h3 : 1 + t ≤ (1 + T) * (1 + (t - T)) := by nlinarith
      calc deriv (r t) y * (1 + t) ≤ (6 / m * (C 0 / (1 + (t - T)))) * ((1 + T) * (1 + (t - T))) := by gcongr
        _ = (1 + T) * (6 / m * C 0) := by field_simp
        _ ≤ C₀ := by rw [hC₀]; linarith [mul_nonneg (by linarith : 0 ≤ 1 + T) hP0]
  refine ⟨C₀, hC₀0, hsl, fun k hk => ?_⟩
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hk0 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hCk : 0 ≤ C k := by
    have := (abs_nonneg _).trans ((hw2 k hk 0 le_rfl).1 0)
    simpa using this
  -- the integral of the square of the slope
  have hint1 : ∀ t ≥ 0, (∫⁻ y, ENNReal.ofReal (deriv (r t) y ^ 2)) ≤ ENNReal.ofReal (C₀ / (1 + t) * (2 * A)) := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    set N := L + V * t with hN
    have hN0 : 0 ≤ N := by positivity
    have h1 : ∀ y, ENNReal.ofReal (deriv (r t) y ^ 2) ≤
        ENNReal.ofReal (C₀ / (1 + t)) * (Ioc (-N) N).indicator (fun y => ENNReal.ofReal (deriv (r t) y)) y := by
      intro y
      by_cases hy : y ∈ Ioc (-N) N
      · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hsl t ht y) (h.slope_nonneg ht y)
      · rw [h.flat_t ht (by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
          rw [le_abs]
          rcases hy with hy | hy
          · right; linarith
          · left; linarith)]
        simp
    have hcont : Continuous (deriv (r t)) := ((contDiff_infty_iff_deriv).1 (h.smooth_slice ht)).2.continuous
    have hmeas : Measurable fun y => ENNReal.ofReal (deriv (r t) y) :=
      ENNReal.continuous_ofReal.measurable.comp hcont.measurable
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul _ (hmeas.indicator measurableSet_Ioc),
      lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal ((hcont.intervalIntegrable (-N) N).1)
        (ae_of_all _ fun y => h.slope_nonneg ht y), ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h.hasDeriv_r ht y) (hcont.intervalIntegrable _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := abs_le.1 (hrA t ht N)
    have h3 := abs_le.1 (hrA t ht (-N))
    gcongr
    linarith
  set κ : ℝ := 1 + 6 / m * K₂ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨(1 + T) * ((P₂ + P ^ 2) * (2 * M + 1)) + (1 + T) * (6 / m * C k) + κ * (C₀ ^ 2 + C₀ * (2 * A)), by positivity,
    fun t ht => ?_⟩
  have h1t : 0 < 1 + t := by linarith
  set p₁ := (1 + t) ^ (-(1 / 2) : ℝ) with hp₁
  set p₂ := (1 + t) ^ (-1 + 1 / (k : ℝ)) with hp₂
  have hp₁0 : 0 ≤ p₁ := Real.rpow_nonneg h1t.le _
  have hp₂0 : 0 ≤ p₂ := Real.rpow_nonneg h1t.le _
  have hinv₁ : 1 / (1 + t) ≤ p₁ := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv₂ : 1 / (1 + t) ≤ p₂ := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hinv0 : 0 < 1 / (1 + t) := by positivity
  have hinv1 : 1 / (1 + t) ≤ 1 := by rw [div_le_one h1t]; linarith
  have t1 : 0 ≤ (1 + T) * ((P₂ + P ^ 2) * (2 * M + 1)) := by positivity
  have t2 : 0 ≤ (1 + T) * (6 / m * C k) := by positivity
  have t3 : 0 ≤ κ * (C₀ ^ 2 + C₀ * (2 * A)) := by positivity
  rcases le_total t T with htT | htT
  · have hb1 : ∀ y, |deriv (deriv (r t)) y| + deriv (r t) y ^ 2 ≤ P₂ + P ^ 2 := by
      intro y
      have h1 := hP₂' t ⟨ht, htT⟩ y
      have h2 := sq_le_sq' (abs_le.1 (hP t ⟨ht, htT⟩ y)).1 (abs_le.1 (hP t ⟨ht, htT⟩ y)).2
      linarith
    have hs1 : (1 : ℝ) ≤ (1 + T) * p₁ := by
      have := shift_rpow (e := -(1 / 2)) hT0 ht le_rfl (by linarith : 1 + t ≤ (1 + T) * (1 + 0)) (by norm_num) (by norm_num)
      rwa [add_zero, Real.one_rpow] at this
    have hs2 : (1 : ℝ) ≤ (1 + T) * p₂ := by
      have := shift_rpow (e := -1 + 1 / (k : ℝ)) hT0 ht le_rfl (by linarith : 1 + t ≤ (1 + T) * (1 + 0)) (by linarith)
        (by linarith)
      rwa [add_zero, Real.one_rpow] at this
    have hB0 : 0 ≤ P₂ + P ^ 2 := by positivity
    constructor
    · intro y
      calc _ ≤ P₂ + P ^ 2 := hb1 y
        _ ≤ (P₂ + P ^ 2) * (2 * M + 1) * ((1 + T) * p₁) := by
            have : P₂ + P ^ 2 ≤ (P₂ + P ^ 2) * (2 * M + 1) := le_mul_of_one_le_right hB0 (by linarith)
            exact this.trans (le_mul_of_one_le_right (by positivity) hs1)
        _ = (1 + T) * ((P₂ + P ^ 2) * (2 * M + 1)) * p₁ := by ring
        _ ≤ _ := by gcongr; linarith
    · refine (lintegral_le_of_support hb1 hB0 (M := M) (fun y hy => ?_) hM0).trans (ENNReal.ofReal_le_ofReal ?_)
      · have := (hMt t htT).trans_lt hy
        rw [h.flat_t2 ht this, h.flat_t ht this.le]; simp
      · calc (P₂ + P ^ 2) * (2 * M) ≤ (P₂ + P ^ 2) * (2 * M + 1) := by gcongr; linarith
          _ ≤ (P₂ + P ^ 2) * (2 * M + 1) * ((1 + T) * p₂) := le_mul_of_one_le_right (by positivity) hs2
          _ = (1 + T) * ((P₂ + P ^ 2) * (2 * M + 1)) * p₂ := by ring
          _ ≤ _ := by gcongr; linarith
  · have h3 : 1 + t ≤ (1 + T) * (1 + (t - T)) := by nlinarith
    have hs0 : 0 ≤ t - T := by linarith
    have hs1 := shift_rpow (e := -(1 / 2)) hT0 ht hs0 h3 (by norm_num) (by norm_num)
    have hs2 := shift_rpow (e := -1 + 1 / (k : ℝ)) hT0 ht hs0 h3 (by linarith) (by linarith)
    have hsum : ∀ y, |deriv (deriv (r t)) y| + deriv (r t) y ^ 2 ≤
        6 / m * |deriv (deriv (w (t - T))) y| + κ * deriv (r t) y ^ 2 := by
      intro y
      have := hryy t htT y
      rw [hκ]; linarith
    constructor
    · intro y
      have h4 := (hw2 k hk (t - T) hs0).1 y
      have h5 : deriv (r t) y ^ 2 ≤ C₀ ^ 2 * (1 / (1 + t)) := by
        have h6 := pow_le_pow_left₀ (h.slope_nonneg ht y) (hsl t ht y) 2
        calc deriv (r t) y ^ 2 ≤ (C₀ / (1 + t)) ^ 2 := h6
          _ = C₀ ^ 2 * (1 / (1 + t)) * (1 / (1 + t)) := by field_simp
          _ ≤ C₀ ^ 2 * (1 / (1 + t)) := mul_le_of_le_one_right (by positivity) hinv1
      calc _ ≤ 6 / m * |deriv (deriv (w (t - T))) y| + κ * deriv (r t) y ^ 2 := hsum y
        _ ≤ 6 / m * (C k * ((1 + T) * p₁)) + κ * (C₀ ^ 2 * p₁) := by
            have h7 : C k * (1 + (t - T)) ^ (-(1 / 2) : ℝ) ≤ C k * ((1 + T) * p₁) := by gcongr
            have h8 : C₀ ^ 2 * (1 / (1 + t)) ≤ C₀ ^ 2 * p₁ := by gcongr
            have h9 := h4.trans h7
            have h10 := h5.trans h8
            gcongr
        _ = ((1 + T) * (6 / m * C k) + κ * C₀ ^ 2) * p₁ := by ring
        _ ≤ _ := by
            have : 0 ≤ κ * (C₀ * (2 * A)) := by positivity
            refine mul_le_mul_of_nonneg_right ?_ hp₁0
            rw [mul_add κ]; linarith
    · have hmeas : Measurable fun y => ENNReal.ofReal (κ * deriv (r t) y ^ 2) := by
        have hcont : Continuous (deriv (r t)) := ((contDiff_infty_iff_deriv).1 (h.smooth_slice ht)).2.continuous
        exact ENNReal.continuous_ofReal.measurable.comp (by fun_prop : Continuous fun y => κ * deriv (r t) y ^ 2).measurable
      calc _ ≤ ∫⁻ y, (ENNReal.ofReal (6 / m * |deriv (deriv (w (t - T))) y|) + ENNReal.ofReal (κ * deriv (r t) y ^ 2)) :=
            lintegral_mono fun y => (ENNReal.ofReal_le_ofReal (hsum y)).trans ENNReal.ofReal_add_le
        _ = (∫⁻ y, ENNReal.ofReal (6 / m * |deriv (deriv (w (t - T))) y|)) + ∫⁻ y, ENNReal.ofReal (κ * deriv (r t) y ^ 2) :=
            lintegral_add_right _ hmeas
        _ ≤ ENNReal.ofReal (6 / m * (C k * ((1 + T) * p₂))) + ENNReal.ofReal (κ * (C₀ / (1 + t) * (2 * A))) := by
            refine add_le_add ?_ ?_
            · simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 6 / m)]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine mul_le_mul_right ((hw2 k hk (t - T) hs0).2.trans (ENNReal.ofReal_le_ofReal ?_)) _
              gcongr
            · simp only [ENNReal.ofReal_mul hκ0]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact mul_le_mul_right (hint1 t ht) _
        _ = ENNReal.ofReal (6 / m * (C k * ((1 + T) * p₂)) + κ * (C₀ / (1 + t) * (2 * A))) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h8 : κ * (C₀ / (1 + t) * (2 * A)) ≤ κ * (C₀ * (2 * A)) * p₂ := by
              calc κ * (C₀ / (1 + t) * (2 * A)) = κ * (C₀ * (2 * A)) * (1 / (1 + t)) := by ring
                _ ≤ _ := by gcongr
            calc _ ≤ 6 / m * (C k * ((1 + T) * p₂)) + κ * (C₀ * (2 * A)) * p₂ := by linarith
              _ = ((1 + T) * (6 / m * C k) + κ * (C₀ * (2 * A))) * p₂ := by ring
              _ ≤ _ := by
                have : 0 ≤ κ * C₀ ^ 2 := by positivity
                refine mul_le_mul_of_nonneg_right ?_ hp₂0
                rw [mul_add κ]; linarith

end

end GasFollowsEuler.XFlow
