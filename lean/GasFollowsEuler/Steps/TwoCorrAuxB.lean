-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoCorrAuxA

public import GasFollowsEuler.Steps.LinInverse

import Mathlib.Tactic

@[expose] public section

/-!
# Lipschitz bounds for the functions with the cut-off

The first derivatives of the two solutions `χ₁`, `χ₄` are Lipschitz continuous with a weight. So the derivatives of the functions with the
cut-off are Lipschitz continuous, with a constant that is a power of the radius.
-/

namespace GasFollowsEuler.CorrTwo

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux LinInv

open scoped ENNReal Topology

/-! ### The solutions have Lipschitz continuous derivatives -/

lemma taylor_small (H : CitedInputs) {m : ℝ} (hm : 2 < m) {Cs : ℝ} {ψ χ : Vec3 → ℝ} (hs : Src (m + 1) Cs ψ)
    (h : IsLinSolution m ψ χ) :
    ∃ C ≥ (0 : ℝ), ∀ v b : Vec3, ‖b‖ ≤ 1 / 20 → |χ (v + b) - χ v - fderiv ℝ χ v b| ≤ C * ‖b‖ ^ 2 * ang v ^ m := by
  obtain ⟨K, hK⟩ := h.bound
  obtain ⟨C₂, hC₂, h₂⟩ := second_order H hm (K := K) ⟨h.smooth.continuous.measurable, fun v => (hK v).1⟩ h.orth h.eq hs
  refine ⟨400 * C₂, by positivity, fun v b hb => ?_⟩
  have hw := wpos m v
  rcases (norm_nonneg b).eq_or_lt with h0 | h0
  · have : b = 0 := norm_eq_zero.mp h0.symm
    simp [this]
  set r := 20 * ‖b‖ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by linarith
  set e : Vec3 := r⁻¹ • b with he
  have hbe : r • e = b := by rw [he, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hen : ‖e‖ ≤ 1 / 20 := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, hr]
    refine le_of_eq ?_
    field_simp
  have hd : HasDerivAt (fun s : ℝ => χ (v + s • e)) (fderiv ℝ χ v e) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
    have h2 : HasFDerivAt χ (fderiv ℝ χ v) (v + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact (h.smooth.differentiable (by norm_num) v).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hlim : Tendsto (fun s => quo χ s v e) (𝓝[>] 0) (𝓝 (fderiv ℝ χ v e)) := by
    have h1 := hd.tendsto_slope_zero_right
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold quo
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [div_eq_inv_mul]
  have h3 : |quo χ r v e - fderiv ℝ χ v e| ≤ C₂ * r * ang v ^ m := by
    have h4 : Tendsto (fun s => |quo χ r v e - quo χ s v e|) (𝓝[>] 0) (𝓝 |quo χ r v e - fderiv ℝ χ v e|) :=
      (tendsto_const_nhds.sub hlim).abs
    have h5 : Tendsto (fun s : ℝ => C₂ * (r + s) * ang v ^ m) (𝓝[>] 0) (𝓝 (C₂ * (r + 0) * ang v ^ m)) := by
      have : Continuous fun s : ℝ => C₂ * (r + s) * ang v ^ m := by fun_prop
      exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [add_zero] at h5
    refine le_of_tendsto_of_tendsto h4 h5 ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact (h₂ e r s hen hr0 hr1 hs.1 hs.2).bd v
  have h6 : χ (v + b) - χ v - fderiv ℝ χ v b = r * (quo χ r v e - fderiv ℝ χ v e) := by
    unfold quo
    rw [mul_sub, mul_div_cancel₀ _ hr0.ne', hbe]
    congr 1
    rw [← smul_eq_mul, ← map_smul, hbe]
  rw [h6, abs_mul, abs_of_pos hr0]
  calc r * |quo χ r v e - fderiv ℝ χ v e| ≤ r * (C₂ * r * ang v ^ m) := by gcongr
    _ = _ := by rw [hr]; ring

lemma lip_of_solution (H : CitedInputs) {m : ℝ} (hm : 2 < m) {Cs : ℝ} {ψ χ : Vec3 → ℝ} (hs : Src (m + 1) Cs ψ)
    (h : IsLinSolution m ψ χ) :
    ∃ C : ℝ, ∀ v w : Vec3, ‖w - v‖ ≤ 1 → ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ C * ‖w - v‖ * ang v ^ m := by
  obtain ⟨T, hT, ht⟩ := taylor_small H hm hs h
  obtain ⟨K, hK⟩ := h.bound
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK 0).2.1) (wpos m 0)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨T * (6 + 2 ^ m) + 40 * (K * (2 ^ m + 1)), fun v w hvw => ?_⟩
  have hw := wpos m v
  have hang : ang w ^ m ≤ 2 ^ m * ang v ^ m := by
    have h1 : ang w ≤ 2 * ang v := ang_shift zero_le_one le_rfl (by
      rw [one_mul]; exact hvw.trans (one_le_ang v))
    calc ang w ^ m ≤ (2 * ang v) ^ m := Real.rpow_le_rpow (ang_pos w).le h1 (by linarith)
      _ = _ := Real.mul_rpow (by norm_num) (ang_pos v).le
  set d := ‖w - v‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  rcases hd0.eq_or_lt with h0 | h0
  · have : w = v := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [this, sub_self, norm_zero]; positivity
  rcases le_total d (1 / 40) with hs' | hs'
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    set b := w - v with hb
    set k : Vec3 := d • z with hk
    have hkn : ‖k‖ = d := by rw [hk, norm_smul, hz, mul_one, Real.norm_of_nonneg hd0]
    have e1 := ht w k (by rw [hkn]; linarith)
    have e2 := ht v (b + k) (by have := norm_add_le b k; rw [hkn] at this; linarith)
    have e3 := ht v b (by linarith)
    have e4 := ht v k (by rw [hkn]; linarith)
    have hwv : w = v + b := by rw [hb]; abel
    have hbk : ‖b + k‖ ^ 2 ≤ 4 * d ^ 2 := by
      have h1 : ‖b + k‖ ≤ 2 * d := by have := norm_add_le b k; rw [hkn] at this; linarith
      calc _ ≤ (2 * d) ^ 2 := by gcongr
        _ = _ := by ring
    have e5 : (fderiv ℝ χ w - fderiv ℝ χ v) k = -(χ (w + k) - χ w - fderiv ℝ χ w k) +
        (χ (v + (b + k)) - χ v - fderiv ℝ χ v (b + k)) - (χ (v + b) - χ v - fderiv ℝ χ v b) -
          (χ (v + k) - χ v - fderiv ℝ χ v k) + (χ (v + k) - χ v - fderiv ℝ χ v k) := by
      rw [_root_.sub_apply, map_add, ← add_assoc, ← hwv]
      ring
    have e6 : |(fderiv ℝ χ w - fderiv ℝ χ v) k| ≤ T * (6 + 2 ^ m) * d ^ 2 * ang v ^ m := by
      rw [e5, sub_add_cancel]
      refine (asub (aadd (aneg e1) e2) e3).trans ?_
      rw [hkn]
      have n1 : T * d ^ 2 * ang w ^ m ≤ T * d ^ 2 * (2 ^ m * ang v ^ m) := by gcongr
      have n2 : T * ‖b + k‖ ^ 2 * ang v ^ m ≤ T * (4 * d ^ 2) * ang v ^ m := by gcongr
      have n3 : 0 ≤ T * d ^ 2 * ang v ^ m := by positivity
      rw [← hd]
      linarith
    rw [hk, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hd0] at e6
    rw [Real.norm_eq_abs]
    have e7 : |(fderiv ℝ χ w - fderiv ℝ χ v) z| ≤ T * (6 + 2 ^ m) * d * ang v ^ m := by
      refine le_of_mul_le_mul_left (e6.trans (le_of_eq ?_)) h0
      ring
    refine e7.trans ?_
    have : 0 ≤ 40 * (K * (2 ^ m + 1)) * d * ang v ^ m := by positivity
    linarith
  · have h1 : ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ K * (2 ^ m + 1) * ang v ^ m := by
      refine (norm_sub_le _ _).trans ((add_le_add (hK w).2.1 (hK v).2.1).trans ?_)
      have := mul_le_mul_of_nonneg_left hang hK0
      linarith
    have h2 : K * (2 ^ m + 1) * ang v ^ m ≤ 40 * (K * (2 ^ m + 1)) * d * ang v ^ m := by
      have h3 : 1 ≤ 40 * d := by linarith
      calc _ = K * (2 ^ m + 1) * 1 * ang v ^ m := by ring
        _ ≤ K * (2 ^ m + 1) * (40 * d) * ang v ^ m := by gcongr
        _ = _ := by ring
    have : 0 ≤ T * (6 + 2 ^ m) * d * ang v ^ m := by positivity
    linarith

/-! ### The second derivative of the cut-off -/

lemma cutEta_contDiff₂ : ContDiff ℝ 2 cutEta := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x 1 with hx | hx
  · have : cutEta =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact cutEta_eq_one (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ 2 (fun y : ℝ => 2 - Real.sqrt y) x :=
      contDiffAt_const.sub (Real.contDiffAt_sqrt (by linarith))
    exact (Real.smoothTransition.contDiff (n := 2)).contDiffAt.comp x h1

lemma cutEta_deriv_zero' {x : ℝ} (hx : 4 ≤ x) : deriv cutEta x = 0 := by
  rcases hx.lt_or_eq with h | h
  · exact cutEta_deriv_zero (Or.inr h)
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [cutEta_eq_zero hx]; exact cutEta_nonneg y

lemma cutEta_lip : ∃ E ≥ (1 : ℝ), (∀ x, |deriv cutEta x| ≤ E) ∧ (∀ x y, |cutEta y - cutEta x| ≤ E * |y - x|) ∧
    ∀ x y, |deriv cutEta y - deriv cutEta x| ≤ E * |y - x| := by
  obtain ⟨E₁, hE₁, h₁⟩ := cutEta_deriv_bound
  have hc1 : ContDiff ℝ 1 (deriv cutEta) := ((contDiff_succ_iff_deriv (n := 1)).1 cutEta_contDiff₂).2.2
  have hc2 : Continuous (deriv (deriv cutEta)) := hc1.continuous_deriv le_rfl
  obtain ⟨E₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 4) hc2.continuousOn
  have h₂' : ∀ x, |deriv (deriv cutEta) x| ≤ max E₁ E₂ := by
    intro x
    by_cases hx : x ∈ Icc (1 : ℝ) 4
    · exact (h₂ x hx).trans (le_max_right _ _)
    · have hx' : x < 1 ∨ 4 < x := by
        by_contra h
        push Not at h
        exact hx ⟨h.1, h.2⟩
      have : deriv cutEta =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        rcases hx' with h | h
        · filter_upwards [Iio_mem_nhds h] with y hy
          exact cutEta_deriv_zero (Or.inl hy)
        · filter_upwards [Ioi_mem_nhds h] with y hy
          exact cutEta_deriv_zero (Or.inr hy)
      rw [this.deriv_eq]
      simp only [deriv_const, abs_zero]
      exact le_max_of_le_left (by linarith)
  refine ⟨max E₁ E₂, hE₁.trans (le_max_left _ _), fun x => (h₁ x).trans (le_max_left _ _), fun x y => ?_, fun x y => ?_⟩
  · exact Convex.norm_image_sub_le_of_norm_deriv_le (f := cutEta) (s := univ)
      (fun x _ => cutEta_contDiff.differentiable (by norm_num) x) (fun x _ => (h₁ x).trans (le_max_left _ _)) convex_univ
      (mem_univ x) (mem_univ y)
  · exact Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv cutEta) (s := univ)
      (fun x _ => hc1.differentiable (by norm_num) x) (fun x _ => h₂' x) convex_univ (mem_univ x) (mem_univ y)

/-! ### Functions that are bounded and Lipschitz continuous on a ball -/

/-- `|f| ≤ X` in the ball with the radius `r`, and `|f(w) - f(v)| ≤ Y |w - v|` for two points of the ball with a distance of at most one. -/
structure BL (r X Y : ℝ) (f : Vec3 → ℝ) : Prop where
  X0 : 0 ≤ X
  Y0 : 0 ≤ Y
  bd : ∀ v, ‖v‖ ≤ r → |f v| ≤ X
  lp : ∀ v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖w - v‖ ≤ 1 → |f w - f v| ≤ Y * ‖w - v‖

lemma BL.mul {r X₁ Y₁ X₂ Y₂ : ℝ} {f g : Vec3 → ℝ} (hf : BL r X₁ Y₁ f) (hg : BL r X₂ Y₂ g) :
    BL r (X₁ * X₂) (X₁ * Y₂ + Y₁ * X₂) (fun v => f v * g v) := by
  have a1 := hf.X0
  have a2 := hf.Y0
  have a3 := hg.X0
  have a4 := hg.Y0
  refine ⟨by positivity, by positivity, fun v hv => amul (hf.bd v hv) (hg.bd v hv), fun v w hv hw h => ?_⟩
  have e : f w * g w - f v * g v = f w * (g w - g v) + (f w - f v) * g v := by ring
  rw [e]
  exact (aadd (amul (hf.bd w hw) (hg.lp v w hv hw h)) (amul (hf.lp v w hv hw h) (hg.bd v hv))).trans (le_of_eq (by ring))

lemma BL.add {r X₁ Y₁ X₂ Y₂ : ℝ} {f g : Vec3 → ℝ} (hf : BL r X₁ Y₁ f) (hg : BL r X₂ Y₂ g) :
    BL r (X₁ + X₂) (Y₁ + Y₂) (fun v => f v + g v) := by
  have a1 := hf.X0
  have a2 := hf.Y0
  have a3 := hg.X0
  have a4 := hg.Y0
  refine ⟨by positivity, by positivity, fun v hv => aadd (hf.bd v hv) (hg.bd v hv), fun v w hv hw h => ?_⟩
  have e : f w + g w - (f v + g v) = (f w - f v) + (g w - g v) := by ring
  rw [e]
  exact (aadd (hf.lp v w hv hw h) (hg.lp v w hv hw h)).trans (le_of_eq (by ring))

lemma BL.mono {r X Y X' Y' : ℝ} {f : Vec3 → ℝ} (hf : BL r X Y f) (hX : X ≤ X') (hY : Y ≤ Y') : BL r X' Y' f :=
  ⟨hf.X0.trans hX, hf.Y0.trans hY, fun v hv => (hf.bd v hv).trans hX,
    fun v w hv hw h => (hf.lp v w hv hw h).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))⟩

lemma BL.comp {r X Y E Z : ℝ} {f : Vec3 → ℝ} {η : ℝ → ℝ} (hf : BL r X Y f) (hE : 0 ≤ E) (hZ : 0 ≤ Z) (h1 : ∀ x, |η x| ≤ Z)
    (h2 : ∀ x y, |η y - η x| ≤ E * |y - x|) : BL r Z (E * Y) (fun v => η (f v)) :=
  ⟨hZ, mul_nonneg hE hf.Y0, fun v _ => h1 _, fun v w hv hw h => (h2 _ _).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.lp v w hv hw h) hE)⟩

/-- A function that vanishes for large velocities is Lipschitz continuous everywhere. -/
lemma BL.all {Rc X Y : ℝ} {f : Vec3 → ℝ} (hR : 1 ≤ Rc) (hf : BL (3 * Rc) X Y f) (h0 : ∀ v, 2 * Rc ≤ ‖v‖ → f v = 0) :
    (∀ v, |f v| ≤ X) ∧ ∀ v w, ‖w - v‖ ≤ 1 → |f w - f v| ≤ Y * ‖w - v‖ := by
  constructor
  · intro v
    by_cases h : ‖v‖ ≤ 3 * Rc
    · exact hf.bd v h
    · rw [h0 v (by linarith), abs_zero]; exact hf.X0
  · intro v w h
    have h1 : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by have := norm_add_le v (w - v); rwa [add_sub_cancel] at this
    have h2 : ‖v‖ ≤ ‖w‖ + ‖w - v‖ := by have := norm_add_le w (v - w); rwa [add_sub_cancel, norm_sub_rev v w] at this
    by_cases hv : ‖v‖ ≤ 3 * Rc
    · by_cases hw : ‖w‖ ≤ 3 * Rc
      · exact hf.lp v w hv hw h
      · rw [h0 v (by linarith), h0 w (by linarith), sub_self, abs_zero]
        exact mul_nonneg hf.Y0 (norm_nonneg _)
    · rw [h0 v (by linarith), h0 w (by linarith), sub_self, abs_zero]
      exact mul_nonneg hf.Y0 (norm_nonneg _)

/-! ### The factors -/

lemma bl_sq {δ Rc : ℝ} (hδ : 0 < δ) (hR : 1 ≤ Rc) :
    BL (3 * Rc) (9 / δ ^ 2) (6 / δ ^ 2) (fun w => ‖w‖ ^ 2 / (δ * Rc) ^ 2) := by
  have hR0 : 0 < Rc := by linarith
  refine ⟨by positivity, by positivity, fun v hv => ?_, fun v w hv hw _ => ?_⟩
  · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : ‖v‖ ^ 2 ≤ (3 * Rc) ^ 2 := by gcongr
    calc ‖v‖ ^ 2 * δ ^ 2 ≤ (3 * Rc) ^ 2 * δ ^ 2 := by gcongr
      _ = _ := by ring
  · have h1 : |‖w‖ - ‖v‖| ≤ ‖w - v‖ := abs_norm_sub_norm_le w v
    have h2 : |‖w‖ + ‖v‖| ≤ 6 * Rc := by rw [abs_of_nonneg (by positivity)]; linarith
    have e : ‖w‖ ^ 2 / (δ * Rc) ^ 2 - ‖v‖ ^ 2 / (δ * Rc) ^ 2 = (‖w‖ - ‖v‖) * (‖w‖ + ‖v‖) / (δ * Rc) ^ 2 := by ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < (δ * Rc) ^ 2), div_le_iff₀ (by positivity)]
    refine (amul h1 h2).trans ?_
    have e2 : 6 / δ ^ 2 * ‖w - v‖ * (δ * Rc) ^ 2 = ‖w - v‖ * (6 * (Rc * Rc)) := by field_simp
    rw [e2]
    gcongr
    nlinarith

lemma bl_inner {δ Rc : ℝ} (hδ : 0 < δ) (hR : 1 ≤ Rc) (z : Vec3) :
    BL (3 * Rc) (6 / δ ^ 2 * ‖z‖) (6 / δ ^ 2 * ‖z‖) (fun w => 2 * inner ℝ w z / (δ * Rc) ^ 2) := by
  have hR0 : 0 < Rc := by linarith
  have hR2 : 1 ≤ Rc ^ 2 := one_le_pow₀ hR
  have e2 : ∀ x : ℝ, 6 / δ ^ 2 * x * (δ * Rc) ^ 2 = 6 * x * Rc ^ 2 := fun x => by field_simp
  refine ⟨by positivity, by positivity, fun v hv => ?_, fun v w hv hw _ => ?_⟩
  · have h1 := abs_real_inner_le_norm v z
    rw [abs_div, abs_of_pos (by positivity : 0 < (δ * Rc) ^ 2), div_le_iff₀ (by positivity), abs_mul, abs_two, e2]
    calc 2 * |inner ℝ v z| ≤ 2 * (3 * Rc * ‖z‖) := by gcongr; exact h1.trans (by gcongr)
      _ = 6 * ‖z‖ * (Rc * 1) := by ring
      _ ≤ 6 * ‖z‖ * (Rc * Rc) := by gcongr
      _ = _ := by ring
  · have h1 := abs_real_inner_le_norm (w - v) z
    have e : 2 * inner ℝ w z / (δ * Rc) ^ 2 - 2 * inner ℝ v z / (δ * Rc) ^ 2 = 2 * inner ℝ (w - v) z / (δ * Rc) ^ 2 := by
      rw [inner_sub_left]; ring
    have e3 : 6 / δ ^ 2 * ‖z‖ * ‖w - v‖ * (δ * Rc) ^ 2 = 6 * (‖w - v‖ * ‖z‖) * Rc ^ 2 := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < (δ * Rc) ^ 2), div_le_iff₀ (by positivity), abs_mul, abs_two, e3]
    have h2 : 0 ≤ ‖w - v‖ * ‖z‖ := by positivity
    calc 2 * |inner ℝ (w - v) z| ≤ 6 * (‖w - v‖ * ‖z‖) * 1 := by linarith
      _ ≤ _ := by gcongr

lemma ang_ball {Rc : ℝ} (hR : 1 ≤ Rc) {v : Vec3} (hv : ‖v‖ ≤ 3 * Rc) : ang v ^ (3 : ℝ) ≤ (4 * Rc) ^ 3 := by
  have h1 := ang_le_one_add v
  have h2 : ang v ^ (3 : ℝ) = ang v ^ 3 := by exact_mod_cast Real.rpow_natCast (ang v) 3
  have h3 := ang_pos v
  rw [h2]
  gcongr
  linarith

/-- The bounds for one of the two functions on a ball. -/
lemma bl_chi {ζ χ : Vec3 → ℝ} (h : IsLinSolution 3 ζ χ)
    (hl : ∃ C : ℝ, ∀ v w : Vec3, ‖w - v‖ ≤ 1 → ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ C * ‖w - v‖ * ang v ^ (3 : ℝ)) :
    ∃ M ≥ (1 : ℝ), ∀ Rc ≥ (1 : ℝ), BL (3 * Rc) (M * Rc ^ 3) (M * Rc ^ 3) χ ∧
      (∀ z, BL (3 * Rc) (M * Rc ^ 3 * ‖z‖) (M * Rc ^ 3 * ‖z‖) (fun w => fderiv ℝ χ w z)) ∧
      BL (3 * Rc) (M * Rc ^ 3) (4 * M * Rc ^ 4) (fun w => fderiv ℝ χ w w) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨C', hC'⟩ := hl
  have hw0 : (0 : ℝ) < ang 0 ^ (3 : ℝ) := wpos 3 0
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0).2.1) hw0
  set C₁ := max C (max C' 0) with hC₁
  have hC1 : C ≤ C₁ := le_max_left _ _
  have hC2 : C' ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁0 : 0 ≤ C₁ := hC0.trans hC1
  refine ⟨64 * C₁ + 1, by linarith, fun Rc hR => ?_⟩
  have hR0 : 0 < Rc := by linarith
  set M := 64 * C₁ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hT : ∀ v : Vec3, ‖v‖ ≤ 3 * Rc → C₁ * ang v ^ (3 : ℝ) ≤ M * Rc ^ 3 := by
    intro v hv
    calc C₁ * ang v ^ (3 : ℝ) ≤ C₁ * (4 * Rc) ^ 3 := by gcongr; exact ang_ball hR hv
      _ = 64 * C₁ * Rc ^ 3 := by ring
      _ ≤ _ := by gcongr; linarith
  have b1 : ∀ v : Vec3, ‖v‖ ≤ 3 * Rc → |χ v| ≤ M * Rc ^ 3 := fun v hv =>
    ((hC v).1.trans (mul_le_mul_of_nonneg_right hC1 (wpos 3 v).le)).trans (hT v hv)
  have b2 : ∀ v : Vec3, ‖v‖ ≤ 3 * Rc → ‖fderiv ℝ χ v‖ ≤ M * Rc ^ 3 := fun v hv =>
    ((hC v).2.1.trans (mul_le_mul_of_nonneg_right hC1 (wpos 3 v).le)).trans (hT v hv)
  have b3 : ∀ v : Vec3, ‖v‖ ≤ 3 * Rc → |fderiv ℝ χ v v| ≤ M * Rc ^ 3 := fun v hv =>
    ((hC v).2.2.trans (mul_le_mul_of_nonneg_right hC1 (wpos 3 v).le)).trans (hT v hv)
  have b4 : ∀ v w : Vec3, ‖v‖ ≤ 3 * Rc → ‖w - v‖ ≤ 1 → ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ M * Rc ^ 3 * ‖w - v‖ := by
    intro v w hv hvw
    have h1 := wpos 3 v
    calc _ ≤ C' * ‖w - v‖ * ang v ^ (3 : ℝ) := hC' v w hvw
      _ ≤ C₁ * ‖w - v‖ * ang v ^ (3 : ℝ) := by gcongr
      _ = C₁ * ang v ^ (3 : ℝ) * ‖w - v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hT v hv) (norm_nonneg _)
  refine ⟨⟨by positivity, by positivity, b1, fun v w hv hw _ => ?_⟩, fun z => ⟨by positivity, by positivity, fun v hv => ?_,
    fun v w hv _ hvw => ?_⟩, ⟨by positivity, by positivity, b3, fun v w hv hw hvw => ?_⟩⟩
  · have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := χ) (s := Metric.closedBall (0 : Vec3) (3 * Rc))
      (fun x _ => h.smooth.differentiable (by norm_num) x) (fun x hx => b2 x (by simpa using hx)) (convex_closedBall _ _)
      (show v ∈ _ by simpa using hv) (show w ∈ _ by simpa using hw)
    simpa only [Real.norm_eq_abs] using this
  · rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ χ v).le_opNorm z).trans (by gcongr; exact b2 v hv)
  · have h1 := (fderiv ℝ χ w - fderiv ℝ χ v).le_opNorm z
    rw [_root_.sub_apply, Real.norm_eq_abs] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (b4 v w hv hvw) (norm_nonneg z)).trans (le_of_eq (by ring)))
  · have e : fderiv ℝ χ w w - fderiv ℝ χ v v = (fderiv ℝ χ w - fderiv ℝ χ v) w + fderiv ℝ χ v (w - v) := by
      rw [_root_.sub_apply, _root_.map_sub]; ring
    have h1 := (fderiv ℝ χ w - fderiv ℝ χ v).le_opNorm w
    have h2 := (fderiv ℝ χ v).le_opNorm (w - v)
    rw [Real.norm_eq_abs] at h1 h2
    rw [e]
    refine (aadd h1 h2).trans ?_
    calc _ ≤ M * Rc ^ 3 * ‖w - v‖ * (3 * Rc) + M * Rc ^ 3 * ‖w - v‖ := by
          gcongr
          · exact b4 v w hv hvw
          · exact b2 v hv
      _ = 3 * (M * Rc ^ 4 * ‖w - v‖) + M * Rc ^ 3 * ‖w - v‖ * 1 := by ring
      _ ≤ 3 * (M * Rc ^ 4 * ‖w - v‖) + M * Rc ^ 3 * ‖w - v‖ * Rc := by gcongr
      _ = _ := by ring

/-! ### The functions with the cut-off -/

/-- The derivatives of the functions with the cut-off: bounds, Lipschitz bounds, and where they vanish. -/
lemma cut_lip {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ζ χ : Vec3 → ℝ} (h : IsLinSolution 3 ζ χ)
    (hl : ∃ C : ℝ, ∀ v w : Vec3, ‖w - v‖ ≤ 1 → ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ C * ‖w - v‖ * ang v ^ (3 : ℝ)) :
    ∃ D ≥ (1 : ℝ), ∀ Rc ≥ (1 : ℝ),
      ((∀ v, |cutAt (δ * Rc) χ v| ≤ D * Rc ^ 3) ∧
        ∀ v w, ‖w - v‖ ≤ 1 → |cutAt (δ * Rc) χ w - cutAt (δ * Rc) χ v| ≤ D * Rc ^ 3 * ‖w - v‖) ∧
      (∀ z, (∀ v, |cutDir (δ * Rc) χ v z| ≤ D * Rc ^ 3 * ‖z‖) ∧
        ∀ v w, ‖w - v‖ ≤ 1 → |cutDir (δ * Rc) χ w z - cutDir (δ * Rc) χ v z| ≤ D * Rc ^ 3 * ‖z‖ * ‖w - v‖) ∧
      ((∀ v, |cutDir (δ * Rc) χ v v| ≤ D * Rc ^ 3) ∧
        ∀ v w, ‖w - v‖ ≤ 1 → |cutDir (δ * Rc) χ w w - cutDir (δ * Rc) χ v v| ≤ D * Rc ^ 4 * ‖w - v‖) := by
  obtain ⟨M, hM, hchi⟩ := bl_chi h hl
  obtain ⟨E, hE, e1, e2, e3⟩ := cutEta_lip
  have hE0 : 0 ≤ E := by linarith
  have hM0 : 0 ≤ M := by linarith
  set s := 6 / δ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  set D := (E * s * M + (E * s + E * s * s) * M + M + E * s * M) + (E * (3 * s) * M + (E * (2 * s) + E * s * (3 * s)) * M + 4 * M) + 1 with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ (E * s * M + (E * s + E * s * s) * M + M + E * s * M) + (E * (3 * s) * M + (E * (2 * s) + E * s * (3 * s)) * M + 4 * M) := by
      positivity
    linarith
  have p1 : 0 ≤ E * s * M := by positivity
  have p2 : 0 ≤ E * s * s * M := by positivity
  refine ⟨D, hD1, fun Rc hR => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hchi Rc hR
  have hR0 : 0 < Rc := by linarith
  have hρ : 0 < δ * Rc := by positivity
  have hR34 : Rc ^ 3 ≤ Rc ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have hR3 : 0 < Rc ^ 3 := by positivity
  have hR4 : 0 < Rc ^ 4 := by positivity
  have hq := bl_sq hδ hR
  rw [← hs] at hq
  have g1 : BL (3 * Rc) 1 (E * s) (fun w => cutEta (‖w‖ ^ 2 / (δ * Rc) ^ 2)) :=
    hq.comp hE0 zero_le_one (fun x => by rw [abs_of_nonneg (cutEta_nonneg x)]; exact cutEta_le_one x) e2
  have g2 : BL (3 * Rc) E (E * s) (fun w => deriv cutEta (‖w‖ ^ 2 / (δ * Rc) ^ 2)) := hq.comp hE0 hE0 e1 e3
  have hbig : ∀ v : Vec3, 2 * Rc ≤ ‖v‖ → 4 ≤ ‖v‖ ^ 2 / (δ * Rc) ^ 2 := by
    intro v hv
    rw [le_div_iff₀ (by positivity)]
    have h1 : δ * Rc ≤ Rc := mul_le_of_le_one_left hR0.le hδ1
    have h2 : (2 * Rc) ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
    calc 4 * (δ * Rc) ^ 2 ≤ 4 * Rc ^ 2 := by gcongr
      _ = (2 * Rc) ^ 2 := by ring
      _ ≤ _ := h2
  have z1 : ∀ v z : Vec3, 2 * Rc ≤ ‖v‖ → cutDir (δ * Rc) χ v z = 0 := by
    intro v z hv
    unfold cutDir
    rw [cutEta_deriv_zero' (hbig v hv), cutEta_eq_zero (hbig v hv)]; ring
  refine ⟨?_, fun z => ?_, ?_⟩
  · have b := (g1.mul c1).mono (X' := D * Rc ^ 3) (Y' := D * Rc ^ 3) ?_ ?_
    · have b' := b.all hR fun v hv => by rw [cutEta_eq_zero (hbig v hv), zero_mul]
      simpa only [← cutAt_eq hρ] using b'
    · calc 1 * (M * Rc ^ 3) = M * Rc ^ 3 := one_mul _
        _ ≤ _ := by gcongr; rw [hD]; nlinarith
    · calc 1 * (M * Rc ^ 3) + E * s * (M * Rc ^ 3) = (M + E * s * M) * Rc ^ 3 := by ring
        _ ≤ _ := by gcongr; rw [hD]; nlinarith
  · have b := (((g2.mul (bl_inner hδ hR z)).mul c1).add (g1.mul (c2 z))).mono (X' := D * Rc ^ 3 * ‖z‖) (Y' := D * Rc ^ 3 * ‖z‖) ?_ ?_
    · exact b.all hR fun v hv => z1 v z hv
    · rw [← hs]
      calc _ = (E * s * M + M) * Rc ^ 3 * ‖z‖ := by ring
        _ ≤ _ := by gcongr; rw [hD]; nlinarith
    · rw [← hs]
      calc _ = (E * s * M + (E * s + E * s * s) * M + M + E * s * M) * Rc ^ 3 * ‖z‖ := by ring
        _ ≤ _ := by gcongr; rw [hD]; nlinarith
  · have hq2 : BL (3 * Rc) (3 * s) (2 * s) (fun w : Vec3 => 2 * inner ℝ w w / (δ * Rc) ^ 2) := by
      have h1 : BL (3 * Rc) 2 0 (fun _ : Vec3 => (2 : ℝ)) := ⟨by norm_num, le_rfl, fun _ _ => by simp, fun _ _ _ _ _ => by simp⟩
      have h2 := h1.mul hq
      have h3 : (fun w : Vec3 => 2 * inner ℝ w w / (δ * Rc) ^ 2) = fun w => 2 * (‖w‖ ^ 2 / (δ * Rc) ^ 2) := by
        funext w; rw [real_inner_self_eq_norm_sq]; ring
      rw [h3]
      exact h2.mono (le_of_eq (by rw [hs]; ring)) (le_of_eq (by ring))
    have b := (((g2.mul hq2).mul c1).add (g1.mul c3)).mono (X' := D * Rc ^ 3) (Y' := D * Rc ^ 4) ?_ ?_
    · exact b.all hR fun v hv => z1 v v hv
    · calc _ = (E * (3 * s) * M + M) * Rc ^ 3 := by ring
        _ ≤ _ := by gcongr; rw [hD]; nlinarith
    · calc _ = (E * (3 * s) * M + (E * (2 * s) + E * s * (3 * s)) * M + E * s * M) * Rc ^ 3 + 4 * M * Rc ^ 4 := by ring
        _ ≤ (E * (3 * s) * M + (E * (2 * s) + E * s * (3 * s)) * M + E * s * M) * Rc ^ 4 + 4 * M * Rc ^ 4 := by gcongr
        _ = (E * (3 * s) * M + (E * (2 * s) + E * s * (3 * s)) * M + E * s * M + 4 * M) * Rc ^ 4 := by ring
        _ ≤ _ := by gcongr; rw [hD]; nlinarith

/-! ### The difference in a collision -/

/-- The difference in a collision is of second order for a function with a Lipschitz continuous derivative. -/
lemma collDiff_second {X : Vec3 → ℝ} (hX : ContDiff ℝ 1 X) {S Y : ℝ} (hY : 0 ≤ Y) (hS : ∀ v, |X v| ≤ S)
    (hl : ∀ v w, ‖w - v‖ ≤ 1 → ‖fderiv ℝ X w - fderiv ℝ X v‖ ≤ Y * ‖w - v‖) (v w : Vec3) (σ : Sphere2) :
    |collDiff X v w σ.1| ≤ (4 * S + Y) * min 1 (‖v - w‖ ^ 2) := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  rcases le_total ‖v - w‖ 1 with hd | hd
  · set m : Vec3 := (1 / 2 : ℝ) • (v + w) with hm
    set r := ‖v - w‖ / 2 with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by linarith
    have ht : ∀ k : Vec3, ‖k‖ ≤ r → |X (m + k) - X m - fderiv ℝ X m k| ≤ Y * r * r := by
      intro k hk
      have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := X) (f' := fderiv ℝ X) (φ := fderiv ℝ X m)
        (s := Metric.closedBall m r) (C := Y * r)
        (fun x _ => (hX.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)
        (fun x hx => by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          exact (hl m x (hx.trans hr1)).trans (by gcongr)) (convex_closedBall _ _)
        (Metric.mem_closedBall_self hr0) (show m + k ∈ _ by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hk)
      rw [add_sub_cancel_left, Real.norm_eq_abs] at h1
      exact h1.trans (by gcongr)
    have hσ : ‖(r • σ.1 : Vec3)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr0, show ‖σ.1‖ = 1 by simpa using σ.2, mul_one]
    set k : Vec3 := (1 / 2 : ℝ) • (v - w) with hk
    have hkn : ‖k‖ ≤ r := by rw [hk, norm_smul, hr]; norm_num; linarith
    have q1 : vPost v w σ.1 = m + r • σ.1 := rfl
    have q2 : wPost v w σ.1 = m + -(r • σ.1) := by unfold wPost; rw [← sub_eq_add_neg]
    have q3 : v = m + k := by rw [hm, hk]; module
    have q4 : w = m + -k := by rw [hm, hk]; module
    have t1 := ht (r • σ.1) hσ
    have t2 := ht (-(r • σ.1)) (by rw [norm_neg]; exact hσ)
    have t3 := ht k hkn
    have t4 := ht (-k) (by rw [norm_neg]; exact hkn)
    have e : collDiff X v w σ.1 = (X (m + r • σ.1) - X m - fderiv ℝ X m (r • σ.1)) +
        (X (m + -(r • σ.1)) - X m - fderiv ℝ X m (-(r • σ.1))) - (X (m + k) - X m - fderiv ℝ X m k) -
          (X (m + -k) - X m - fderiv ℝ X m (-k)) := by
      unfold collDiff
      rw [q1, q2, ← q3, ← q4, map_neg, map_neg]
      ring
    rw [e]
    refine (asub (asub (aadd t1 t2) t3) t4).trans ?_
    have hmin : min 1 (‖v - w‖ ^ 2) = ‖v - w‖ ^ 2 := min_eq_right (pow_le_one₀ (norm_nonneg _) hd)
    rw [hmin]
    have h5 : Y * r * r + Y * r * r + Y * r * r + Y * r * r = Y * ‖v - w‖ ^ 2 := by rw [hr]; ring
    rw [h5]
    gcongr
    linarith
  · have hmin : min 1 (‖v - w‖ ^ 2) = 1 := min_eq_left (one_le_pow₀ hd)
    rw [hmin, mul_one]
    refine (collDiff_bound (hS _) (hS _) (hS _) (hS _)).trans ?_
    linarith

end GasFollowsEuler.CorrTwo
