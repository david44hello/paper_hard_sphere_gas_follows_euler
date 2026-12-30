-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxD

public import Mathlib.Analysis.Calculus.FDeriv.Partial

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Smooth functions on `(-δ, ∞) × ℝ`: potentials, inverse functions, second derivatives of composite functions
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- Smooth functions on `(-δ, ∞) × ℝ`. -/
def SmO (δ : ℝ) (f : ℝ → ℝ → ℝ) : Prop := ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioi (-δ) ×ˢ univ)

theorem isOpen_half (δ : ℝ) : IsOpen (Ioi (-δ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ

section

variable {δ : ℝ} {f : ℝ → ℝ → ℝ}

theorem SmO.at (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) (t, y) :=
  ContDiffOn.contDiffAt hf ((isOpen_half δ).mem_nhds ⟨ht, mem_univ _⟩)

theorem SmO.hasFDeriv (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, y)) (t, y) :=
  ((hf.at ht y).differentiableAt (by simp)).hasFDerivAt

theorem SmO.hasDerivAt_y' (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t, y) (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun y' : ℝ => ((t, y') : ℝ × ℝ)) y (hf.hasFDeriv ht y)
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))

theorem SmO.hasDerivAt_t' (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt (fun t' => f t' y) (fderiv ℝ (Function.uncurry f) (t, y) (1, 0)) t :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun t' : ℝ => ((t', y) : ℝ × ℝ)) t (hf.hasFDeriv ht y)
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem SmO.hasDerivAt_y (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) : HasDerivAt (f t) (deriv (f t) y) y :=
  (hf.hasDerivAt_y' ht y).differentiableAt.hasDerivAt

theorem SmO.hasDerivAt_t (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt (fun t' => f t' y) (deriv (fun t' => f t' y) t) t :=
  (hf.hasDerivAt_t' ht y).differentiableAt.hasDerivAt

theorem SmO.dy (hf : SmO δ f) : SmO δ fun t y => deriv (f t) y := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (Function.uncurry f) q (0, 1)) (Ioi (-δ) ×ˢ univ) :=
    (ContDiffOn.fderiv_of_isOpen hf (isOpen_half δ) (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun q hq => (hf.hasDerivAt_y' hq.1 q.2).deriv

theorem SmO.dt (hf : SmO δ f) : SmO δ fun t y => deriv (fun t' => f t' y) t := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (Function.uncurry f) q (1, 0)) (Ioi (-δ) ×ˢ univ) :=
    (ContDiffOn.fderiv_of_isOpen hf (isOpen_half δ) (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun q hq => (hf.hasDerivAt_t' hq.1 q.2).deriv

theorem SmO.continuous_y (hf : SmO δ f) {t : ℝ} (ht : t > -δ) : Continuous (f t) :=
  continuous_iff_continuousAt.2 fun y => (hf.hasDerivAt_y ht y).continuousAt

theorem SmO.continuousOn_t (hf : SmO δ f) (y : ℝ) : ContinuousOn (fun t => f t y) (Ioi (-δ)) := fun _ ht =>
  (hf.hasDerivAt_t ht y).continuousAt.continuousWithinAt

/-- The chain rule along a curve. -/
theorem SmO.chain (hf : SmO δ f) {t v : ℝ} (ht : t > -δ) {η : ℝ → ℝ} (hη : HasDerivAt η v t) :
    HasDerivAt (fun t' => f t' (η t')) (deriv (fun t' => f t' (η t)) t + v * deriv (f t) (η t)) t := by
  have h1 := HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun t' : ℝ => ((t', η t') : ℝ × ℝ)) t
    (hf.hasFDeriv ht (η t)) ((hasDerivAt_id t).prodMk hη)
  refine h1.congr_deriv ?_
  rw [(hf.hasDerivAt_y' ht (η t)).deriv, (hf.hasDerivAt_t' ht (η t)).deriv]
  have h5 : ((1 : ℝ), v) = (1, 0) + v • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h5, map_add, map_smul, smul_eq_mul]

theorem SmO.comp (hf : SmO δ f) {Φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ S)
    (hfS : ∀ t > -δ, ∀ y, f t y ∈ S) : SmO δ fun t y => Φ (f t y) :=
  ContDiffOn.comp (g := Φ) (f := Function.uncurry f) hΦ hf fun q hq => hfS q.1 hq.1 q.2

/-- A closed form has a potential. -/
theorem exists_potential (hδ : 0 < δ) {g : ℝ → ℝ → ℝ} (hf : SmO δ f) (hg : SmO δ g)
    (hc : ∀ t > -δ, ∀ y, deriv (fun t' => g t' y) t = deriv (f t) y) :
    ∃ X : ℝ → ℝ → ℝ, X 0 0 = 0 ∧ SmO δ X ∧ (∀ t > -δ, ∀ y, HasDerivAt (fun t' => X t' y) (f t y) t) ∧
      ∀ t > -δ, ∀ y, HasDerivAt (X t) (g t y) y := by
  have h0 : (0 : ℝ) ∈ Ioi (-δ) := neg_lt_zero.2 hδ
  let X : ℝ → ℝ → ℝ := fun t y => (∫ t' in (0 : ℝ)..t, f t' 0) + ∫ y' in (0 : ℝ)..y, g t y'
  have hXy : ∀ t > -δ, ∀ y, HasDerivAt (X t) (g t y) y := fun t ht y =>
    (((hg.continuous_y ht).integral_hasStrictDerivAt 0 y).hasDerivAt).const_add _
  have hXt : ∀ t > -δ, ∀ y, HasDerivAt (fun t' => X t' y) (f t y) t := by
    intro t ht y
    have h1 : HasDerivAt (fun t' => ∫ x in (0 : ℝ)..t', f x 0) (f t 0) t := by
      have hsub : uIcc 0 t ⊆ Ioi (-δ) := ordConnected_Ioi.uIcc_subset h0 ht
      exact intervalIntegral.integral_hasDerivAt_right (((hf.continuousOn_t 0).mono hsub).intervalIntegrable)
        ((hf.continuousOn_t 0).stronglyMeasurableAtFilter isOpen_Ioi t ht) ((hf.hasDerivAt_t ht 0).continuousAt)
    have h2 : HasDerivAt (fun t' => ∫ y' in (0 : ℝ)..y, g t' y') (∫ y' in (0 : ℝ)..y, deriv (f t) y') t := by
      obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, Metric.closedBall t ε ⊆ Ioi (-δ) :=
        Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioi.mem_nhds ht)
      obtain ⟨B, hB⟩ := ((isCompact_closedBall t ε).prod (isCompact_uIcc (a := 0) (b := y))).exists_bound_of_continuousOn
        ((ContDiffOn.continuousOn hf.dy).mono (prod_mono hεs (subset_univ _)))
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t' y' => g t' y')
        (F' := fun t' y' => deriv (f t') y') (bound := fun _ => B) (Metric.closedBall_mem_nhds t hε) ?_
        ((hg.continuous_y ht).intervalIntegrable _ _) ((hf.dy.continuous_y ht).aestronglyMeasurable) ?_
        intervalIntegrable_const ?_).2
      · filter_upwards [isOpen_Ioi.mem_nhds ht] with t' ht' using (hg.continuous_y ht').aestronglyMeasurable
      · exact ae_of_all _ fun y' hy' t' ht' => hB (t', y') ⟨ht', uIoc_subset_uIcc hy'⟩
      · refine ae_of_all _ fun y' _ t' ht' => ?_
        rw [← hc t' (hεs ht') y']; exact hg.hasDerivAt_t (hεs ht') y'
    have h3 : ∫ y' in (0 : ℝ)..y, deriv (f t) y' = f t y - f t 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y' _ => hf.hasDerivAt_y ht y')
        ((hf.dy.continuous_y ht).intervalIntegrable _ _)
    rw [h3] at h2
    exact (h1.add h2).congr_deriv (by ring)
  refine ⟨X, by simp [X], ?_, hXt, hXy⟩
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t y => ContinuousLinearMap.toSpanSingleton ℝ (f t y)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t y => ContinuousLinearMap.toSpanSingleton ℝ (g t y)
  have hF : ∀ q ∈ Ioi (-δ) ×ˢ (univ : Set ℝ), HasFDerivAt (Function.uncurry X)
      ((f₁ q.1 q.2).coprod (f₂ q.1 q.2)) q := by
    rintro ⟨t, y⟩ ⟨ht, -⟩
    have hn : ∀ᶠ v : ℝ × ℝ in 𝓝 (t, y), v.1 > -δ :=
      (continuous_fst.tendsto (t, y)).eventually (isOpen_Ioi.mem_nhds ht)
    refine (hasStrictFDerivAt_uncurry_coprod (u := (t, y)) (f := X) (f₁ := f₁) (f₂ := f₂) ?_ ?_ ?_ ?_).hasFDerivAt
    · filter_upwards [hn] with v hv using (hXt v.1 hv v.2).hasFDerivAt
    · filter_upwards [hn] with v hv using (hXy v.1 hv v.2).hasFDerivAt
    · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt).comp
        (f := Function.uncurry f) (hf.at ht y).continuousAt
    · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt).comp
        (f := Function.uncurry g) (hg.at ht y).continuousAt
  refine (contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_half δ)).2
    ⟨fun q hq => (hF q hq).differentiableAt.differentiableWithinAt, ?_⟩
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Function.uncurry f q • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Function.uncurry g q • ContinuousLinearMap.snd ℝ ℝ ℝ) (Ioi (-δ) ×ˢ univ) :=
    (ContDiffOn.smul hf contDiffOn_const).add (ContDiffOn.smul hg contDiffOn_const)
  refine h1.congr fun q hq => ?_
  rw [(hF q hq).fderiv]
  ext <;> simp [f₁, f₂, Function.uncurry]

theorem bijective_of_deriv_ge {p p' : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hp : ∀ y, HasDerivAt p (p' y) y) (h : ∀ y, m ≤ p' y) :
    StrictMono p ∧ Function.Surjective p := by
  have hmono : StrictMono p := strictMono_of_deriv_pos fun y => by rw [(hp y).deriv]; exact hm.trans_le (h y)
  have hd : ∀ y, HasDerivAt (fun y => p y - m * y) (p' y - m) y := fun y => by
    have := (hp y).fun_sub ((hasDerivAt_id' y).const_mul m)
    rwa [mul_one] at this
  have hm' : Monotone fun y => p y - m * y :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by rw [(hd y).deriv]; linarith [h y]
  refine ⟨hmono, (continuous_iff_continuousAt.2 fun y => (hp y).continuousAt).surjective ?_ ?_⟩
  · have h1 : ∀ᶠ y in atTop, p 0 + m * y ≤ p y := by
      filter_upwards [eventually_ge_atTop 0] with y hy
      have := hm' hy
      simp only at this; linarith
    exact tendsto_atTop_mono' _ h1 (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm))
  · have h1 : ∀ᶠ y in atBot, p y ≤ p 0 + m * y := by
      filter_upwards [eventually_le_atBot 0] with y hy
      have := hm' hy
      simp only at this; linarith
    exact tendsto_atBot_mono' _ h1 (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hm))

/-- The inverse functions in the second variable. -/
theorem exists_inverse {X g : ℝ → ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hX : SmO δ X)
    (hy : ∀ t > -δ, ∀ y, HasDerivAt (X t) (g t y) y) (hg : ∀ t > -δ, ∀ y, m ≤ g t y) :
    ∃ Y : ℝ → ℝ → ℝ, SmO δ Y ∧ (∀ t > -δ, ∀ x, X t (Y t x) = x) ∧ (∀ t > -δ, ∀ y, Y t (X t y) = y) ∧
      ∀ t > -δ, ∀ x, HasDerivAt (Y t) (g t (Y t x))⁻¹ x := by
  have hb := fun t (ht : t > -δ) => bijective_of_deriv_ge hm (hy t ht) (hg t ht)
  have hex : ∀ t x, ∃ y, t > -δ → X t y = x := fun t x => by
    by_cases ht : t > -δ
    · obtain ⟨y, h⟩ := (hb t ht).2 x; exact ⟨y, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Y hY using hex
  have hnear : ∀ t > -δ, ∀ᶠ t' in 𝓝 t, t' > -δ := fun t ht => isOpen_Ioi.mem_nhds ht
  have hYat : ∀ t > -δ, ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Y) (t, x) := by
    intro t ht x
    refine contDiffAt_family_inverse (by simp) (P := X) (hX.at ht _) (hy t ht (Y t x)) (hm.trans_le (hg t ht _)).ne' ?_ ?_
    · filter_upwards [hnear t ht] with t' ht' using (hb t' ht').1.injective
    · filter_upwards [hnear t ht] with t' ht' x' using hY t' x' ht'
  have hYs : SmO δ Y := fun q hq => (hYat q.1 hq.1 q.2).contDiffWithinAt
  refine ⟨Y, hYs, fun t ht x => hY t x ht, fun t ht y => (hb t ht).1.injective (hY t _ ht), fun t ht x => ?_⟩
  exact HasDerivAt.of_local_left_inverse (hYs.hasDerivAt_y ht x).continuousAt (hy t ht (Y t x))
    (hm.trans_le (hg t ht _)).ne' (Eventually.of_forall fun x' => hY t x' ht)

end

/-! ### Second derivatives -/

theorem differentiableAt_deriv_of_contDiffAt {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    DifferentiableAt ℝ (deriv g) t := by
  have h1 := ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt
    (by simp)
  exact h1

theorem deriv2_comp {g Φ : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) (hΦ : ContDiffAt ℝ 2 Φ (g t)) :
    deriv (deriv fun s => Φ (g s)) t = deriv (deriv Φ) (g t) * deriv g t ^ 2 + deriv Φ (g t) * deriv (deriv g) t := by
  have e1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g s := by
    filter_upwards [hg.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
  have e2 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Φ (g s) := by
    have : ∀ᶠ x in 𝓝 (g t), DifferentiableAt ℝ Φ x := by
      filter_upwards [hΦ.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
    exact hg.continuousAt.eventually this
  have e3 : (deriv fun s => Φ (g s)) =ᶠ[𝓝 t] fun s => deriv Φ (g s) * deriv g s := by
    filter_upwards [e1, e2] with s h1 h2
    exact (h2.hasDerivAt.comp s h1.hasDerivAt).deriv
  rw [e3.deriv_eq]
  have d1 : DifferentiableAt ℝ (deriv g) t := differentiableAt_deriv_of_contDiffAt hg
  have d2 : DifferentiableAt ℝ (deriv Φ) (g t) := differentiableAt_deriv_of_contDiffAt hΦ
  have d3 : HasDerivAt (fun s => deriv Φ (g s)) (deriv (deriv Φ) (g t) * deriv g t) t :=
    d2.hasDerivAt.comp t (e1.self_of_nhds.hasDerivAt)
  rw [(d3.fun_mul d1.hasDerivAt).deriv]
  ring

end GasFollowsEuler.XFlow
