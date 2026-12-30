-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.ExpandingMainAuxB

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import Mathlib.Analysis.Calculus.FDeriv.Partial

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# Tools for Theorem 1.3, part C

The entropy relative to the flow, if the entropy relative to the reference in the mass coordinate of the gas is bounded:
Step 2 in the proof of Theorem 1.3.
-/

namespace GasFollowsEuler

namespace XMain

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- A Lipschitz continuous function `ψ` that depends on an integral `φ` of `β`. -/
theorem ac_abs_le {φ β ψ D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {K : NNReal} (hψ : LipschitzOnWith K ψ (Icc a b))
    (hβ : IntervalIntegrable β volume a b) (hφ : ∀ t ∈ Icc a b, φ t = φ a + ∫ s in a..t, β s)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt φ (β t) t → HasDerivAt ψ (D t) t) :
    ENNReal.ofReal |ψ b - ψ a| ≤ ∫⁻ s in Icc a b, ENNReal.ofReal |D s| := by
  rw [← uIcc_of_le hab] at hψ
  have h1 := hψ.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [← h1]
  refine (ofReal_abs_integral_le _ _ _).trans ?_
  rw [min_eq_left hab, max_eq_right hab]
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  have ha : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hβ.ae_hasDerivAt_integral, ha, hb] with t ht hta htb htI
  have htO : t ∈ Ioo a b := ⟨lt_of_le_of_ne htI.1 (Ne.symm hta), lt_of_le_of_ne htI.2 htb⟩
  have h2 : HasDerivAt (fun x => φ a + ∫ s in a..x, β s) (β t) t :=
    (ht (by rwa [uIcc_of_le hab]) a left_mem_uIcc).const_add _
  have h3 : HasDerivAt φ (β t) t := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htO.1 htO.2] with x hx
    exact hφ x ⟨hx.1.le, hx.2.le⟩
  rw [(hd t htO h3).deriv]

section flow

variable {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}

/-- The displacement `𝖹(t, x) = t₀ X(t / t₀ - 1, y(t, x) / t₀) - x`. -/
noncomputable def shiftZ (X : ℝ → ℝ → ℝ) (t₀ : ℝ) (y : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := t₀ * X (t / t₀ - 1) (y t x / t₀) - x

/-- The data of Step 2: a solution on `[t₀, T]` with its mass coordinate and a bounded entropy relative to the flow in this
coordinate. -/
structure Step2 (G : Ref) (p W e t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ) : Prop where
  one_le : 1 ≤ t₀
  le : t₀ ≤ T
  sol : IsSolution 1 p t₀ (Icc t₀ T) f f₀
  norm : ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W
  coord : IsMassCoord t₀ 0 (Icc t₀ T) f y
  ent : ∀ t ∈ Icc t₀ T, relEnt (f t) (fun z => (G.state (t / t₀ - 1) (y t z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal e

theorem scaled_nonneg {t₀ t : ℝ} (h1 : 1 ≤ t₀) (ht : t₀ ≤ t) : 0 ≤ t / t₀ - 1 := by
  have : 1 ≤ t / t₀ := (one_le_div (by linarith)).2 ht
  linarith

theorem slice_good {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Phase → ℝ} (hg : Measurable g)
    (h : phaseNorm p g ≤ ENNReal.ofReal W) : ∀ᵐ x : ℝ, Integrable (fun v => g (x, v)) ∧
      Integrable (fun v : Vec3 => v 0 * g (x, v)) ∧ |dens (fun v => g (x, v))| ≤ W * velConst ∧
        |massFlux (fun v => g (x, v))| ≤ W * velConst := by
  filter_upwards [phase_slice hW h] with x hx
  exact vel_bounds hp hW (hg.comp measurable_prodMk_left) hx

/-- `|ρ/ρ̄ - 1|` and `|ū - ρ u/ρ̄|` are bounded by the weighted distance from the Maxwellian. -/
theorem flux_quot_le (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) {g : Vec3 → ℝ}
    (hg : Integrable g) (hg' : Integrable (fun v : Vec3 => v 0 * g v)) :
    ENNReal.ofReal |G.τ s y * dens g - 1| ≤
      ENNReal.ofReal B * (∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g v - (G.state s y).gas v|)) ∧
    ENNReal.ofReal |G.u s y + G.τ s y * -massFlux g| ≤
      ENNReal.ofReal B * (∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g v - (G.state s y).gas v|)) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨h1, h2⟩ := moment_diff hm hB (state_inBox hU hs y) hg hg'
  have hτ := hU.boxG s hs y
  have hτ0 : 0 < G.τ s y := hm.trans_le hτ.1
  have key : ∀ a b : ℝ, a = G.τ s y * b → ENNReal.ofReal |a| ≤ ENNReal.ofReal B * ENNReal.ofReal |b| := by
    intro a b hab
    rw [← ENNReal.ofReal_mul (by linarith), hab, abs_mul, abs_of_pos hτ0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hτ.2.1 (abs_nonneg _))
  constructor
  · refine (key _ (dens g - (G.state s y).ρ) ?_).trans (by gcongr)
    change _ = G.τ s y * (dens g - (G.τ s y)⁻¹)
    field_simp
  · rw [abs_sub_comm] at h2
    refine (key _ ((G.state s y).ρ * (G.state s y).u - massFlux g) ?_).trans (by gcongr)
    change _ = G.τ s y * ((G.τ s y)⁻¹ * G.u s y - massFlux g)
    field_simp
    ring

theorem mass_lip {p : ℝ} (hp : 6 < p) {W : ℝ} (hW : 0 ≤ W) (G : Ref) : ∃ K : NNReal,
    ∀ (e t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), Step2 G p W e t₀ T f f₀ y →
      ∀ t ∈ Icc t₀ T, ∀ t' ∈ Icc t₀ T, ∀ x x', |y t x - y t' x'| ≤ K * max |t - t'| |x - x'| := by
  obtain ⟨K, hK⟩ := massCoord_lipschitz hp W hW
  refine ⟨K, fun e t₀ T f f₀ y h t ht t' ht' x x' => ?_⟩
  have h1 := (hK t₀ T 0 f f₀ y h.le h.sol h.norm h.coord).dist_le_mul (t, x) ⟨ht, mem_univ _⟩ (t', x')
    ⟨ht', mem_univ _⟩
  simpa only [Function.uncurry, Real.dist_eq, Prod.dist_eq] using h1

/-- The displacement at two points at the same time. -/
theorem shift_space (hU : IsExpandingFlow L₀ m B C S U G X) {p W e : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (he : 0 ≤ e) :
    ∃ A ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), Step2 G p W e t₀ T f f₀ y →
      ∀ t ∈ Icc t₀ T, ∀ x x', |shiftZ X t₀ y t x - shiftZ X t₀ y t x'| ≤ A * (1 + Real.sqrt |x - x'|) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨Cy, hCy, hyoung⟩ := young_interval hm hB
  obtain ⟨K, hK⟩ := mass_lip hp hW G
  refine ⟨B * (Cy * (1 + e)), by positivity, fun t₀ T f f₀ y h t ht => ?_⟩
  have ht₀0 : 0 < t₀ := by linarith [h.one_le]
  set s := t / t₀ - 1 with hs
  have hs0 : 0 ≤ s := scaled_nonneg h.one_le ht.1
  have hfm : Measurable (f t) := h.sol.meas.comp measurable_prodMk_left
  have hgood := slice_good hp hW hfm (h.norm t ht)
  have hyc : Continuous (y t) := h.coord.cont.comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop)
    (fun x => ⟨ht, mem_univ _⟩)
  have hdm : Measurable fun x : ℝ => dens (fun v => f t (x, v)) :=
    (measurable_dens h.sol.meas).comp (measurable_prodMk_left (x := t))
  have hdi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => dens (fun v => f t (x, v))) volume a b := fun a b =>
    (intervalIntegrable_const (c := W * velConst)).mono_fun hdm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_of_ae hgood] with x hx
      have h1 := (abs_nonneg _).trans hx.2.2.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      exact hx.2.2.1)
  have key : ∀ a b : ℝ, a ≤ b → |shiftZ X t₀ y t b - shiftZ X t₀ y t a| ≤
      B * (Cy * (1 + e)) * (1 + Real.sqrt |b - a|) := by
    intro a b hab
    have hlip : LipschitzOnWith (Real.toNNReal (B * K + 1)) (shiftZ X t₀ y t) (Icc a b) := by
      refine LipschitzOnWith.of_dist_le_mul fun x _ x' _ => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
      have h1 := X_space hU hs0 (y t x / t₀) (y t x' / t₀)
      have h2 := hK e t₀ T f f₀ y h t ht t ht x x'
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h2
      have h3 : shiftZ X t₀ y t x - shiftZ X t₀ y t x' =
          t₀ * (X s (y t x / t₀) - X s (y t x' / t₀)) - (x - x') := by unfold shiftZ; ring
      rw [h3]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos ht₀0]
      have h4 : t₀ * |X s (y t x / t₀) - X s (y t x' / t₀)| ≤ B * |y t x - y t x'| := by
        rw [← sub_div, abs_div, abs_of_pos ht₀0] at h1
        calc _ ≤ t₀ * (B * (|y t x - y t x'| / t₀)) := by gcongr
          _ = _ := by field_simp
      calc _ ≤ B * (K * |x - x'|) + |x - x'| :=
            add_le_add (h4.trans (mul_le_mul_of_nonneg_left h2 (by linarith))) le_rfl
        _ = _ := by ring
    have h1 := ac_abs_le (φ := y t) (β := fun x => dens (fun v => f t (x, v))) (ψ := shiftZ X t₀ y t)
      (D := fun x => G.τ s (y t x / t₀) * dens (fun v => f t (x, v)) - 1) hab hlip (hdi a b)
      (fun x _ => by linarith [h.coord.space t ht a x]) (fun x _ hx => by
        have h2 := ((hU.space s hs0 (y t x / t₀)).1.comp x (hx.div_const t₀)).const_mul t₀
        have h3 := h2.sub (hasDerivAt_id x)
        have h4 : t₀ * (G.τ s (y t x / t₀) * (dens (fun v => f t (x, v)) / t₀)) - 1 =
            G.τ s (y t x / t₀) * dens (fun v => f t (x, v)) - 1 := by field_simp
        rw [h4] at h3
        exact h3)
    have h2 : ENNReal.ofReal |shiftZ X t₀ y t b - shiftZ X t₀ y t a| ≤
        ENNReal.ofReal (B * (Cy * (1 + e)) * (1 + Real.sqrt |b - a|)) := by
      refine h1.trans ?_
      calc _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal B *
            ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f t (x, v) - (G.state s (y t x / t₀)).gas v|) := by
            refine lintegral_mono_ae (ae_restrict_of_ae ?_)
            filter_upwards [hgood] with x hx
            exact (flux_quot_le hU hs0 _ hx.1 hx.2.1).1
        _ = ENNReal.ofReal B * ∫⁻ x in Icc a b,
            ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f t (x, v) - (G.state s (y t x / t₀)).gas v|) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal (Cy * (1 + e) * (1 + Real.sqrt (b - a))) := by
            gcongr
            exact hyoung (fun x => G.state s (y t x / t₀)) (f t) (stateMeas_ref hU hs0 t₀ hyc)
              (fun x => state_inBox hU hs0 _) hfm (h.sol.nonneg t ht) e he (h.ent t ht) a b hab
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by linarith), abs_of_nonneg (by linarith : 0 ≤ b - a)]
            congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  intro x x'
  rcases le_total x' x with hx | hx
  · exact key x' x hx
  · rw [abs_sub_comm, abs_sub_comm x x']; exact key x x' hx

/-- The derivative of the displacement in the time. -/
theorem shift_deriv (hU : IsExpandingFlow L₀ m B C S U G X) {t₀ t β : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) {φ : ℝ → ℝ}
    (hφ : HasDerivAt φ β t) : HasDerivAt (fun t => t₀ * X (t / t₀ - 1) (φ t / t₀))
      (G.u (t / t₀ - 1) (φ t / t₀) + G.τ (t / t₀ - 1) (φ t / t₀) * β) t := by
  set s := t / t₀ - 1 with hs
  have hs0 : 0 < s := by
    have : 1 < t / t₀ := (one_lt_div ht₀).2 ht
    linarith
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, φ t / t₀), 0 < q.1 :=
    (continuous_fst.tendsto (s, φ t / t₀)).eventually (lt_mem_nhds hs0)
  have h1 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (s, φ t / t₀)) (f := X)
    (f₁ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (G.u s y))
    (f₂ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (G.τ s y))
    (by
      filter_upwards [hnear] with q hq
      exact ((hU.space q.1 hq.le q.2).2.hasDerivAt (Ici_mem_nhds hq)).hasFDerivAt)
    (by
      filter_upwards [hnear] with q hq
      exact (hU.space q.1 hq.le q.2).1.hasFDerivAt)
    (by
      have h2 : ContinuousAt (Function.uncurry G.u) (s, φ t / t₀) := (hU.smooth_u s hs0.le _).continuousAt
      exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt).comp h2)
    (by
      have h2 : ContinuousAt (Function.uncurry G.τ) (s, φ t / t₀) := (hU.smooth_τ s hs0.le _).continuousAt
      exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt).comp h2)
  have h2 : HasDerivAt (fun t => t / t₀ - 1) (1 / t₀) t := ((hasDerivAt_id t).div_const t₀).sub_const 1
  have h2' : HasDerivAt (fun t => (t / t₀ - 1, φ t / t₀)) (1 / t₀, β / t₀) t := HasDerivAt.prodMk h2 (hφ.div_const t₀)
  have h3 : HasDerivAt (fun t => X (t / t₀ - 1) (φ t / t₀))
      (1 / t₀ * G.u s (φ t / t₀) + β / t₀ * G.τ s (φ t / t₀)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (t / t₀ - 1, φ t / t₀)) t h1.hasFDerivAt h2'
  have h4 := h3.const_mul t₀
  have h5 : t₀ * (1 / t₀ * G.u s (φ t / t₀) + β / t₀ * G.τ s (φ t / t₀)) =
      G.u s (φ t / t₀) + G.τ s (φ t / t₀) * β := by field_simp
  rwa [h5] at h4

/-- The bound for almost all velocities holds for almost all points at almost all times. -/
theorem ae_swap {p W t₀ T : ℝ} (hW : 0 ≤ W) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (h : ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ, ∀ᵐ t ∂volume.restrict (Icc t₀ T), ∀ᵐ v : Vec3, ang v ^ p * |f t (x, v)| ≤ W := by
  have hm : MeasurableSet {q : (ℝ × ℝ) × Vec3 | ¬ ang q.2 ^ p * |f q.1.1 (q.1.2, q.2)| ≤ W} := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
      hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
    have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => ang q.2 ^ p := by unfold ang angR; fun_prop
    exact (measurableSet_le (h2.mul (continuous_abs.measurable.comp h1)) measurable_const).compl
  have hm2 : MeasurableSet {q : ℝ × ℝ | ∀ᵐ v : Vec3, ang v ^ p * |f q.1 (q.2, v)| ≤ W} := by
    have h1 := measurable_measure_prodMk_left (ν := (volume : Measure Vec3)) hm
    exact h1 (measurableSet_singleton 0)
  refine (Measure.ae_ae_comm hm2).1 ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun t ht => phase_slice hW (h t ht)

/-- The displacement changes little in time at some point. -/
theorem shift_time (hU : IsExpandingFlow L₀ m B C S U G X) {p W e : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (he : 0 ≤ e) :
    ∃ A ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), Step2 G p W e t₀ T f f₀ y →
      ∀ t ∈ Icc t₀ T, ∃ x ∈ Icc 0 t, |shiftZ X t₀ y t x - shiftZ X t₀ y t₀ x| ≤ A * Real.sqrt t := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨Cy, hCy, hyoung⟩ := young_interval hm hB
  obtain ⟨K, hK⟩ := mass_lip hp hW G
  set A₁ := B * (Cy * (1 + e)) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  refine ⟨2 * A₁ + 1, by positivity, fun t₀ T f f₀ y h t ht => ?_⟩
  have ht₀0 : 0 < t₀ := by linarith [h.one_le]
  have ht1 : 1 ≤ t := h.one_le.trans ht.1
  -- the times are cut off, so that the functions are measurable
  set σ : ℝ → ℝ := fun r => max t₀ (min r T) with hσ
  have hσm : ∀ r, σ r ∈ Icc t₀ T := fun r => ⟨le_max_left _ _, max_le h.le (min_le_right _ _)⟩
  have hσe : ∀ r ∈ Icc t₀ T, σ r = r := fun r hr => by simp only [hσ, min_eq_left hr.2, max_eq_right hr.1]
  have hσc : Continuous σ := by simp only [hσ]; fun_prop
  have hyc : Continuous fun q : ℝ × ℝ => y (σ q.1) q.2 :=
    h.coord.cont.comp_continuous (f := fun q : ℝ × ℝ => (σ q.1, q.2)) (by fun_prop) (fun q => ⟨hσm _, mem_univ _⟩)
  have hψ : Continuous fun q : ℝ × ℝ => (σ q.1 / t₀ - 1, y (σ q.1) q.2 / t₀) :=
    Continuous.prodMk (by fun_prop) (hyc.div_const t₀)
  have hcomp : ∀ k : ℝ → ℝ → ℝ, (∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) →
      Measurable fun q : (ℝ × ℝ) × Vec3 => k (σ q.1.1 / t₀ - 1) (y (σ q.1.1) q.1.2 / t₀) := fun k hk =>
    ((continuous_iff_continuousAt.2 fun q : ℝ × ℝ =>
      ContinuousAt.comp (g := Function.uncurry k)
        (hk _ (scaled_nonneg h.one_le (hσm q.1).1) _).continuousAt hψ.continuousAt).measurable).comp measurable_fst
  have hgas : Measurable fun q : (ℝ × ℝ) × Vec3 => (G.state (σ q.1.1 / t₀ - 1) (y (σ q.1.1) q.1.2 / t₀)).gas q.2 := by
    have h1 := (hcomp G.τ hU.smooth_τ).inv
    have h2 := hcomp G.u hU.smooth_u
    have h3 := hcomp G.θ hU.smooth_θ
    have h4 : Measurable fun q : (ℝ × ℝ) × Vec3 =>
        ‖q.2 - G.u (σ q.1.1 / t₀ - 1) (y (σ q.1.1) q.1.2 / t₀) • e1‖ ^ 2 :=
      ((measurable_snd.sub (h2.smul_const e1)).norm).pow_const 2
    exact (h1.mul (((h3.const_mul _).pow_const _))).mul ((h4.neg.div (h3.const_mul _)).exp)
  set J : ℝ → ℝ → ℝ≥0∞ := fun r x => ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f r (x, v) -
    (G.state (σ r / t₀ - 1) (y (σ r) x / t₀)).gas v|) with hJ
  have hJm : Measurable (Function.uncurry J) := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
      h.sol.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
    have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => ang q.2 ^ 2 := by unfold ang angR; fun_prop
    exact (h2.mul (continuous_abs.measurable.comp (h1.sub hgas))).ennreal_ofReal.lintegral_prod_right'
  have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  -- the bound at almost all points
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal |shiftZ X t₀ y t x - shiftZ X t₀ y t₀ x| ≤
      ∫⁻ r in Icc t₀ t, ENNReal.ofReal B * J r x := by
    filter_upwards [ae_swap (t₀ := t₀) (T := t) hW h.sol.meas (fun r hr => h.norm r (hsub hr)), h.coord.time]
      with x hx hxt
    have hgood : ∀ᵐ r ∂volume.restrict (Icc t₀ t), Integrable (fun v => f r (x, v)) ∧
        Integrable (fun v : Vec3 => v 0 * f r (x, v)) ∧ |massFlux (fun v => f r (x, v))| ≤ W * velConst := by
      filter_upwards [hx] with r hr
      obtain ⟨h1, h2, -, h3⟩ := vel_bounds hp hW
        (h.sol.meas.comp (by fun_prop : Measurable fun v : Vec3 => (r, ((x, v) : Phase)))) hr
      exact ⟨h1, h2, h3⟩
    have hmm : Measurable fun r : ℝ => massFlux (fun v => f r (x, v)) :=
      (measurable_massFlux h.sol.meas).comp (measurable_prodMk_right (y := x))
    have hmi : IntervalIntegrable (fun r : ℝ => massFlux (fun v => f r (x, v))) volume t₀ t := by
      refine (intervalIntegrable_const (c := W * velConst)).mono_fun hmm.aestronglyMeasurable ?_
      rw [uIoc_of_le ht.1]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hgood] with r hr
      have h1 := (abs_nonneg _).trans hr.2.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      exact hr.2.2
    have hlip : LipschitzOnWith (Real.toNNReal (B + B * K)) (fun r => t₀ * X (r / t₀ - 1) (y r x / t₀)) (Icc t₀ t) := by
      refine LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
      have h1 := X_space hU (scaled_nonneg h.one_le hr.1) (y r x / t₀) (y r' x / t₀)
      have h2 := X_time hU (scaled_nonneg h.one_le hr.1) (scaled_nonneg h.one_le hr'.1) (y r' x / t₀)
      have h3 := hK e t₀ T f f₀ y h r (hsub hr) r' (hsub hr') x x
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h3
      have h4 : r / t₀ - 1 - (r' / t₀ - 1) = (r - r') / t₀ := by ring
      rw [← sub_div, abs_div, abs_of_pos ht₀0] at h1
      rw [h4, abs_div, abs_of_pos ht₀0] at h2
      rw [← mul_sub, abs_mul, abs_of_pos ht₀0]
      calc _ ≤ t₀ * (|X (r / t₀ - 1) (y r x / t₀) - X (r / t₀ - 1) (y r' x / t₀)| +
            |X (r / t₀ - 1) (y r' x / t₀) - X (r' / t₀ - 1) (y r' x / t₀)|) := by
            gcongr; exact abs_sub_le _ _ _
        _ ≤ t₀ * (B * (|y r x - y r' x| / t₀) + B * (|r - r'| / t₀)) := by gcongr
        _ = B * |y r x - y r' x| + B * |r - r'| := by field_simp
        _ ≤ B * (K * |r - r'|) + B * |r - r'| := by gcongr
        _ = _ := by ring
    have h1 := ac_abs_le (φ := fun r => y r x) (β := fun r => -massFlux (fun v => f r (x, v)))
      (ψ := fun r => t₀ * X (r / t₀ - 1) (y r x / t₀))
      (D := fun r => G.u (r / t₀ - 1) (y r x / t₀) + G.τ (r / t₀ - 1) (y r x / t₀) * -massFlux (fun v => f r (x, v)))
      ht.1 hlip hmi.neg
      (fun r hr => by
        have h2 := hxt r (hsub hr)
        rw [intervalIntegral.integral_neg]
        linarith)
      (fun r hr hd => shift_deriv hU ht₀0 hr.1 hd)
    have h2 : shiftZ X t₀ y t x - shiftZ X t₀ y t₀ x =
        t₀ * X (t / t₀ - 1) (y t x / t₀) - t₀ * X (t₀ / t₀ - 1) (y t₀ x / t₀) := by unfold shiftZ; ring
    rw [h2]
    refine h1.trans (lintegral_mono_ae ?_)
    filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with r hr hrI
    simp only [hJ, hσe r (hsub hrI)]
    exact (flux_quot_le hU (scaled_nonneg h.one_le hrI.1) _ hr.1 hr.2.1).2
  -- the integral over the points
  have hint : ∫⁻ x in Icc 0 t, ENNReal.ofReal |shiftZ X t₀ y t x - shiftZ X t₀ y t₀ x| ≤
      ENNReal.ofReal (A₁ * (1 + Real.sqrt t) * (t - t₀)) := by
    calc _ ≤ ∫⁻ x in Icc 0 t, ∫⁻ r in Icc t₀ t, ENNReal.ofReal B * J r x :=
          lintegral_mono_ae (ae_restrict_of_ae hpt)
      _ = ∫⁻ r in Icc t₀ t, ∫⁻ x in Icc 0 t, ENNReal.ofReal B * J r x :=
          lintegral_lintegral_swap ((hJm.comp measurable_swap).const_mul _).aemeasurable
      _ ≤ ∫⁻ _r in Icc t₀ t, ENNReal.ofReal (A₁ * (1 + Real.sqrt t)) := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hrT := hsub hr
          have hs0 := scaled_nonneg h.one_le hr.1
          have hyc' : Continuous (y r) := h.coord.cont.comp_continuous (f := fun x : ℝ => (r, x)) (by fun_prop)
            (fun x => ⟨hrT, mem_univ _⟩)
          have h1 := hyoung (fun x => G.state (r / t₀ - 1) (y r x / t₀)) (f r) (stateMeas_ref hU hs0 t₀ hyc')
            (fun x => state_inBox hU hs0 _) (h.sol.meas.comp measurable_prodMk_left) (h.sol.nonneg r hrT) e he
            (h.ent r hrT) 0 t (by linarith)
          rw [sub_zero] at h1
          simp only [hJ, hσe r hrT]
          calc _ ≤ ENNReal.ofReal B * ENNReal.ofReal (Cy * (1 + e) * (1 + Real.sqrt t)) := by gcongr
            _ = _ := by rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; rw [hA₁]; ring
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  by_contra hno
  push Not at hno
  have hq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht1
  have h1 : ENNReal.ofReal ((2 * A₁ + 1) * Real.sqrt t * t) ≤ ENNReal.ofReal (A₁ * (1 + Real.sqrt t) * (t - t₀)) := by
    refine le_trans ?_ hint
    calc _ = ∫⁻ _x in Icc 0 t, ENNReal.ofReal ((2 * A₁ + 1) * Real.sqrt t) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal (hno x hx).le
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (by linarith [ht.1]))] at h1
  have h2 : A₁ * (1 + Real.sqrt t) * (t - t₀) ≤ A₁ * (Real.sqrt t + Real.sqrt t) * t := by
    have : t - t₀ ≤ t := by linarith
    have h3 : 0 ≤ t - t₀ := by linarith [ht.1]
    gcongr
  have h3 : 0 < Real.sqrt t * t := by positivity
  nlinarith

theorem shift_bound (hU : IsExpandingFlow L₀ m B C S U G X) {p W e : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (he : 0 ≤ e) :
    ∃ A ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), Step2 G p W e t₀ T f f₀ y →
      ∀ t ∈ Icc t₀ T, ∀ x, |shiftZ X t₀ y t x| ≤ A * Real.sqrt (t + |x|) := by
  obtain ⟨A₁, hA₁, hspace⟩ := shift_space hU hp hW he
  obtain ⟨A₂, hA₂, htime⟩ := shift_time hU hp hW he
  refine ⟨4 * A₁ + A₂, by positivity, fun t₀ T f f₀ y h t ht x => ?_⟩
  have ht₀0 : 0 < t₀ := by linarith [h.one_le]
  have ht1 : 1 ≤ t := h.one_le.trans ht.1
  obtain ⟨x₁, hx₁, h1⟩ := htime t₀ T f f₀ y h t ht
  have h2 := hspace t₀ T f f₀ y h t ht x x₁
  have h3 := hspace t₀ T f f₀ y h t₀ ⟨le_rfl, h.le⟩ x₁ 0
  have h4 : shiftZ X t₀ y t₀ 0 = 0 := by
    unfold shiftZ
    rw [h.coord.base, div_self ht₀0.ne', sub_self, zero_div, hU.base]
    simp
  rw [h4, sub_zero, sub_zero, abs_of_nonneg hx₁.1] at h3
  have hx0 := abs_nonneg x
  set q := Real.sqrt (t + |x|) with hq
  have q1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith)
  have q2 : Real.sqrt |x - x₁| ≤ q := by
    refine Real.sqrt_le_sqrt ((abs_sub _ _).trans ?_)
    rw [abs_of_nonneg hx₁.1]
    linarith [hx₁.2]
  have q3 : Real.sqrt x₁ ≤ q := Real.sqrt_le_sqrt (by linarith [hx₁.2])
  have q4 : Real.sqrt t ≤ q := Real.sqrt_le_sqrt (by linarith)
  have h5 : shiftZ X t₀ y t x = (shiftZ X t₀ y t x - shiftZ X t₀ y t x₁) +
      (shiftZ X t₀ y t x₁ - shiftZ X t₀ y t₀ x₁) + shiftZ X t₀ y t₀ x₁ := by ring
  rw [h5]
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ A₁ * (q + q) + A₂ * q + A₁ * (q + q) := by
        gcongr
        · exact h2.trans (by gcongr)
        · exact h1.trans (by gcongr)
        · exact h3.trans (by gcongr)
    _ = _ := by ring

/-- **Step 2:** the entropy relative to the flow at the same point of space. -/
theorem step2_ent (hU : IsExpandingFlow L₀ m B C S U G X) {p W e : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (he : 0 ≤ e) :
    ∃ C' ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), Step2 G p W e t₀ T f f₀ y →
      ∀ t ∈ Icc t₀ T, relEnt (f t) (fun z => (U (t / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal C' := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨A, hA, hshift⟩ := shift_bound hU hp hW he
  obtain ⟨Cc, hCc, hchange⟩ := relEnt_change hm hB
  obtain ⟨K, hK, hcomp⟩ := flow_compare hU (A := B * A) (by positivity)
  refine ⟨Cc * e + Cc * K, by positivity, fun t₀ T f f₀ y h t ht => ?_⟩
  have ht₀0 : 0 < t₀ := by linarith [h.one_le]
  have hs0 := scaled_nonneg h.one_le ht.1
  have hyc : Continuous (y t) := h.coord.cont.comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop)
    (fun x => ⟨ht, mem_univ _⟩)
  have h1 := hcomp t₀ t h.one_le ht.1 (y t) (fun x => by
    have h2 := (flowMass_sub hU hs0 (X (t / t₀ - 1) (y t x / t₀)) (x / t₀)).2
    rw [flowMass_X hU hs0] at h2
    have h3 := hshift t₀ T f f₀ y h t ht x
    have h4 : y t x - t₀ * flowMass U X (t / t₀ - 1) (x / t₀) =
        t₀ * (y t x / t₀ - flowMass U X (t / t₀ - 1) (x / t₀)) := by field_simp
    have h5 : t₀ * |X (t / t₀ - 1) (y t x / t₀) - x / t₀| = |shiftZ X t₀ y t x| := by
      unfold shiftZ
      rw [← abs_of_pos ht₀0, ← abs_mul, abs_of_pos ht₀0]
      congr 1
      field_simp
    rw [h4, abs_mul, abs_of_pos ht₀0]
    calc _ ≤ t₀ * (B * |X (t / t₀ - 1) (y t x / t₀) - x / t₀|) := by gcongr
      _ = B * (t₀ * |X (t / t₀ - 1) (y t x / t₀) - x / t₀|) := by ring
      _ ≤ B * (A * Real.sqrt (t + |x|)) := by rw [h5]; gcongr
      _ = _ := by ring)
  exact hchange (fun x => G.state (t / t₀ - 1) (y t x / t₀)) (fun x => U (t / t₀ - 1) (x / t₀)) (f t)
    (stateMeas_ref hU hs0 t₀ hyc) (stateMeas_flow hU hs0 t₀) (fun x => state_inBox hU hs0 _) (fun x => hU.box _ hs0 _)
    (h.sol.meas.comp measurable_prodMk_left) (h.sol.nonneg t ht) e K he hK (h.ent t ht) h1

end flow

end XMain

end GasFollowsEuler
