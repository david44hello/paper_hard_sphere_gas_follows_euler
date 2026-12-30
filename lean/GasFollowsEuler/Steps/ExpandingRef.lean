-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.ExpandingFlow

public import GasFollowsEuler.Steps.ExpandingRefAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open XFlow XRef

/-- The function `d` that bounds the second derivatives of the flow. -/
private noncomputable def flowD (G : Ref) (s y : ℝ) : ℝ :=
  G.a s y ^ 2 + Ref.second G.τ s y + Ref.second G.u s y + Ref.second G.θ s y

private theorem second_nonneg (k : ℝ → ℝ → ℝ) (t y : ℝ) : 0 ≤ Ref.second k t y := by unfold Ref.second; positivity

private theorem flowD_nonneg (G : Ref) (s y : ℝ) : 0 ≤ flowD G s y := by
  have h1 := second_nonneg G.τ s y
  have h2 := second_nonneg G.u s y
  have h3 := second_nonneg G.θ s y
  unfold flowD; positivity

/-- The rescaled flow, extended to early times. -/
private noncomputable def extRef (G : Ref) (h : ℝ → ℝ) (t₀ : ℝ) : Ref :=
  ⟨fun t y => G.τ (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀), fun t y => G.u (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀),
    fun t y => G.θ (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀)⟩

private theorem ext_near {k : ℝ → ℝ → ℝ} {h : ℝ → ℝ} (hc : Continuous h) (hpos : ∀ y, 0 < h y) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) (y : ℝ) :
    Function.uncurry (fun t y => k (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀)) =ᶠ[𝓝 (t, y)]
      Function.uncurry fun t y => k (t / t₀ - 1) (y / t₀) := by
  have hs : 0 ≤ t / t₀ - 1 := by rw [sub_nonneg, le_div_iff₀ ht₀]; linarith
  have hopen : IsOpen {q : ℝ × ℝ | -(h (q.2 / t₀)) < q.1 / t₀ - 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have hmem : ((t, y) : ℝ × ℝ) ∈ {q : ℝ × ℝ | -(h (q.2 / t₀)) < q.1 / t₀ - 1} := by
    have := hpos (y / t₀)
    simp only [mem_setOf_eq]; linarith
  filter_upwards [hopen.mem_nhds hmem] with q hq
  simp only [Function.uncurry]
  rw [max_eq_left (le_of_lt hq)]

/-- All derivatives that occur, for the times `t ≥ t₀`. -/
private theorem ext_derivs (G : Ref) {h : ℝ → ℝ} (hc : Continuous h) (hpos : ∀ y, 0 < h y) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) (y : ℝ) : let R := extRef G h t₀; let s := t / t₀ - 1; let z := y / t₀
    R.τ t y = G.τ s z ∧ R.u t y = G.u s z ∧ R.θ t y = G.θ s z ∧ R.a t y = G.a s z / t₀ ∧ deriv (R.τ t) y = deriv (G.τ s) z / t₀ ∧
      R.b t y = G.b s z / t₀ ∧ deriv (fun t' => R.τ t' y) t = deriv (fun t' => G.τ t' z) s / t₀ ∧
      deriv (fun t' => R.θ t' y) t = deriv (fun t' => G.θ t' z) s / t₀ ∧ R.pres t y = G.pres s z ∧ R.r₀ t y = G.r₀ s z / t₀ ∧
      Ref.second R.τ t y = Ref.second G.τ s z / t₀ ^ 2 ∧ Ref.second R.u t y = Ref.second G.u s z / t₀ ^ 2 ∧
      Ref.second R.θ t y = Ref.second G.θ s z / t₀ ^ 2 := by
  intro R s z
  have hs : 0 ≤ s := by simp only [s]; rw [sub_nonneg, le_div_iff₀ ht₀]; linarith
  have hslice : ∀ k : ℝ → ℝ → ℝ, (fun y => k (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀)) = fun y => k s (y / t₀) := by
    intro k; funext y'
    rw [max_eq_left (by linarith [hpos (y' / t₀)])]
  have htime : ∀ k : ℝ → ℝ → ℝ, deriv (fun t' => k (max (t' / t₀ - 1) (-(h (y / t₀)))) (y / t₀)) t =
      deriv (fun t' => k t' z) s / t₀ := by
    intro k
    have h1 : Tendsto (fun t' : ℝ => ((t', y) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, y)) :=
      (by fun_prop : Continuous fun t' : ℝ => ((t', y) : ℝ × ℝ)).tendsto t
    have h2 : (fun t' => k (max (t' / t₀ - 1) (-(h (y / t₀)))) (y / t₀)) =ᶠ[𝓝 t] fun t' => k (t' / t₀ - 1) (y / t₀) :=
      h1.eventually (ext_near (k := k) hc hpos ht₀ ht y)
    rw [h2.deriv_eq]
    exact deriv_scale_time (fun t' => k t' z) t
  have hsp : ∀ k : ℝ → ℝ → ℝ, deriv (fun y => k (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀)) y = deriv (k s) z / t₀ := by
    intro k; rw [hslice k]; exact deriv_scale_space (k s) y
  have hsec : ∀ k : ℝ → ℝ → ℝ, Ref.second (fun t y => k (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀)) t y =
      Ref.second k s z / t₀ ^ 2 := by
    intro k
    rw [second_congr (ext_near (k := k) hc hpos ht₀ ht y)]
    exact second_scale k t y
  have hp : R.pres t = fun y => G.pres s (y / t₀) := by
    funext y'
    have e1 := congrFun (hslice G.τ) y'
    have e2 := congrFun (hslice G.θ) y'
    simp only [Ref.pres, R, extRef]
    rw [e1, e2]
  refine ⟨congrFun (hslice G.τ) y, congrFun (hslice G.u) y, congrFun (hslice G.θ) y, hsp G.u, hsp G.τ, hsp G.θ, htime G.τ,
    htime G.θ, congrFun hp y, ?_, hsec G.τ, hsec G.u, hsec G.θ⟩
  have h1 : deriv (fun t' => R.u t' y) t = deriv (fun t' => G.u t' z) s / t₀ := htime G.u
  have h2 : deriv (R.pres t) y = deriv (G.pres s) z / t₀ := by rw [hp]; exact deriv_scale_space (G.pres s) y
  rw [Ref.r₀, h1, h2, Ref.r₀]; ring

/-- The function that bounds the second derivatives in the new units. -/
private noncomputable def refR (G : Ref) (t₀ : ℝ) : ℝ → ℝ → ℝ := fun t y =>
  open scoped Classical in
  ({q : ℝ × ℝ | t₀ ≤ q.1}).piecewise (fun q => flowD G (q.1 / t₀ - 1) (q.2 / t₀) / t₀ ^ 2) (fun _ => 0) (t, y)

private theorem refR_eq (G : Ref) {t₀ t : ℝ} (ht : t₀ ≤ t) (y : ℝ) :
    refR G t₀ t y = flowD G (t / t₀ - 1) (y / t₀) / t₀ ^ 2 := by
  unfold refR
  exact piecewise_eq_of_mem _ _ _ (show ((t, y) : ℝ × ℝ) ∈ {q : ℝ × ℝ | t₀ ≤ q.1} from ht)

private theorem refR_measurable {G : Ref} (h1 : ∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.τ) (s, y))
    (h2 : ∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.u) (s, y))
    (h3 : ∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.θ) (s, y)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Measurable (Function.uncurry (refR G t₀)) := by
  classical
  have hcl : MeasurableSet {q : ℝ × ℝ | t₀ ≤ q.1} := (isClosed_le continuous_const continuous_fst).measurableSet
  have hcont : ContinuousOn (fun q : ℝ × ℝ => flowD G (q.1 / t₀ - 1) (q.2 / t₀) / t₀ ^ 2) {q : ℝ × ℝ | t₀ ≤ q.1} := by
    rintro ⟨t, y⟩ ht
    have hs : 0 ≤ t / t₀ - 1 := by rw [sub_nonneg, le_div_iff₀ ht₀, one_mul]; exact ht
    have hD : ContinuousAt (fun q : ℝ × ℝ => flowD G q.1 q.2) (t / t₀ - 1, y / t₀) :=
      ((((continuousAt_dy (h2 _ hs (y / t₀))).pow 2).add (continuousAt_second (h1 _ hs (y / t₀)))).add
        (continuousAt_second (h2 _ hs (y / t₀)))).add (continuousAt_second (h3 _ hs (y / t₀)))
    have hm : ContinuousAt (fun q : ℝ × ℝ => ((q.1 / t₀ - 1, q.2 / t₀) : ℝ × ℝ)) (t, y) := by fun_prop
    exact ((ContinuousAt.comp (g := fun q : ℝ × ℝ => flowD G q.1 q.2)
      (f := fun q : ℝ × ℝ => ((q.1 / t₀ - 1, q.2 / t₀) : ℝ × ℝ)) (x := (t, y)) hD hm).div_const (t₀ ^ 2)).continuousWithinAt
  have h4 := hcont.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hcl
  convert h4 using 1
  funext q
  simp only [Function.uncurry, refR]

set_option maxHeartbeats 2000000 in
/-- The first step in the proof of Theorem 1.3: up to the time `t₀ + t₀²` an expanding flow, in its mass coordinate and in the
units of the mean free path, is a reference with constants that do not depend on `t₀`. -/
theorem expanding_reference {L₀ m B l₀ : ℝ} {C : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X) (hl₀ : 1 < l₀) :
    ∃ c : RefConst, c.Good ∧ c.l₀ ≤ l₀ ∧ ∀ t₀ ≥ (1 : ℝ), ∃ r : ℝ → ℝ → ℝ,
      let F : Ref := ⟨fun t y => G.τ (t / t₀ - 1) (y / t₀), fun t y => G.u (t / t₀ - 1) (y / t₀),
        fun t y => G.θ (t / t₀ - 1) (y / t₀)⟩
      ∃ F' : Ref, (∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y, F'.state t y = F.state t y) ∧
        IsRef c t₀ (t₀ + t₀ ^ 2) F' F'.a r := by
  -- the constants
  have hl₀0 : 0 < l₀ := by linarith
  have hgap : 0 < 1 - 1 / l₀ := by
    have : 1 / l₀ < 1 := by rw [div_lt_one hl₀0]; exact hl₀
    linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (4 / (1 - 1 / l₀)))
  have hk2r : (2 : ℝ) ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 ≤ k := by exact_mod_cast hk2r
  have hk0 : (0 : ℝ) < k := by linarith
  have hkl : 1 / (k : ℝ) ≤ (1 - 1 / l₀) / 4 := by
    have h1 := (le_max_right _ _).trans hk
    rw [div_le_iff₀ hgap] at h1
    rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith
  have hC0 : 0 ≤ C 0 := by
    have := (hU.slope 0 le_rfl 0).1.trans (hU.slope 0 le_rfl 0).2.1
    simpa using this
  set D : ℝ := |C k| + 1 with hD
  have hD0 : 0 < D := by positivity
  have hCD : C k ≤ D := (le_abs_self _).trans (by rw [hD]; linarith)
  have hsup : ∀ s ≥ 0, ∀ y, flowD G s y ≤ D * (1 + s) ^ (-(1 / 2) : ℝ) := by
    intro s hs y
    refine ((hU.second k hk2 s hs).1 y).trans ?_
    have : 0 ≤ (1 + s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    gcongr
  have hint : ∀ s ≥ 0, (∫⁻ y, ENNReal.ofReal (flowD G s y)) ≤ ENNReal.ofReal (D * (1 + s) ^ (-1 + 1 / (k : ℝ))) := by
    intro s hs
    refine ((hU.second k hk2 s hs).2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (1 + s) ^ (-1 + 1 / (k : ℝ)) := Real.rpow_nonneg (by linarith) _
    gcongr
  set Cc : ℝ := 1 + C 0 + 4 * D with hCc
  have hCc1 : 1 ≤ Cc := by rw [hCc]; linarith
  let c : RefConst := ⟨min m 1, B, Cc, min (1 / 2) ((1 - 1 / l₀) / 4), l₀,
    fun l => |2 * C 0 * C 0 ^ l| + |2 * D / (1 - expW k l)|⟩
  refine ⟨c, ⟨lt_min hU.m_pos one_pos, min_le_right _ _, hU.one_le_B, hCc1, lt_min (by norm_num) (by linarith), hl₀,
    fun l => by positivity⟩, le_rfl, fun t₀ ht₀ => ⟨refR G t₀, ?_⟩⟩
  have h0 : 0 < t₀ := by linarith
  -- the extension to early times
  set O : Set (ℝ × ℝ) := {q | ContDiffAt ℝ 2 (Function.uncurry G.τ) q ∧ ContDiffAt ℝ 2 (Function.uncurry G.u) q ∧
    ContDiffAt ℝ 2 (Function.uncurry G.θ) q} with hO
  have hOo : IsOpen O := by
    rw [isOpen_iff_eventually]
    rintro q ⟨h1, h2, h3⟩
    filter_upwards [h1.eventually (by simp), h2.eventually (by simp), h3.eventually (by simp)] with p p1 p2 p3
    exact ⟨p1, p2, p3⟩
  obtain ⟨h, hc, hpos, hmem⟩ := exists_margin hOo fun s hs y => ⟨hU.smooth_τ s hs y, hU.smooth_u s hs y, hU.smooth_θ s hs y⟩
  intro F
  refine ⟨extRef G h t₀, fun t ht y => ?_, ?_⟩
  · obtain ⟨e1, e2, e3, -⟩ := ext_derivs G hc hpos h0 ht.1 y
    simp only [Ref.state, F]
    rw [e1, e2, e3]
  have hsge : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), 0 ≤ t / t₀ - 1 := fun t ht => by
    rw [sub_nonneg, le_div_iff₀ h0]; linarith [ht.1]
  have hs1 : ∀ t : ℝ, 1 + (t / t₀ - 1) = t / t₀ := fun t => by ring
  have hq1 : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), 1 ≤ t / t₀ := fun t ht => by linarith [hsge t ht]
  have hsmooth : ∀ {k : ℝ → ℝ → ℝ}, (∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) → ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y,
      ContDiffAt ℝ 2 (Function.uncurry fun t y => k (max (t / t₀ - 1) (-(h (y / t₀)))) (y / t₀)) (t, y) := by
    intro k hk t ht y
    refine ContDiffAt.congr_of_eventuallyEq ?_ (ext_near (k := k) hc hpos h0 ht.1 y)
    exact ContDiffAt.comp (g := Function.uncurry k) (f := fun q : ℝ × ℝ => ((q.1 / t₀ - 1, q.2 / t₀) : ℝ × ℝ)) (t, y)
      (hk _ (hsge t ht) _) (by fun_prop)
  have hr : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y, refR G t₀ t y = flowD G (t / t₀ - 1) (y / t₀) / t₀ ^ 2 := fun t ht y =>
    refR_eq G ht.1 y
  have ht2 : 1 ≤ t₀ ^ 2 := one_le_pow₀ ht₀
  have hrsup : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y, refR G t₀ t y ≤ D * (t / t₀) ^ (-(1 / 2) : ℝ) / t₀ ^ 2 := by
    intro t ht y
    rw [hr t ht y]
    have := hsup _ (hsge t ht) (y / t₀)
    rw [hs1] at this
    gcongr
  have hamount : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y, 0 ≤ (extRef G h t₀).a t y ∧ (extRef G h t₀).a t y ≤ C 0 / t ∧
      (C 0 * t < |y| → (extRef G h t₀).a t y = 0) := by
    intro t ht y
    have htp : 0 < t := h0.trans_le ht.1
    obtain ⟨-, -, -, e4, -⟩ := ext_derivs G hc hpos h0 ht.1 y
    obtain ⟨s1, s2, -, s4⟩ := hU.slope _ (hsge t ht) (y / t₀)
    rw [e4]
    rw [hs1] at s2 s4
    refine ⟨div_nonneg s1 h0.le, ?_, fun hy => ?_⟩
    · calc _ ≤ C 0 / (t / t₀) / t₀ := by gcongr
        _ = _ := by field_simp
    · rw [s4 (by rw [abs_div, abs_of_pos h0, ← mul_div_assoc]; gcongr), zero_div]
  exact
    { smooth_τ := hsmooth hU.smooth_τ
      smooth_u := hsmooth hU.smooth_u
      smooth_θ := hsmooth hU.smooth_θ
      box_τ := fun t ht y => by
        obtain ⟨e1, -⟩ := ext_derivs G hc hpos h0 ht.1 y
        rw [e1]
        have := hU.boxG _ (hsge t ht) (y / t₀)
        exact ⟨(min_le_left _ _).trans this.1, this.2.1⟩
      box_u := fun t ht y => by
        obtain ⟨-, e2, -⟩ := ext_derivs G hc hpos h0 ht.1 y
        rw [e2]
        exact (hU.boxG _ (hsge t ht) (y / t₀)).2.2.1
      box_θ := fun t ht y => by
        obtain ⟨-, -, e3, -⟩ := ext_derivs G hc hpos h0 ht.1 y
        rw [e3]
        have := hU.boxG _ (hsge t ht) (y / t₀)
        exact ⟨(min_le_left _ _).trans this.2.2.2.1, this.2.2.2.2⟩
      mass := fun t ht y => by
        obtain ⟨-, -, -, e4, -, -, e7, -⟩ := ext_derivs G hc hpos h0 ht.1 y
        rw [e4, e7, hU.mass _ (hsge t ht)]
      energy := fun t ht y => by
        obtain ⟨-, -, -, e4, -, -, -, e8, e9, -⟩ := ext_derivs G hc hpos h0 ht.1 y
        rw [e4, e8, e9, hU.energy _ (hsge t ht)]; ring
      A_meas := by
        have hcont : Continuous (Function.uncurry (extRef G h t₀).u) := by
          have h1 : ContinuousOn (Function.uncurry G.u) O := fun q hq => hq.2.1.continuousAt.continuousWithinAt
          have h2 : Continuous fun q : ℝ × ℝ => ((max (q.1 / t₀ - 1) (-(h (q.2 / t₀))), q.2 / t₀) : ℝ × ℝ) := by fun_prop
          exact h1.comp_continuous h2 fun q => hmem _ _ (le_max_right _ _)
        exact measurable_deriv_with_param hcont
      A_nonneg := fun t ht y => (hamount t ht y).1
      slopes := fun t ht y => by
        obtain ⟨-, -, -, e4, e5, e6, -⟩ := ext_derivs G hc hpos h0 ht.1 y
        obtain ⟨s1, -, s3, -⟩ := hU.slope _ (hsge t ht) (y / t₀)
        rw [e4, e5, e6, abs_div, abs_div, abs_div, abs_of_pos h0, abs_of_nonneg s1, ← add_div, ← add_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ h0.le
        have : 0 ≤ 4 * D * G.a (t / t₀ - 1) (y / t₀) := by positivity
        change _ ≤ Cc * _
        rw [hCc]; linarith
      A_le := fun t ht y => by
        have htp : 0 < t := h0.trans_le ht.1
        refine (hamount t ht y).2.1.trans (div_le_div_of_nonneg_right ?_ htp.le)
        change _ ≤ Cc
        rw [hCc]; linarith
      A_int := fun t ht l hl => by
        have htp : 0 < t := h0.trans_le ht.1
        have hl0 : 0 < l := by linarith
        refine (lintegral_le_of_support (f := fun y => (extRef G h t₀).a t y ^ l) (B := (C 0 / t) ^ l) (M := C 0 * t)
          (fun y => Real.rpow_le_rpow (hamount t ht y).1 (hamount t ht y).2.1 hl0.le) (by positivity)
          (fun y hy => by simp only [(hamount t ht y).2.2 hy]; exact Real.zero_rpow hl0.ne') (by positivity)).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (C 0 / t) ^ l * (2 * (C 0 * t)) = 2 * C 0 * C 0 ^ l * t ^ (1 - l) := by
          rw [Real.div_rpow hC0 htp.le, Real.rpow_sub htp, Real.rpow_one]; ring
        rw [e]
        have : 0 ≤ t ^ (1 - l) := by positivity
        refine mul_le_mul_of_nonneg_right ?_ this
        exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
      r_meas := refR_measurable hU.smooth_τ hU.smooth_u hU.smooth_θ h0
      r_lower := fun t ht y => by
        obtain ⟨-, -, -, e4, -, -, -, -, -, e10, e11, e12, e13⟩ := ext_derivs G hc hpos h0 ht.1 y
        rw [hr t ht y, e4, e10, e11, e12, e13, hU.momentum _ (hsge t ht), flowD]
        refine le_of_eq ?_
        rw [zero_div, abs_zero]; ring
      r₀_le := fun t ht y => by
        obtain ⟨-, -, -, -, -, -, -, -, -, e10, -⟩ := ext_derivs G hc hpos h0 ht.1 y
        rw [e10, hU.momentum _ (hsge t ht), zero_div, abs_zero]
        exact mul_nonneg (by linarith : 0 ≤ Cc) (hamount t ht y).1
      r_le := fun t ht y => by
        have h1 : (t / t₀) ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hq1 t ht) (by norm_num)
        refine (hrsup t ht y).trans ?_
        change _ ≤ Cc
        calc D * (t / t₀) ^ (-(1 / 2) : ℝ) / t₀ ^ 2 ≤ D * 1 / 1 := by gcongr
          _ ≤ _ := by rw [hCc]; linarith
      r_int₁ := fun t ht => by
        have h1 : (t / t₀) ^ (-1 + 1 / (k : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hq1 t ht) (by
          have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; linarith
          linarith)
        have h2 := hint _ (hsge t ht)
        rw [hs1] at h2
        calc (∫⁻ y, ENNReal.ofReal (refR G t₀ t y)) = ∫⁻ y, ENNReal.ofReal (1 / t₀ ^ 2) *
              ENNReal.ofReal (flowD G (t / t₀ - 1) (y / t₀)) := by
              refine lintegral_congr fun y => ?_
              rw [hr t ht y, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ = ENNReal.ofReal (1 / t₀ ^ 2) * (ENNReal.ofReal t₀ * ∫⁻ y, ENNReal.ofReal (flowD G (t / t₀ - 1) y)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_scale h0 (fun y => ENNReal.ofReal (flowD G (t / t₀ - 1) y))]
          _ ≤ ENNReal.ofReal (1 / t₀ ^ 2) * (ENNReal.ofReal t₀ * ENNReal.ofReal (D * (t / t₀) ^ (-1 + 1 / (k : ℝ)))) := by gcongr
          _ = ENNReal.ofReal (1 / t₀ ^ 2 * (t₀ * (D * (t / t₀) ^ (-1 + 1 / (k : ℝ))))) := by
              rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal Cc := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h3 : 1 / t₀ ^ 2 * (t₀ * (D * (t / t₀) ^ (-1 + 1 / (k : ℝ)))) = D * (t / t₀) ^ (-1 + 1 / (k : ℝ)) / t₀ := by
                field_simp
              rw [h3]
              calc _ ≤ D * 1 / 1 := by gcongr
                _ ≤ _ := by rw [hCc]; linarith
      r_sup := by
        refine ⟨fun t => D * (t / t₀) ^ (-(1 / 2) : ℝ) / t₀ ^ 2, by fun_prop, hrsup, ?_⟩
        have h1 := time_integral_le (w := 1 / 2) ht₀ (by norm_num) (by norm_num)
        calc _ = ∫⁻ t in Icc t₀ (t₀ + t₀ ^ 2), ENNReal.ofReal (D / t₀ ^ 2) * ENNReal.ofReal ((t / t₀) ^ (-(1 / 2) : ℝ)) := by
              refine lintegral_congr fun t => ?_
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ = ENNReal.ofReal (D / t₀ ^ 2) * ∫⁻ t in Icc t₀ (t₀ + t₀ ^ 2), ENNReal.ofReal ((t / t₀) ^ (-(1 / 2) : ℝ)) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (D / t₀ ^ 2) * ENNReal.ofReal (2 / (1 - 1 / 2) * t₀ ^ (2 - 1 / 2 : ℝ)) := by gcongr
          _ = ENNReal.ofReal (4 * D * t₀ ^ (-(1 / 2) : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h2 : t₀ ^ (2 - 1 / 2 : ℝ) = t₀ ^ 2 * t₀ ^ (-(1 / 2) : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add h0]; norm_num
              rw [h2]; field_simp; norm_num
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h3 : t₀ ^ (-(1 / 2) : ℝ) ≤ t₀ ^ (-(min (1 / 2) ((1 - 1 / l₀) / 4))) :=
                Real.rpow_le_rpow_of_exponent_le ht₀ (neg_le_neg (min_le_left _ _))
              have h4 : 4 * D ≤ Cc := by rw [hCc]; linarith
              exact mul_le_mul h4 h3 (by positivity) (by linarith)
      r_int := fun l hl => by
        have hl1 : 1 < l := hl₀.trans_le hl
        obtain ⟨-, w1⟩ := expW_props hk2 hl1
        have hw1 : 0 < 1 - expW k l := by linarith
        refine (time_norm_le hk2 ht₀ hD0 hl₀ hl hkl fun t ht => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
        · have h1 := lintegral_rpow_le (d := flowD G (t / t₀ - 1)) (k := k) ht₀ (hq1 t ht) hD0 hl1 (flowD_nonneg G _)
            (fun y => by have := hsup _ (hsge t ht) y; rwa [hs1] at this)
            (by have := hint _ (hsge t ht); rwa [hs1] at this)
          refine le_trans (le_of_eq ?_) h1
          congr 1
          exact lintegral_congr fun y => by rw [hr t ht y]
        · have h3 : t₀ ^ (-((1 - 1 / l₀) / 4)) ≤ t₀ ^ (-(min (1 / 2) ((1 - 1 / l₀) / 4))) :=
            Real.rpow_le_rpow_of_exponent_le ht₀ (neg_le_neg (min_le_right _ _))
          have h4 : 2 * D / (1 - expW k l) ≤ |2 * C 0 * C 0 ^ l| + |2 * D / (1 - expW k l)| :=
            (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
          exact mul_le_mul h4 h3 (by positivity) (by positivity) }

end GasFollowsEuler
