-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlow

public import GasFollowsEuler.Steps.TwoRef

import all GasFollowsEuler.Steps.ExpandingFlow

import Mathlib.Tactic

@[expose] public section

/-!
# The two families of waves in an expanding flow

The slope `∂_y r` of one family of waves is, at every time, transported along straight lines from a smooth function `g ≥ 0` with bounded
second derivatives: before the separation of the two waves the time of the transport is zero, and after it each wave is a simple wave.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open XFlow

/-- The flow of `expanding_flow_exists` together with the functions `r` and `s` from which it is built. -/
theorem expanding_flow_rs {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (m B : ℝ) (C : ℕ → ℝ) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ), IsExpandingFlow L₀ m B C S U G X ∧
      ∃ (F : ℝ → ℝ) (c₀ V K₀ a b L δ : ℝ) (r s : ℝ → ℝ → ℝ), ExpSol F c₀ V K₀ a b L δ r s ∧ G = expRef K₀ r s := by
  obtain ⟨F, c₀, V, K₀, a, b, L, δ, r, s, X₀, h, e, hX00, hXsurj, hXD, hst⟩ := exists_expSol hS
  obtain ⟨X, Y, hX⟩ := h.exists_X
  have hconn := rarefactionConnected_of_datum hS
  have hK := h.K_pos
  have ha := h.a_pos
  have hb := h.b_pos
  have hab : a ≤ b := ((h.range 0 0).1.trans (h.range 0 0).2).le
  have hV := h.speed.V_pos.le
  have hL := h.L_nonneg
  -- the box
  obtain ⟨N, hN0, hN⟩ := h.rs_bounded
  obtain ⟨m, M, hm, hM, hbox⟩ := stC_box hK ha hN0 hab
  have huN : ∀ t ≥ 0, ∀ t' ≥ 0, ∀ y y', |(r t y + s t' y') / 2| ≤ N := by
    intro t ht t' ht' y y'
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (r t y) (s t' y'), (hN t ht y).1, (hN t' ht' y').2]
  have hG : ∀ t ≥ 0, ∀ y, ((expRef K₀ r s).state t y).InBox m M ∧ m ≤ (expRef K₀ r s).τ t y ∧ (expRef K₀ r s).τ t y ≤ M := by
    intro t ht y
    have := hbox _ (Ioo_subset_Icc_self (h.range_t ht ht y y)) _ (huN t ht t ht y y)
    rw [expRef_state]
    exact this
  have hboxA : (S (-L₀)).InBox m M := by
    rw [← h.state_left e le_rfl (y := -(L + V * 0)) le_rfl]; exact (hG 0 le_rfl _).1
  have hboxB : (S L₀).InBox m M := by
    rw [← h.state_right e le_rfl (y := L + V * 0) le_rfl]; exact (hG 0 le_rfl _).1
  have hboxM : (midState (S (-L₀)) (S L₀)).InBox m M := by
    rw [midState, e.isentropic_eq, e.midSound_eq]
    refine (hbox _ (Ioo_subset_Icc_self (h.range (-L) L)) _ ?_).1
    have h1 := huN 0 le_rfl 0 le_rfl (-L) L
    have h2 : (S (-L₀)).u + 3 * ((S (-L₀)).sound - (r 0 (-L) - s 0 L) / 6) = (r 0 (-L) + s 0 L) / 2 := by
      have := e.rA; linarith
    rwa [h2]
  -- the time zero
  have hX0 : ∀ y, X 0 y = X₀ 0 y := by
    intro y
    have h1 : ∀ y, HasDerivAt (fun y => X 0 y - X₀ 0 y) 0 y := fun y =>
      ((hX.Xy 0 (h.neg_lt le_rfl) y).fun_sub (hXD y)).congr_deriv (by ring)
    have h2 := is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) y 0
    simp only [hX.base, hX00, sub_zero] at h2
    linarith
  have hinit : flowU K₀ r s Y 0 = S := by
    funext x
    have h1 := hX.XY 0 (h.neg_lt le_rfl) x
    rw [hX0] at h1
    change (expRef K₀ r s).state 0 (Y 0 x) = S x
    rw [hst, h1]
  -- the bounds
  obtain ⟨C₁, hC₁0, hC₁, hC₁k⟩ := h.estimates
  obtain ⟨C₂, hC₂0, hC₂, hC₂k⟩ := h.mirror.estimates
  have hs1 : ∀ t, ∀ y, deriv (fun y => -s t (-y)) y = deriv (s t) (-y) := fun t y => deriv_neg_reflect (s t) y
  have hs2 : ∀ t, ∀ y, deriv (deriv fun y => -s t (-y)) y = -deriv (deriv (s t)) (-y) := by
    intro t y
    rw [show (deriv fun y => -s t (-y)) = fun y => deriv (s t) (-y) from funext (hs1 t), deriv_comp_neg]
  obtain ⟨B₀, hB₀0, hB₀⟩ := h.second_le
  obtain ⟨C₃, hC₃0, hC₃⟩ := hX.late h e hm hM hconn hboxA hboxB hboxM fun t ht y => (hG t ht y).1
  choose! D₁ hD₁0 hD₁ using hC₁k
  choose! D₂ hD₂0 hD₂ using hC₂k
  set P : ℝ := K₀ * (3 * b ^ 2) / (K₀ * a ^ 3) ^ 2 + 6 / 5 * b with hP
  have hP0 : 0 ≤ P := by positivity
  set C₀ : ℝ := C₁ + C₂ + C₃ + P + L + V with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨m, M, fun k => if k < 2 then C₀ else B₀ * (D₁ k + D₂ k), flowU K₀ r s Y, expRef K₀ r s, X, ?_,
    F, c₀, V, K₀, a, b, L, δ, r, s, h, rfl⟩
  have hra : ∀ t ≥ 0, ∀ y, (expRef K₀ r s).a t y = (deriv (r t) y + deriv (s t) y) / 2 := fun t ht y =>
    (h.derivs (h.neg_lt ht) y).1.deriv
  refine
    { init := hinit
      flow := fun T hT => hX.isSmoothFlow h e hT
      m_pos := hm
      one_le_B := hM
      box := fun t ht x => (hG t ht _).1
      boxG := fun t ht y => ?_
      smooth_τ := fun t ht y => (h.smooth_τ.at (h.neg_lt ht) y).of_le two_le_infty
      smooth_u := fun t ht y => (h.smooth_u.at (h.neg_lt ht) y).of_le two_le_infty
      smooth_θ := fun t ht y => (h.smooth_θ.at (h.neg_lt ht) y).of_le two_le_infty
      base := hX.base
      space := fun t ht y => ⟨hX.Xy t (h.neg_lt ht) y, (hX.Xt t (h.neg_lt ht) y).hasDerivWithinAt⟩
      state := fun t ht y => ?_
      mass := fun t ht y => ?_
      energy := fun t ht y => ?_
      momentum := fun t ht y => ?_
      slope := fun t ht y => ?_
      second := fun k hk t ht => ?_
      conn := hconn
      boxM := hboxM
      late := fun t ht x => ?_ }
  · obtain ⟨⟨-, -, h3, h4, h5⟩, h1, h2⟩ := hG t ht y
    exact ⟨h1, h2, h3, h4, h5⟩
  · change _ = (expRef K₀ r s).state t (Y t (X t y))
    rw [hX.YX t (h.neg_lt ht)]
  · rw [hra t ht y]; exact (h.derivs (h.neg_lt ht) y).2.2.2.1.deriv
  · rw [hra t ht y]; exact (h.derivs (h.neg_lt ht) y).2.2.2.2.1.deriv
  · obtain ⟨-, -, -, -, -, h6, h7⟩ := h.derivs (h.neg_lt ht) y
    rw [Ref.r₀, h6.deriv, h7.deriv]; ring
  · have h1t : 0 < 1 + t := by linarith
    have p1 := h.slope_nonneg ht y
    have p2 := h.slope_nonneg_s ht y
    have p3 := hC₁ t ht y
    have p4 := hC₂ t ht (-y)
    rw [hs1, neg_neg] at p4
    obtain ⟨-, d2, d3, -, -, -, -⟩ := h.derivs (h.neg_lt ht) y
    have hc := h.range_t ht ht y y
    simp only [Nat.zero_lt_two, if_true]
    rw [hra t ht y, d2.deriv, Ref.b, d3.deriv]
    set c := (r t y - s t y) / 6 with hcdef
    have hc0 : 0 < c := ha.trans hc.1
    set α := deriv (r t) y
    set β := deriv (s t) y
    have hcy : |(α - β) / 6| ≤ (α + β) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hαβ : 0 ≤ (α + β) / 2 := by positivity
    refine ⟨hαβ, ?_, ?_, fun hy => ?_⟩
    · rw [le_div_iff₀ h1t] at p3 p4 ⊢
      have : 0 ≤ C₃ + P + L + V := by positivity
      rw [hC₀]; nlinarith
    · have q1 : |-(K₀ * (3 * c ^ 2 * ((α - β) / 6))) / (K₀ * c ^ 3) ^ 2| ≤
          K₀ * (3 * b ^ 2) / (K₀ * a ^ 3) ^ 2 * ((α + β) / 2) := by
        have e1 : -(K₀ * (3 * c ^ 2 * ((α - β) / 6))) / (K₀ * c ^ 3) ^ 2 =
            -(K₀ * (3 * c ^ 2) / (K₀ * c ^ 3) ^ 2 * ((α - β) / 6)) := by ring
        rw [e1, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
        have := hc.1.le
        have := hc.2.le
        gcongr
      have q2 : |3 / 5 * (2 * c * ((α - β) / 6))| ≤ 6 / 5 * b * ((α + β) / 2) := by
        have e1 : 3 / 5 * (2 * c * ((α - β) / 6)) = 6 / 5 * c * ((α - β) / 6) := by ring
        rw [e1, abs_mul, abs_of_nonneg (by positivity)]
        have := hc.2.le
        gcongr
      calc _ ≤ P * ((α + β) / 2) := by rw [hP, add_mul]; exact add_le_add q1 q2
        _ ≤ C₀ * ((α + β) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hαβ
          have : 0 ≤ C₁ + C₂ + C₃ + L + V := by positivity
          rw [hC₀]; linarith
    · have hy' : L + V * t ≤ |y| := by
        refine le_trans ?_ hy
        have : 0 ≤ (C₁ + C₂ + C₃ + P) * (1 + t) := by positivity
        rw [hC₀]; nlinarith [mul_nonneg hL ht]
      have z1 := h.flat_t ht hy'
      have z2 := h.mirror.flat_t ht (y := -y) (by rwa [abs_neg])
      rw [hs1, neg_neg] at z2
      change (deriv (r t) y + deriv (s t) y) / 2 = 0
      rw [z1, z2]; ring
  · have h1t : 0 < 1 + t := by linarith
    have hk' : ¬ k < 2 := not_lt.2 hk
    simp only [hk', if_false]
    obtain ⟨g1, g2⟩ := hD₁ k hk t ht
    obtain ⟨g3, g4⟩ := hD₂ k hk t ht
    have g3' : ∀ y, |deriv (deriv (s t)) y| + deriv (s t) y ^ 2 ≤ D₂ k * (1 + t) ^ (-(1 / 2) : ℝ) := by
      intro y
      have := g3 (-y)
      rwa [hs1, hs2, neg_neg, abs_neg] at this
    have g4' : (∫⁻ y, ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2)) ≤
        ENNReal.ofReal (D₂ k * (1 + t) ^ (-1 + 1 / (k : ℝ))) := by
      rw [← lintegral_neg_eq_self]
      refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) g4
      rw [hs1, hs2, abs_neg]
    constructor
    · intro y
      refine (hB₀ t ht y).trans ?_
      calc _ ≤ B₀ * (D₁ k * (1 + t) ^ (-(1 / 2) : ℝ) + D₂ k * (1 + t) ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (g1 y) (g3' y)) hB₀0
        _ = _ := by ring
    · have hp : 0 ≤ (1 + t) ^ (-1 + 1 / (k : ℝ)) := Real.rpow_nonneg h1t.le _
      have hmeas : Measurable fun y => ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2) := by
        have hs : SmO δ s := h.sol.smooth_s
        have c1 := hs.dy.continuous_y (h.neg_lt ht)
        have c2 := hs.dy.dy.continuous_y (h.neg_lt ht)
        exact ENNReal.continuous_ofReal.measurable.comp (c2.abs.add (c1.pow 2)).measurable
      calc _ ≤ ∫⁻ y, ENNReal.ofReal B₀ * (ENNReal.ofReal (|deriv (deriv (r t)) y| + deriv (r t) y ^ 2) +
              ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2)) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB₀0]
            exact ENNReal.ofReal_le_ofReal (hB₀ t ht y)
        _ = ENNReal.ofReal B₀ * ((∫⁻ y, ENNReal.ofReal (|deriv (deriv (r t)) y| + deriv (r t) y ^ 2)) +
              ∫⁻ y, ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hmeas]
        _ ≤ ENNReal.ofReal B₀ * (ENNReal.ofReal (D₁ k * (1 + t) ^ (-1 + 1 / (k : ℝ))) +
              ENNReal.ofReal (D₂ k * (1 + t) ^ (-1 + 1 / (k : ℝ)))) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_add (mul_nonneg (hD₁0 k hk) hp) (mul_nonneg (hD₂0 k hk) hp), ← ENNReal.ofReal_mul hB₀0]
            congr 1; ring
  · have ht0 : 0 < t := by linarith
    simp only [Nat.zero_lt_two, if_true]
    obtain ⟨g1, g2⟩ := hC₃ t ht x
    have hle : C₃ ≤ C₀ := by
      have : 0 ≤ C₁ + C₂ + P + L + V := by positivity
      rw [hC₀]; linarith
    exact ⟨g1.trans (div_le_div_of_nonneg_right hle ht0.le), fun hx =>
      g2 ((mul_le_mul_of_nonneg_right hle ht0.le).trans hx)⟩

/-- `f (z + t v(z)) (1 + t v'(z)) = g(z)` with `0 ≤ g ≤ K v'` and bounded second derivatives of `g` and of `v'`. -/
def SlopeProfile (K : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∃ (t : ℝ) (g v : ℝ → ℝ), 0 ≤ t ∧ Differentiable ℝ v ∧
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) (deriv v) ∧
      (∀ z, 0 ≤ g z ∧ 0 ≤ deriv v z ∧ g z ≤ K * deriv v z ∧
        |deriv (deriv g) z| ≤ K ∧ |deriv (deriv (deriv v)) z| ≤ K) ∧
      Function.Surjective (fun z => z + t * v z) ∧
      ∀ z, f (z + t * v z) * (1 + t * deriv v z) = g z

theorem SlopeProfile.mono {K K' : ℝ} (hK : K ≤ K') {f : ℝ → ℝ} (h : SlopeProfile K f) : SlopeProfile K' f := by
  obtain ⟨h1, t, g, v, ht, hv, hg, hp, hb, hs, he⟩ := h
  refine ⟨h1, t, g, v, ht, hv, hg, hp, fun z => ?_, hs, he⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb z
  exact ⟨b1, b2, b3.trans (mul_le_mul_of_nonneg_right hK b2), b4.trans hK, b5.trans hK⟩

private lemma deriv_neg_comp_neg (v : ℝ → ℝ) : deriv (fun y => -v (-y)) = fun y => deriv v (-y) := by
  funext y
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

private lemma deriv2_comp_neg (g : ℝ → ℝ) : deriv (deriv fun y => g (-y)) = fun y => deriv (deriv g) (-y) := by
  have h1 : (deriv fun y => g (-y)) = fun y => -deriv g (-y) := funext fun y => deriv_comp_neg g y
  rw [h1, deriv_neg_comp_neg]

theorem SlopeProfile.reflect {K : ℝ} {f : ℝ → ℝ} (h : SlopeProfile K f) : SlopeProfile K fun y => f (-y) := by
  obtain ⟨h1, t, g, v, ht, hv, hg, hp, hb, hs, he⟩ := h
  have hd := deriv_neg_comp_neg v
  refine ⟨h1.comp differentiable_neg, t, fun y => g (-y), fun y => -v (-y), ht, (hv.comp differentiable_neg).neg,
    hg.comp contDiff_neg, ?_, fun z => ?_, fun y => ?_, fun z => ?_⟩
  · rw [hd]; exact hp.comp contDiff_neg
  · rw [hd, deriv2_comp_neg, deriv2_comp_neg]
    exact hb (-z)
  · obtain ⟨z, hz⟩ := hs (-y)
    refine ⟨-z, ?_⟩
    simp only [neg_neg] at hz ⊢
    linarith
  · rw [hd]
    have := he (-z)
    have e : -(z + t * -v (-z)) = -z + t * v (-z) := by ring
    simp only [e]
    exact this

/-- A continuous function on `[0, T] × ℝ` that vanishes for large `|y|` is bounded. -/
private lemma bounded_strip {δ T M : ℝ} (hδ : 0 < δ) {W : ℝ → ℝ → ℝ} (hW : SmO δ W) (h0 : ∀ t ∈ Icc 0 T, ∀ y, M < |y| → W t y = 0) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, |W t y| ≤ K := by
  have hc : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ Icc (-|M|) |M|) :=
    (ContDiffOn.continuousOn hW).mono (prod_mono (fun t ht => (neg_lt_zero.2 hδ).trans_le ht.1) (subset_univ _))
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨|K|, abs_nonneg K, fun t ht y => ?_⟩
  by_cases hy : M < |y|
  · rw [h0 t ht y hy, abs_zero]; exact abs_nonneg K
  · have hy' : |y| ≤ |M| := (not_lt.1 hy).trans (le_abs_self M)
    exact (hK (t, y) ⟨ht, abs_le.1 hy'⟩).trans (le_abs_self K)

private lemma bounded_line {M : ℝ} {W : ℝ → ℝ} (hW : Continuous W) (h0 : ∀ y, M < |y| → W y = 0) :
    ∃ K ≥ (0 : ℝ), ∀ y, |W y| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -|M|) (b := |M|)).exists_bound_of_continuousOn hW.continuousOn
  refine ⟨|K|, abs_nonneg K, fun y => ?_⟩
  by_cases hy : M < |y|
  · rw [h0 y hy, abs_zero]; exact abs_nonneg K
  · have hy' : |y| ≤ |M| := (not_lt.1 hy).trans (le_abs_self M)
    exact (hK y (abs_le.1 hy')).trans (le_abs_self K)

/-- The derivatives vanish where a function is zero on an open set. -/
private lemma deriv_zero_far {M : ℝ} {k : ℝ → ℝ} (h : ∀ y, M < |y| → k y = 0) : ∀ y, M < |y| → deriv k y = 0 := by
  intro y hy
  have h1 : k =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
    exact h z hz
  rw [h1.deriv_eq]
  simp

/-- The slope of the family `r` at every time. -/
theorem slope_profile_r {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) :
    ∃ K ≥ (1 : ℝ), ∀ t ≥ 0, SlopeProfile K (deriv (r t)) := by
  set T := sepTime c₀ L with hT
  have hT1 : 1 ≤ T := h.sepTime_ge
  have hT0 : 0 ≤ T := by linarith
  have hV := h.speed.V_pos.le
  have hr : SmO δ r := h.sol.smooth_r
  -- the third derivative of `r` for the times up to `T`
  have hflat : ∀ t ∈ Icc 0 T, ∀ y, L + V * T < |y| → deriv (r t) y = 0 := fun t ht y hy =>
    h.flat_t ht.1 (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hV])
  obtain ⟨K₁, hK₁0, hK₁⟩ := bounded_strip (T := T) (M := L + V * T) h.δ_pos hr.dy.dy.dy fun t ht =>
    deriv_zero_far (deriv_zero_far (hflat t ht))
  -- the datum of the simple wave
  obtain ⟨hv, hvm, hvf⟩ := h.lateDatum_props hT0
  set v := lateDatum F T (s 0 L) r with hvdef
  have hv1 : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.1 hv).2
  have hv2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv v)) := (contDiff_infty_iff_deriv.1 hv1).2
  have hv3 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv v))) := (contDiff_infty_iff_deriv.1 hv2).2
  obtain ⟨K₂, hK₂0, hK₂⟩ := bounded_line (M := L + V * T) hv3.continuous
    (deriv_zero_far (deriv_zero_far fun y hy => hvf y hy.le))
  have ha := h.a_pos
  have hK := h.K_pos
  have hca : 0 < 4 * K₀ * a ^ 3 := by positivity
  have hdr : ∀ t ≥ 0, Differentiable ℝ (r t) := fun t ht y => (h.hasDeriv_r ht y).differentiableAt
  have hsl : ∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (deriv (r t)) := fun t ht => (contDiff_infty_iff_deriv.1 (h.smooth_slice ht)).2
  refine ⟨1 + K₁ + K₂ + 6 / (4 * K₀ * a ^ 3), by
    have : 0 ≤ 6 / (4 * K₀ * a ^ 3) := by positivity
    linarith, fun t ht => ?_⟩
  have hdd : Differentiable ℝ (deriv (r t)) := (hsl t ht).differentiable (by simp)
  have hKc : 0 ≤ 6 / (4 * K₀ * a ^ 3) := by positivity
  rcases le_total t T with htT | htT
  · refine ⟨hdd, 0, deriv (r t), r t, le_rfl, hdr t ht, hsl t ht, hsl t ht, fun z => ?_, fun y => ⟨y, by simp⟩, fun z => by simp⟩
    have h1 := h.slope_nonneg ht z
    have h2 := hK₁ t ⟨ht, htT⟩ z
    refine ⟨h1, h1, le_mul_of_one_le_left h1 (by linarith), h2.trans (by linarith), h2.trans (by linarith)⟩
  · have hz := h.late_lines le_rfl htT
    refine ⟨hdd, t - T, deriv (r T), v, by linarith, hv.differentiable (by simp), hsl T hT0, hv1, fun z => ?_, h.late_surj hT0 htT,
      fun z => ?_⟩
    · have h1 := h.slope_nonneg hT0 z
      have h2 := hK₁ T ⟨hT0, le_rfl⟩ z
      have hc : (r T z - s 0 L) / 6 ∈ Ioo a b := h.range_t hT0 le_rfl z L
      have h3 : HasDerivAt v (deriv F ((r T z - s 0 L) / 6) * (deriv (r T) z / 6)) z := by
        have h4 : HasDerivAt (fun y => (r T y - s 0 L) / 6) (deriv (r T) z / 6) z :=
          ((h.hasDeriv_r hT0 z).sub_const _).div_const 6
        exact ((h.speed.smooth.differentiable (by simp)) _).hasDerivAt.comp z h4
      have h5 : a ^ 3 ≤ ((r T z - s 0 L) / 6) ^ 3 := pow_le_pow_left₀ ha.le hc.1.le 3
      rw [(h.law_deriv hc).1] at h3
      have h6 : 4 * K₀ * a ^ 3 * (deriv (r T) z / 6) ≤ deriv v z := by
        rw [h3.deriv]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)
      have h7 : 0 ≤ deriv v z := le_trans (by positivity) h6
      refine ⟨h1, h7, ?_, h2.trans (by linarith), (hK₂ z).trans (by linarith)⟩
      calc deriv (r T) z = 6 / (4 * K₀ * a ^ 3) * (4 * K₀ * a ^ 3 * (deriv (r T) z / 6)) := by field_simp
        _ ≤ 6 / (4 * K₀ * a ^ 3) * deriv v z := mul_le_mul_of_nonneg_left h6 hKc
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h7
    · have h1 : HasDerivAt (fun z => z + (t - T) * v z) (1 + (t - T) * deriv v z) z :=
        (hasDerivAt_id' z).add (((hv.differentiable (by simp)) z).hasDerivAt.const_mul (t - T))
      have h2 : HasDerivAt (fun z => r t (z + (t - T) * v z)) (deriv (r t) (z + (t - T) * v z) * (1 + (t - T) * deriv v z)) z :=
        (h.hasDeriv_r ht (z + (t - T) * v z)).comp z h1
      have h3 : (fun z => r t (z + (t - T) * v z)) = r T := funext hz
      rw [h3] at h2
      exact h2.deriv.symm

/-- The slopes of the two families in an expanding flow. -/
theorem expanding_profiles {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (m B : ℝ) (C : ℕ → ℝ) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ),
      IsExpandingFlow L₀ m B C S U G X ∧
      ∃ K ≥ (1 : ℝ), ∀ t ≥ 0, ∃ f g : ℝ → ℝ,
        SlopeProfile K f ∧ SlopeProfile K g ∧
        ∀ y, G.a t y = (f y + g y) / 2 ∧
          G.rr t y ≤ K * (G.a t y ^ 2 + |deriv f y| + |deriv g y|) := by
  obtain ⟨m, B, C, U, G, X, hU, F, c₀, V, K₀, a, b, L, δ, r, s, h, rfl⟩ := expanding_flow_rs hS
  obtain ⟨K₁, hK₁, h₁⟩ := slope_profile_r h
  obtain ⟨K₂, hK₂, h₂⟩ := slope_profile_r h.mirror
  obtain ⟨B₀, hB₀, hsec⟩ := h.second_le
  refine ⟨m, B, C, U, _, X, hU, K₁ + K₂ + 4 * B₀, by linarith, fun t ht => ⟨deriv (r t), deriv (s t), (h₁ t ht).mono (by linarith), ?_,
    fun y => ?_⟩⟩
  · have h3 := (h₂ t ht).reflect.mono (show K₂ ≤ K₁ + K₂ + 4 * B₀ by linarith)
    have h4 : (fun y => deriv (fun y => -s t (-y)) (-y)) = deriv (s t) := by
      funext y
      rw [deriv_neg_reflect, neg_neg]
    rwa [h4] at h3
  · have h3 : (expRef K₀ r s).a t y = (deriv (r t) y + deriv (s t) y) / 2 := (h.derivs (h.neg_lt ht) y).1.deriv
    refine ⟨h3, ?_⟩
    have p1 := h.slope_nonneg ht y
    have p2 := h.slope_nonneg_s ht y
    have h4 := hsec t ht y
    have a1 := abs_nonneg (deriv (deriv (r t)) y)
    have a2 := abs_nonneg (deriv (deriv (s t)) y)
    have h5 : (|deriv (deriv (r t)) y| + deriv (r t) y ^ 2) + (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2) ≤
        4 * ((expRef K₀ r s).a t y ^ 2 + |deriv (deriv (r t)) y| + |deriv (deriv (s t)) y|) := by
      rw [h3]
      nlinarith [mul_nonneg p1 p2]
    have h6 : 0 ≤ (expRef K₀ r s).a t y ^ 2 + |deriv (deriv (r t)) y| + |deriv (deriv (s t)) y| := by positivity
    calc _ ≤ _ := h4
      _ ≤ B₀ * (4 * ((expRef K₀ r s).a t y ^ 2 + |deriv (deriv (r t)) y| + |deriv (deriv (s t)) y|)) :=
          mul_le_mul_of_nonneg_left h5 hB₀
      _ = 4 * B₀ * ((expRef K₀ r s).a t y ^ 2 + |deriv (deriv (r t)) y| + |deriv (deriv (s t)) y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h6

end GasFollowsEuler
