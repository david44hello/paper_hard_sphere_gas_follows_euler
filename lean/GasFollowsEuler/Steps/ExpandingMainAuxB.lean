-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.ExpandingFlow

public import GasFollowsEuler.Steps.ExpandingMainAux

@[expose] public section

/-!
# Tools for Theorem 1.3, part B

An expanding flow in its mass coordinate, the comparison of the flow at two places that are close, and the entropy of the
datum relative to the reference.
-/

namespace GasFollowsEuler

namespace XMain

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Small lemmas -/

theorem stateDist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

theorem stateDist_comm (S S' : State) : stateDist S S' = stateDist S' S := by
  unfold stateDist
  rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]

theorem eq_of_stateDist {S S' : State} (h : stateDist S S' ≤ 0) : S = S' := by
  unfold stateDist at h
  have h1 := abs_nonneg (S.ρ - S'.ρ)
  have h2 := abs_nonneg (S.u - S'.u)
  have h3 := abs_nonneg (S.θ - S'.θ)
  ext
  · exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
  · exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
  · exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))

theorem stateDist_self (S : State) : stateDist S S = 0 := by simp [stateDist]

theorem ofReal_abs_integral_le (F : ℝ → ℝ) (a b : ℝ) :
    ENNReal.ofReal |∫ q in a..b, F q| ≤ ∫⁻ q in Icc (min a b) (max a b), ENNReal.ofReal |F q| := by
  have h1 : |∫ q in a..b, F q| = |∫ q in Ioc (min a b) (max a b), F q| := by
    have := intervalIntegral.norm_intervalIntegral_eq F a b volume
    simpa only [Real.norm_eq_abs, uIoc] using this
  rw [h1, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [Real.eNorm_eq_ofReal_abs]
  exact lintegral_mono_set Ioc_subset_Icc_self

/-! ### The flow in the mass coordinate -/

section flow

variable {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}

theorem flow_C_nonneg (hU : IsExpandingFlow L₀ m B C S U G X) : 0 ≤ C 0 := by
  have h := hU.slope 0 le_rfl 0
  have h1 := h.1.trans h.2.1
  simpa using h1

theorem state_inBox (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    (G.state s y).InBox m B := by
  rw [hU.state s hs y]; exact hU.box s hs _

theorem slice_diff {k : ℝ → ℝ → ℝ} {s y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) :
    DifferentiableAt ℝ (k s) y := by
  have h1 : DifferentiableAt ℝ (Function.uncurry k) (s, y) := h.differentiableAt (by norm_num)
  exact h1.comp (f := fun y' : ℝ => (s, y')) y (by fun_prop)

theorem state_lip (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) {D : Set ℝ} (hD : Convex ℝ D) {δ : ℝ}
    (hδ : ∀ y ∈ D, G.a s y ≤ δ) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    stateDist (G.state s a) (G.state s b) ≤ (C 0 / m ^ 2 + 1 + C 0) * δ * |a - b| := by
  have hm := hU.m_pos
  have hC := flow_C_nonneg hU
  have hsl := fun y => hU.slope s hs y
  have h1 : |G.τ s a - G.τ s b| ≤ C 0 * δ * |a - b| := by
    have := hD.norm_image_sub_le_of_norm_deriv_le (f := G.τ s) (C := C 0 * δ)
      (fun y _ => slice_diff (hU.smooth_τ s hs y)) (fun y hy => by
        rw [Real.norm_eq_abs]
        have h2 := (hsl y).2.2.1
        have h3 := abs_nonneg (G.b s y)
        have h4 : C 0 * G.a s y ≤ C 0 * δ := by gcongr; exact hδ y hy
        linarith) hb ha
    simpa only [Real.norm_eq_abs] using this
  have h2 : |G.u s a - G.u s b| ≤ δ * |a - b| := by
    have := hD.norm_image_sub_le_of_norm_deriv_le (f := G.u s) (C := δ)
      (fun y _ => slice_diff (hU.smooth_u s hs y)) (fun y hy => by
        change ‖G.a s y‖ ≤ δ
        rw [Real.norm_eq_abs, abs_of_nonneg (hsl y).1]
        exact hδ y hy) hb ha
    simpa only [Real.norm_eq_abs] using this
  have h3 : |G.θ s a - G.θ s b| ≤ C 0 * δ * |a - b| := by
    have := hD.norm_image_sub_le_of_norm_deriv_le (f := G.θ s) (C := C 0 * δ)
      (fun y _ => slice_diff (hU.smooth_θ s hs y)) (fun y hy => by
        change ‖G.b s y‖ ≤ C 0 * δ
        rw [Real.norm_eq_abs]
        have h2 := (hsl y).2.2.1
        have h3 := abs_nonneg (deriv (G.τ s) y)
        have h4 : C 0 * G.a s y ≤ C 0 * δ := by gcongr; exact hδ y hy
        linarith) hb ha
    simpa only [Real.norm_eq_abs] using this
  have hτa := (hU.boxG s hs a).1
  have hτb := (hU.boxG s hs b).1
  have h4 : |(G.τ s a)⁻¹ - (G.τ s b)⁻¹| ≤ C 0 / m ^ 2 * δ * |a - b| := by
    have ha0 : 0 < G.τ s a := hm.trans_le hτa
    have hb0 : 0 < G.τ s b := hm.trans_le hτb
    have h5 : (G.τ s a)⁻¹ - (G.τ s b)⁻¹ = (G.τ s b - G.τ s a) / (G.τ s a * G.τ s b) := by
      field_simp
    rw [h5, abs_div, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm]
    calc _ ≤ (C 0 * δ * |a - b|) / m ^ 2 := by
          refine div_le_div₀ ((abs_nonneg _).trans h1) h1 (by positivity) ?_
          rw [sq]; exact mul_le_mul hτa hτb hm.le ha0.le
      _ = _ := by ring
  change |(G.τ s a)⁻¹ - (G.τ s b)⁻¹| + |G.u s a - G.u s b| + |G.θ s a - G.θ s b| ≤ _
  calc _ ≤ C 0 / m ^ 2 * δ * |a - b| + δ * |a - b| + C 0 * δ * |a - b| := by gcongr
    _ = _ := by ring

theorem flow_lip (hU : IsExpandingFlow L₀ m B C S U G X) : ∃ K ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ),
    (∀ a b, stateDist (G.state s a) (G.state s b) ≤ K / (1 + s) * |a - b|) ∧
    (∀ a b, K * (1 + s) ≤ a → K * (1 + s) ≤ b → G.state s a = G.state s b) ∧
    (∀ a b, a ≤ -(K * (1 + s)) → b ≤ -(K * (1 + s)) → G.state s a = G.state s b) := by
  have hm := hU.m_pos
  have hC := flow_C_nonneg hU
  set c := C 0 / m ^ 2 + 1 + C 0 with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ C 0 / m ^ 2 := by positivity
    linarith
  refine ⟨c * C 0 + C 0 + 1, by nlinarith, fun s hs => ⟨fun a b => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_⟩⟩
  · have h1s : 0 < 1 + s := by linarith
    refine (state_lip hU hs convex_univ (δ := C 0 / (1 + s)) (fun y _ => (hU.slope s hs y).2.1) (mem_univ a)
      (mem_univ b)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← hc, ← mul_div_assoc]
    gcongr
    linarith
  · have h1s : 0 < 1 + s := by linarith
    refine eq_of_stateDist ((state_lip hU hs (convex_Ici (C 0 * (1 + s))) (δ := 0) (fun y hy => ?_) ?_ ?_).trans
      (by simp))
    · exact ((hU.slope s hs y).2.2.2 ((mem_Ici.1 hy).trans (le_abs_self y))).le
    · refine le_trans ?_ ha
      gcongr
      nlinarith
    · refine le_trans ?_ hb
      gcongr
      nlinarith
  · have h1s : 0 < 1 + s := by linarith
    have hle : C 0 * (1 + s) ≤ (c * C 0 + C 0 + 1) * (1 + s) := by
      gcongr
      nlinarith
    refine eq_of_stateDist ((state_lip hU hs (convex_Iic (-(C 0 * (1 + s)))) (δ := 0) (fun y hy => ?_) ?_ ?_).trans
      (by simp))
    · have h2 := mem_Iic.1 hy
      exact ((hU.slope s hs y).2.2.2 (by linarith [neg_abs_le y])).le
    · exact mem_Iic.2 (by linarith)
    · exact mem_Iic.2 (by linarith)

theorem flow_cont (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun x => (U s x).ρ) ∧ Continuous (fun x => (U s x).u) ∧ Continuous (fun x => (U s x).θ) := by
  obtain ⟨L, hL⟩ := hU.flow (s + 1) (by linarith)
  have hmem : ∀ x : ℝ, ((s, x) : ℝ × ℝ) ∈ Icc 0 (s + 1) ×ˢ (univ : Set ℝ) := fun x => ⟨⟨hs, by linarith⟩, mem_univ _⟩
  have hc : Continuous fun x : ℝ => ((s, x) : ℝ × ℝ) := by fun_prop
  exact ⟨hL.smooth_ρ.continuousOn.comp_continuous hc hmem, hL.smooth_u.continuousOn.comp_continuous hc hmem,
    hL.smooth_θ.continuousOn.comp_continuous hc hmem⟩

/-- The mass coordinate of the flow at the point `x`. -/
noncomputable def flowMass (U : ℝ → ℝ → State) (X : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ := ∫ q in (X s 0)..x, (U s q).ρ

theorem flowMass_sub (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (x x' : ℝ) :
    m * |x - x'| ≤ |flowMass U X s x - flowMass U X s x'| ∧
      |flowMass U X s x - flowMass U X s x'| ≤ B * |x - x'| := by
  have hc := (flow_cont hU hs).1
  have hm := hU.m_pos
  have key : ∀ x x' : ℝ, x' ≤ x → m * |x - x'| ≤ |flowMass U X s x - flowMass U X s x'| ∧
      |flowMass U X s x - flowMass U X s x'| ≤ B * |x - x'| := by
    intro x x' h
    have h1 : flowMass U X s x - flowMass U X s x' = ∫ q in x'..x, (U s q).ρ := by
      unfold flowMass
      rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h2 : m * (x - x') ≤ ∫ q in x'..x, (U s q).ρ := by
      have := intervalIntegral.integral_mono_on h (continuous_const.intervalIntegrable (μ := volume) x' x)
        (hc.intervalIntegrable x' x) (fun q _ => (hU.box s hs q).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have h3 : ∫ q in x'..x, (U s q).ρ ≤ B * (x - x') := by
      have := intervalIntegral.integral_mono_on h (hc.intervalIntegrable x' x)
        (continuous_const.intervalIntegrable (μ := volume) x' x) (fun q _ => (hU.box s hs q).2.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have h4 : 0 ≤ x - x' := by linarith
    have h5 : 0 ≤ m * (x - x') := by positivity
    rw [h1, abs_of_nonneg h4, abs_of_nonneg (h5.trans h2)]
    exact ⟨h2, h3⟩
  rcases le_total x' x with h | h
  · exact key x x' h
  · rw [abs_sub_comm x, abs_sub_comm (flowMass U X s x)]
    exact key x' x h

theorem flowMass_X (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    flowMass U X s (X s y) = y := by
  have hc := (flow_cont hU hs).1
  have hd : ∀ y, HasDerivAt (fun y => flowMass U X s (X s y) - y) 0 y := by
    intro y
    have h1 : HasDerivAt (flowMass U X s) ((U s (X s y)).ρ) (X s y) :=
      (hc.integral_hasStrictDerivAt (X s 0) (X s y)).hasDerivAt
    have h2 := (hU.space s hs y).1
    have h3 := (h1.comp y h2).sub (hasDerivAt_id y)
    have h4 : (U s (X s y)).ρ = (G.τ s y)⁻¹ := by rw [← hU.state s hs y]; rfl
    have h5 : G.τ s y ≠ 0 := (hU.m_pos.trans_le (hU.boxG s hs y).1).ne'
    rw [h4, inv_mul_cancel₀ h5, sub_self] at h3
    exact h3
  have h1 := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) y 0
  have h2 : flowMass U X s (X s 0) = 0 := intervalIntegral.integral_same
  simp only [h2, sub_zero] at h1
  linarith

theorem X_flowMass (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    X s (flowMass U X s x) = x := by
  have h1 := (flowMass_sub hU hs (X s (flowMass U X s x)) x).1
  rw [flowMass_X hU hs, sub_self, abs_zero] at h1
  have h2 := hU.m_pos
  have h3 : |X s (flowMass U X s x) - x| ≤ 0 := by
    by_contra h
    nlinarith [not_le.1 h]
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))

theorem flow_eq_state (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    U s x = G.state s (flowMass U X s x) := by
  rw [hU.state s hs, X_flowMass hU hs]

theorem X_time (hU : IsExpandingFlow L₀ m B C S U G X) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (y : ℝ) :
    |X s y - X s' y| ≤ B * |s - s'| := by
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s' => X s' y)
    (f' := fun s' => G.u s' y) (C := B) (fun r hr => (hU.space r hr y).2)
    (fun r hr => (hU.boxG r hr y).2.2.1) (mem_Ici.2 hs') (mem_Ici.2 hs)
  simpa only [Real.norm_eq_abs] using this

theorem X_space (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (y y' : ℝ) :
    |X s y - X s y'| ≤ B * |y - y'| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := X s)
    (f' := G.τ s) (C := B) (fun r _ => (hU.space s hs r).1.hasDerivWithinAt)
    (fun r _ => by
      have h := hU.boxG s hs r
      rw [Real.norm_eq_abs, abs_of_pos (hU.m_pos.trans_le h.1)]
      exact h.2.1) (mem_univ y') (mem_univ y)
  simpa only [Real.norm_eq_abs] using this

/-! ### The flow at two places that are close -/

/-- If the mass coordinate `y(x)` differs from the one of the flow by at most `A (t + |x|)^{1/2}`, the squared distance of
the parameters has a bounded integral. -/
theorem flow_compare (hU : IsExpandingFlow L₀ m B C S U G X) {A : ℝ} (hA : 0 ≤ A) : ∃ K ≥ (0 : ℝ),
    ∀ t₀ t : ℝ, 1 ≤ t₀ → t₀ ≤ t → ∀ y : ℝ → ℝ,
      (∀ x, |y x - t₀ * flowMass U X (t / t₀ - 1) (x / t₀)| ≤ A * Real.sqrt (t + |x|)) →
        (∫⁻ x, ENNReal.ofReal (stateDist (G.state (t / t₀ - 1) (y x / t₀)) (U (t / t₀ - 1) (x / t₀)) ^ 2)) ≤
          ENNReal.ofReal K := by
  obtain ⟨K₀, hK₀, hlip⟩ := flow_lip hU
  have hm := hU.m_pos
  have hB := hU.one_le_B
  set R : ℝ := 1 + 2 * B + 32 * A ^ 2 / m ^ 2 + 4 * K₀ / m with hR
  have hR1 : 1 ≤ R ∧ 2 * B ≤ R ∧ 32 * A ^ 2 / m ^ 2 ≤ R ∧ 4 * K₀ / m ≤ R := by
    have h1 : 0 ≤ 32 * A ^ 2 / m ^ 2 := by positivity
    have h2 : 0 ≤ 4 * K₀ / m := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hR1
  refine ⟨2 * R * (K₀ ^ 2 * A ^ 2 * (1 + R)), by positivity, fun t₀ t ht₀ ht y hy => ?_⟩
  have ht₀0 : 0 < t₀ := by linarith
  have ht0 : 0 < t := by linarith
  set s := t / t₀ - 1 with hs
  have hs0 : 0 ≤ s := by
    have : 1 ≤ t / t₀ := (one_le_div ht₀0).2 ht
    linarith
  have hs1 : 1 + s = t / t₀ := by rw [hs]; ring
  obtain ⟨hl1, hl2, hl3⟩ := hlip s hs0
  -- far away the two states are equal
  have hfar : ∀ x, R * t < |x| → G.state s (y x / t₀) = U s (x / t₀) := by
    intro x hx
    rw [flow_eq_state hU hs0]
    set Y := t₀ * flowMass U X s (x / t₀) with hY
    have hx0 : 0 < |x| := lt_of_le_of_lt (by positivity) hx
    have hYM : flowMass U X s (x / t₀) = Y / t₀ := by rw [hY]; field_simp
    have h1 : m / 2 * |x| ≤ |Y| := by
      have h2 := (flowMass_sub hU hs0 (x / t₀) (X s 0)).1
      rw [flowMass_X hU hs0, sub_zero, hYM, abs_div, abs_of_pos ht₀0] at h2
      have h3 : |X s 0| ≤ B * s := by
        have := X_time hU hs0 le_rfl 0
        rwa [hU.base, sub_zero, sub_zero, abs_of_nonneg hs0] at this
      have h4 : |x| / t₀ - B * s ≤ |x / t₀ - X s 0| := by
        have h5 := abs_sub_abs_le_abs_sub (x / t₀) (X s 0)
        rw [abs_div, abs_of_pos ht₀0] at h5
        linarith
      have h6 : m * (|x| / t₀ - B * s) ≤ |Y| / t₀ := (mul_le_mul_of_nonneg_left h4 hm.le).trans h2
      rw [le_div_iff₀ ht₀0] at h6
      have h7 : m * (|x| / t₀ - B * s) * t₀ = m * (|x| - B * (t - t₀)) := by
        rw [hs]; field_simp
      rw [h7] at h6
      refine le_trans ?_ h6
      have h8 : B * (t - t₀) ≤ |x| / 2 := by nlinarith
      nlinarith
    have h2 : |y x - Y| ≤ m / 4 * |x| := by
      refine (hy x).trans ?_
      have h3 : t + |x| ≤ 2 * |x| := by nlinarith
      have h4 : (A * Real.sqrt (t + |x|)) ^ 2 ≤ (m / 4 * |x|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h5 : 32 * A ^ 2 ≤ m ^ 2 * |x| := by
          have h6 : 32 * A ^ 2 / m ^ 2 ≤ |x| := by nlinarith
          rw [div_le_iff₀ (by positivity)] at h6
          linarith
        calc A ^ 2 * (t + |x|) ≤ A ^ 2 * (2 * |x|) := by gcongr
          _ = (32 * A ^ 2) * |x| / 16 := by ring
          _ ≤ (m ^ 2 * |x|) * |x| / 16 := by gcongr
          _ = _ := by ring
      exact le_of_sq_le_sq h4 (by positivity)
    have h3 : K₀ * t ≤ m / 4 * |x| := by
      have h4 : 4 * K₀ / m * t < |x| := lt_of_le_of_lt (by gcongr) hx
      have h5 : K₀ * t = m / 4 * (4 * K₀ / m * t) := by field_simp
      rw [h5]
      gcongr
    have h4 : K₀ * (1 + s) = K₀ * t / t₀ := by rw [hs1]; ring
    have h5 := abs_le.1 h2
    rw [hYM]
    rcases le_total 0 Y with h | h
    · rw [abs_of_nonneg h] at h1
      refine hl2 _ _ ?_ ?_
      · rw [h4]; gcongr; linarith
      · rw [h4]; gcongr; nlinarith
    · rw [abs_of_nonpos h] at h1
      refine hl3 _ _ ?_ ?_
      · rw [h4, ← neg_div]; gcongr; linarith
      · rw [h4, ← neg_div]; gcongr; nlinarith
  -- the bound at each point
  have hpt : ∀ x, ENNReal.ofReal (stateDist (G.state s (y x / t₀)) (U s (x / t₀)) ^ 2) ≤
      (Icc (-(R * t)) (R * t)).indicator (fun _ => ENNReal.ofReal (K₀ ^ 2 * A ^ 2 * (1 + R) / t)) x := by
    intro x
    by_cases hx : |x| ≤ R * t
    · rw [indicator_of_mem (mem_Icc.2 (abs_le.1 hx))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : stateDist (G.state s (y x / t₀)) (U s (x / t₀)) ≤ K₀ * (A * Real.sqrt (t + |x|)) / t := by
        rw [flow_eq_state hU hs0]
        refine (hl1 _ _).trans ?_
        have h2 : |y x / t₀ - flowMass U X s (x / t₀)| = |y x - t₀ * flowMass U X s (x / t₀)| / t₀ := by
          rw [← abs_of_pos ht₀0, ← abs_div, abs_of_pos ht₀0]
          congr 1
          field_simp
        rw [h2, hs1]
        calc _ = K₀ * |y x - t₀ * flowMass U X s (x / t₀)| / t := by field_simp
          _ ≤ _ := by gcongr; exact hy x
      calc _ ≤ (K₀ * (A * Real.sqrt (t + |x|)) / t) ^ 2 := pow_le_pow_left₀ (stateDist_nonneg _ _) h1 2
        _ = K₀ ^ 2 * A ^ 2 * (t + |x|) / t ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ K₀ ^ 2 * A ^ 2 * (t + R * t) / t ^ 2 := by gcongr
        _ = _ := by field_simp
    · rw [hfar x (not_le.1 hx), stateDist_self]
      simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-! ### The entropy of the datum -/

theorem stateMeas_flow (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (t₀ : ℝ) :
    StateMeas (fun x => U s (x / t₀)) := by
  obtain ⟨h1, h2, h3⟩ := flow_cont hU hs
  have h4 : Continuous fun x : ℝ => x / t₀ := by fun_prop
  exact ⟨(h1.comp h4).measurable, (h2.comp h4).measurable, (h3.comp h4).measurable⟩

theorem stateMeas_ref (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (t₀ : ℝ) {y : ℝ → ℝ}
    (hy : Continuous y) : StateMeas (fun x => G.state s (y x / t₀)) := by
  have h4 : Continuous fun x : ℝ => y x / t₀ := by fun_prop
  have hc : ∀ k : ℝ → ℝ → ℝ, (∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) → Continuous (k s) := fun k hk =>
    continuous_iff_continuousAt.2 fun y => (slice_diff (hk y)).continuousAt
  exact ⟨((hc _ (hU.smooth_τ s hs)).comp h4).measurable.inv, ((hc _ (hU.smooth_u s hs)).comp h4).measurable,
    ((hc _ (hU.smooth_θ s hs)).comp h4).measurable⟩

theorem flow_start (hU : IsExpandingFlow L₀ m B C S U G X) {p h P : ℝ} (hp : 6 < p) (hh : 0 ≤ h) (hP : 0 ≤ P) :
    ∃ h₁ ≥ (0 : ℝ), ∀ t₀ ≥ (1 : ℝ), ∀ g₀ : Phase → ℝ, Measurable g₀ → (∀ z, 0 ≤ g₀ z) →
      phaseNorm p g₀ ≤ ENNReal.ofReal P → relEnt g₀ (fun z => (U 0 (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal h →
      ∀ y₀ : ℝ → ℝ, y₀ 0 = 0 → (∀ x x', y₀ x' - y₀ x = ∫ q in x..x', dens (fun v => g₀ (q, v))) →
        (∫⁻ z : Phase, ENNReal.ofReal (G.θ 0 (y₀ z.1 / t₀) *
          relDensity (g₀ z) ((G.state 0 (y₀ z.1 / t₀)).gas z.2))) ≤ ENNReal.ofReal h₁ := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨Cy, hCy, hyoung⟩ := young_interval hm hB
  obtain ⟨Cc, hCc, hchange⟩ := relEnt_change hm hB
  obtain ⟨K, hK, hcomp⟩ := flow_compare hU (A := 2 * (Cy * (1 + h))) (by positivity)
  refine ⟨B * (Cc * h + Cc * K), by positivity, fun t₀ ht₀ g₀ hg hg0 hgn hge y₀ hy₀ hy => ?_⟩
  have ht₀0 : 0 < t₀ := by linarith
  have h0 : t₀ / t₀ - 1 = 0 := by rw [div_self ht₀0.ne', sub_self]
  have hslice : ∀ᵐ x : ℝ, Integrable (fun v => g₀ (x, v)) ∧ Integrable (fun v : Vec3 => v 0 * g₀ (x, v)) ∧
      |dens (fun v => g₀ (x, v))| ≤ P * velConst := by
    filter_upwards [phase_slice hP hgn] with x hx
    obtain ⟨h1, h2, h3, -⟩ := vel_bounds hp hP (hg.comp measurable_prodMk_left) hx
    exact ⟨h1, h2, h3⟩
  have hdm : Measurable fun x : ℝ => dens (fun v => g₀ (x, v)) :=
    (measurable_dens (f := fun _ => g₀) (hg.comp measurable_snd)).comp (measurable_prodMk_left (x := (0 : ℝ)))
  have hdi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => dens (fun v => g₀ (x, v))) volume a b := fun a b =>
    (intervalIntegrable_const (c := P * velConst)).mono_fun hdm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_of_ae hslice] with x hx
      have h1 := (abs_nonneg _).trans hx.2.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      exact hx.2.2)
  have hyc : Continuous y₀ := by
    have h1 : y₀ = fun x => ∫ q in (0 : ℝ)..x, dens (fun v => g₀ (q, v)) := by
      funext x
      have := hy 0 x
      rw [hy₀, sub_zero] at this
      exact this
    rw [h1]
    exact intervalIntegral.continuous_primitive hdi 0
  -- the distance of the two mass coordinates
  have hdist : ∀ x, |y₀ x - t₀ * flowMass U X (t₀ / t₀ - 1) (x / t₀)| ≤
      2 * (Cy * (1 + h)) * Real.sqrt (t₀ + |x|) := by
    intro x
    have hc := (flow_cont hU le_rfl).1
    have hc' : Continuous fun q : ℝ => (U 0 (q / t₀)).ρ := hc.comp (by fun_prop)
    have h1 : t₀ * flowMass U X (t₀ / t₀ - 1) (x / t₀) = ∫ q in (0 : ℝ)..x, (U 0 (q / t₀)).ρ := by
      rw [h0]
      unfold flowMass
      rw [hU.base, intervalIntegral.integral_comp_div (fun q => (U 0 q).ρ) ht₀0.ne', zero_div, smul_eq_mul]
    have h2 : y₀ x = ∫ q in (0 : ℝ)..x, dens (fun v => g₀ (q, v)) := by
      have := hy 0 x
      rwa [hy₀, sub_zero] at this
    rw [h1, h2, ← intervalIntegral.integral_sub (hdi _ _) (hc'.intervalIntegrable _ _)]
    have h3 : ENNReal.ofReal |∫ q in (0 : ℝ)..x, (dens (fun v => g₀ (q, v)) - (U 0 (q / t₀)).ρ)| ≤
        ENNReal.ofReal (Cy * (1 + h) * (1 + Real.sqrt (max 0 x - min 0 x))) := by
      refine (ofReal_abs_integral_le _ _ _).trans (le_trans ?_ (hyoung (fun x => U 0 (x / t₀)) g₀
        (stateMeas_flow hU le_rfl t₀) (fun x => hU.box 0 le_rfl _) hg hg0 h hh hge _ _ min_le_max))
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [hslice] with q hq
      exact (moment_diff hm hB (hU.box 0 le_rfl _) hq.1 hq.2.1).1
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), max_sub_min_eq_abs, sub_zero] at h3
    refine h3.trans ?_
    have h4 : 1 ≤ Real.sqrt (t₀ + |x|) := Real.one_le_sqrt.2 (by linarith [abs_nonneg x])
    have h5 : Real.sqrt |x| ≤ Real.sqrt (t₀ + |x|) := Real.sqrt_le_sqrt (by linarith)
    calc _ ≤ Cy * (1 + h) * (Real.sqrt (t₀ + |x|) + Real.sqrt (t₀ + |x|)) := by gcongr
      _ = _ := by ring
  have h1 := hcomp t₀ t₀ ht₀ le_rfl y₀ hdist
  rw [h0] at h1
  simp only [stateDist_comm (G.state _ _)] at h1
  have h2 := hchange (fun x => U 0 (x / t₀)) (fun x => G.state 0 (y₀ x / t₀)) g₀ (stateMeas_flow hU le_rfl t₀)
    (stateMeas_ref hU le_rfl t₀ hyc) (fun x => hU.box 0 le_rfl _) (fun x => state_inBox hU le_rfl _) hg hg0 h K hh hK
    hge h1
  calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal B * ENNReal.ofReal
        (relDensity (g₀ z) ((G.state 0 (y₀ z.1 / t₀)).gas z.2)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (by linarith)]
        have hθ := (hU.boxG 0 le_rfl (y₀ z.1 / t₀)).2.2.2
        rcases le_total (relDensity (g₀ z) ((G.state 0 (y₀ z.1 / t₀)).gas z.2)) 0 with hk | hk
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hm.le.trans hθ.1) hk)]
          exact bot_le
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hθ.2 hk)
    _ = ENNReal.ofReal B * relEnt g₀ (fun z => (G.state 0 (y₀ z.1 / t₀)).gas z.2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (Cc * h + Cc * K) := by gcongr
    _ = _ := (ENNReal.ofReal_mul (by linarith)).symm

end flow

end XMain

end GasFollowsEuler
