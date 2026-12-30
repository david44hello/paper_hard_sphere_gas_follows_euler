-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerAux3

public import GasFollowsEuler.Steps.ExpandingFlow

@[expose] public section

/-! # Tools for Theorem 1.3 with an initial layer, 1: an expanding flow changes slowly in time -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma mvt {g g' : ℝ → ℝ} {a b M : ℝ} (h : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x) (hM : ∀ x ∈ uIcc a b, |g' x| ≤ M) :
    |g b - g a| ≤ M * |b - a| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (s := uIcc a b) (C := M)
    (fun x hx => (h x hx).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx) (convex_uIcc a b)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using h1

section

variable {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}

lemma ref_diff_y {k : ℝ → ℝ → ℝ} {s y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) : HasDerivAt (k s) (deriv (k s) y) y := by
  have h1 : DifferentiableAt ℝ (Function.uncurry k) (s, y) := h.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun y' : ℝ => ((s, y') : ℝ × ℝ)) y := by fun_prop
  exact (DifferentiableAt.comp y h1 h2).hasDerivAt

lemma ref_diff_s {k : ℝ → ℝ → ℝ} {s y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) :
    HasDerivAt (fun s' => k s' y) (deriv (fun s' => k s' y) s) s := by
  have h1 : DifferentiableAt ℝ (Function.uncurry k) (s, y) := h.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun s' : ℝ => ((s', y) : ℝ × ℝ)) s := by fun_prop
  exact (DifferentiableAt.comp s h1 h2).hasDerivAt

/-- The change of the state in the mass coordinate, in terms of a bound `M` for the slope `𝖺`. -/
lemma state_change (hU : IsExpandingFlow L₀ m B C S U G X) : ∃ K ≥ (0 : ℝ), ∀ (s r y y' M : ℝ), 0 ≤ s → 0 ≤ r → 0 ≤ M →
    (∀ σ ∈ Icc s (s + r), ∀ η ∈ uIcc y y', G.a σ η ≤ M) →
      stateDist (G.state s y) (G.state (s + r) y') ≤ K * M * (|y' - y| + r) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  have hB0 : 0 < B := by linarith
  have hA : 0 ≤ C 0 := by
    obtain ⟨h1, h2, _⟩ := hU.slope 0 le_rfl 0
    have := h1.trans h2
    simpa using this
  set A := C 0 with hAd
  set c₁ : ℝ := A + 1 + (B / m) + 2 * (B * A) / m ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨c₁ * (1 / m ^ 2 + 2), by positivity, ?_⟩
  intro s r y y' M hs hr hM hMa
  have hsr : 0 ≤ s + r := by linarith
  have hsI : s + r ∈ Icc s (s + r) := ⟨by linarith, le_rfl⟩
  have hyI : y ∈ uIcc y y' := left_mem_uIcc
  have hpos : ∀ σ ∈ Icc s (s + r), 0 ≤ σ := fun σ hσ => hs.trans hσ.1
  have hIcc : uIcc s (s + r) = Icc s (s + r) := uIcc_of_le (by linarith)
  -- the derivatives
  have dy : ∀ η ∈ uIcc y y', |deriv (G.τ (s + r)) η| ≤ c₁ * M ∧ |deriv (G.u (s + r)) η| ≤ c₁ * M ∧ |deriv (G.θ (s + r)) η| ≤ c₁ * M := by
    intro η hη
    obtain ⟨h1, _, h3, _⟩ := hU.slope (s + r) hsr η
    have h4 := hMa (s + r) hsI η hη
    have h5 : A * G.a (s + r) η ≤ A * M := mul_le_mul_of_nonneg_left h4 hA
    have h6 : A * M ≤ c₁ * M := mul_le_mul_of_nonneg_right (by rw [hc₁]; have : 0 ≤ B / m + 2 * (B * A) / m ^ 2 := by positivity
                                                               linarith) hM
    have h7 : M ≤ c₁ * M := le_mul_of_one_le_left hM (by rw [hc₁]; have : 0 ≤ B / m + 2 * (B * A) / m ^ 2 := by positivity
                                                         linarith)
    refine ⟨?_, ?_, ?_⟩
    · have := abs_nonneg (G.b (s + r) η); linarith
    · change |G.a (s + r) η| ≤ _
      rw [abs_of_nonneg h1]; linarith
    · change |G.b (s + r) η| ≤ _
      have := abs_nonneg (deriv (G.τ (s + r)) η); linarith
  have dt : ∀ σ ∈ Icc s (s + r), |deriv (fun s' => G.τ s' y) σ| ≤ c₁ * M ∧ |deriv (fun s' => G.u s' y) σ| ≤ c₁ * M ∧
      |deriv (fun s' => G.θ s' y) σ| ≤ c₁ * M := by
    intro σ hσ
    have hσ0 := hpos σ hσ
    obtain ⟨h1, _, h3, _⟩ := hU.slope σ hσ0 y
    have h4 := hMa σ hσ y hyI
    obtain ⟨b1, b2, b3, b4, b5⟩ := hU.boxG σ hσ0 y
    have hτ0 : 0 < G.τ σ y := by linarith
    have hθ0 : 0 < G.θ σ y := by linarith
    have hx1 : 0 ≤ A := hA
    have hx2 : 0 ≤ B / m := by positivity
    have hx3 : 0 ≤ 2 * (B * A) / m ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hU.mass σ hσ0 y, abs_of_nonneg h1]
      exact h4.trans (le_mul_of_one_le_left hM (by rw [hc₁]; linarith))
    · have h5 : deriv (fun s' => G.u s' y) σ = -deriv (G.pres σ) y := by
        have := hU.momentum σ hσ0 y
        unfold Ref.r₀ at this; linarith
      have d1 := ref_diff_y (hU.smooth_θ σ hσ0 y)
      have d2 := ref_diff_y (hU.smooth_τ σ hσ0 y)
      have h6 : deriv (G.pres σ) y = (deriv (G.θ σ) y * G.τ σ y - G.θ σ y * deriv (G.τ σ) y) / G.τ σ y ^ 2 :=
        (d1.div d2 hτ0.ne').deriv
      have h7 : |deriv (G.θ σ) y| ≤ A * M := by
        have := abs_nonneg (deriv (G.τ σ) y)
        have h8 : A * G.a σ y ≤ A * M := mul_le_mul_of_nonneg_left h4 hA
        change |G.b σ y| ≤ _; linarith
      have h8 : |deriv (G.τ σ) y| ≤ A * M := by
        have := abs_nonneg (G.b σ y)
        have h8 : A * G.a σ y ≤ A * M := mul_le_mul_of_nonneg_left h4 hA
        linarith
      rw [h5, h6, abs_neg, abs_div, abs_of_pos (by positivity : 0 < G.τ σ y ^ 2), div_le_iff₀ (by positivity)]
      have h9 : |deriv (G.θ σ) y * G.τ σ y - G.θ σ y * deriv (G.τ σ) y| ≤ 2 * (B * A) * M := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hτ0, abs_of_pos hθ0]
        have k1 : |deriv (G.θ σ) y| * G.τ σ y ≤ A * M * B := mul_le_mul h7 b2 hτ0.le (by positivity)
        have k2 : G.θ σ y * |deriv (G.τ σ) y| ≤ B * (A * M) := mul_le_mul b5 h8 (abs_nonneg _) hB0.le
        linarith
      have h10 : m ^ 2 ≤ G.τ σ y ^ 2 := pow_le_pow_left₀ hm.le b1 2
      have h11 : 2 * (B * A) * M = 2 * (B * A) / m ^ 2 * M * m ^ 2 := by field_simp
      rw [h11] at h9
      have h12 : 2 * (B * A) / m ^ 2 * M ≤ c₁ * M := mul_le_mul_of_nonneg_right (by rw [hc₁]; linarith) hM
      calc _ ≤ _ := h9
        _ ≤ c₁ * M * m ^ 2 := mul_le_mul_of_nonneg_right h12 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by positivity)
    · rw [hU.energy σ hσ0 y]
      have h5 : 0 ≤ G.pres σ y := by unfold Ref.pres; positivity
      have h6 : G.pres σ y ≤ B / m := by unfold Ref.pres; exact div_le_div₀ hB0.le b5 hm b1
      rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h5, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      have h7 : 2 / 3 * G.pres σ y ≤ B / m := by linarith
      calc _ ≤ B / m * M := mul_le_mul h7 h4 h1 hx2
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hc₁]; linarith) hM
  -- the values
  have tot : ∀ {k : ℝ → ℝ → ℝ}, (∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) →
      (∀ η ∈ uIcc y y', |deriv (k (s + r)) η| ≤ c₁ * M) → (∀ σ ∈ Icc s (s + r), |deriv (fun s' => k s' y) σ| ≤ c₁ * M) →
        |k s y - k (s + r) y'| ≤ c₁ * M * (|y' - y| + r) := by
    intro k hk h1 h2
    have k1 := mvt (g := k (s + r)) (a := y) (b := y') (fun η _ => ref_diff_y (hk _ hsr η)) h1
    have k2 := mvt (g := fun s' => k s' y) (a := s) (b := s + r) (fun σ hσ => ref_diff_s (hk σ (hpos σ (hIcc ▸ hσ)) y))
      (fun σ hσ => h2 σ (hIcc ▸ hσ))
    rw [add_sub_cancel_left, abs_of_nonneg hr] at k2
    have k3 : k s y - k (s + r) y' = -((k (s + r) y' - k (s + r) y) + (k (s + r) y - k s y)) := by ring
    rw [k3, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))
  have tτ := tot hU.smooth_τ (fun η hη => (dy η hη).1) (fun σ hσ => (dt σ hσ).1)
  have tu := tot hU.smooth_u (fun η hη => (dy η hη).2.1) (fun σ hσ => (dt σ hσ).2.1)
  have tθ := tot hU.smooth_θ (fun η hη => (dy η hη).2.2) (fun σ hσ => (dt σ hσ).2.2)
  set V := c₁ * M * (|y' - y| + r) with hV
  have hV0 : 0 ≤ V := by positivity
  have hρ : |(G.τ s y)⁻¹ - (G.τ (s + r) y')⁻¹| ≤ 1 / m ^ 2 * V := by
    have b1 := (hU.boxG s hs y).1
    have b2 := (hU.boxG (s + r) hsr y').1
    have p1 : 0 < G.τ s y := by linarith
    have p2 : 0 < G.τ (s + r) y' := by linarith
    have e : (G.τ s y)⁻¹ - (G.τ (s + r) y')⁻¹ = (G.τ (s + r) y' - G.τ s y) / (G.τ s y * G.τ (s + r) y') := by field_simp
    rw [e, abs_div, abs_of_pos (mul_pos p1 p2), abs_sub_comm, div_le_iff₀ (mul_pos p1 p2)]
    have h1 : m ^ 2 ≤ G.τ s y * G.τ (s + r) y' := by nlinarith
    calc _ ≤ V := tτ
      _ = 1 / m ^ 2 * V * m ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold stateDist Ref.state
  dsimp only
  calc _ ≤ 1 / m ^ 2 * V + V + V := add_le_add (add_le_add hρ tu) tθ
    _ = _ := by rw [hV]; ring

/-- **An expanding flow changes slowly in time**, and not at all far away. -/
lemma slow_flow (hU : IsExpandingFlow L₀ m B C S U G X) : ∃ K ≥ (1 : ℝ), ∀ s ≥ 0, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x,
    stateDist (U s x) (U (s + r) x) ≤ K * r / (1 + s) ∧ (K * (1 + s) ≤ |x| → U s x = U (s + r) x) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  have hB0 : 0 < B := by linarith
  have hA : 0 ≤ C 0 := by
    obtain ⟨h1, h2, _⟩ := hU.slope 0 le_rfl 0
    have := h1.trans h2
    simpa using this
  obtain ⟨K, hK, hst⟩ := state_change hU
  -- the map `X`
  have hXc : ∀ s ≥ 0, Continuous (X s) := fun s hs => continuous_iff_continuousAt.mpr fun y => (hU.space s hs y).1.continuousAt
  have hXy : ∀ s ≥ 0, ∀ y y', y ≤ y' → m * (y' - y) ≤ X s y' - X s y ∧ X s y' - X s y ≤ B * (y' - y) := by
    intro s hs y y' hyy
    constructor
    · have h1 : MonotoneOn (fun η => X s η - m * η) univ := by
        refine monotoneOn_of_deriv_nonneg convex_univ (by have := hXc s hs; fun_prop) (fun η _ => ?_) (fun η _ => ?_)
        · exact ((hU.space s hs η).1.sub ((hasDerivAt_id η).const_mul m)).differentiableAt.differentiableWithinAt
        · have h2 := ((hU.space s hs η).1.sub ((hasDerivAt_id η).const_mul m)).deriv
          have h3 : deriv (fun η => X s η - m * η) η = G.τ s η - m * 1 := h2
          rw [h3]; linarith [(hU.boxG s hs η).1]
      have := h1 (mem_univ y) (mem_univ y') hyy
      dsimp only at this; linarith
    · have h1 := mvt (g := X s) (g' := G.τ s) (a := y) (b := y') (M := B) (fun η _ => (hU.space s hs η).1) (fun η _ => by
        obtain ⟨b1, b2, _⟩ := hU.boxG s hs η
        rw [abs_of_pos (by linarith)]; exact b2)
      rw [abs_of_nonneg (sub_nonneg.mpr hyy)] at h1
      exact (le_abs_self _).trans h1
  have hXabs : ∀ s ≥ 0, ∀ y y', m * |y' - y| ≤ |X s y' - X s y| ∧ |X s y' - X s y| ≤ B * |y' - y| := by
    intro s hs y y'
    rcases le_total y y' with h | h
    · obtain ⟨h1, h2⟩ := hXy s hs y y' h
      have h3 : 0 ≤ m * (y' - y) := mul_nonneg hm.le (sub_nonneg.mpr h)
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (h3.trans h1)]; exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hXy s hs y' y h
      have h3 : 0 ≤ m * (y - y') := mul_nonneg hm.le (sub_nonneg.mpr h)
      rw [abs_sub_comm, abs_sub_comm (X s y'), abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (h3.trans h1)]; exact ⟨h1, h2⟩
  have hXs : ∀ s ≥ 0, ∀ r ≥ 0, ∀ y, |X (s + r) y - X s y| ≤ B * r := by
    intro s hs r hr y
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s' => X s' y) (f' := fun s' => G.u s' y) (s := Ici (0 : ℝ)) (C := B)
      (fun σ hσ => (hU.space σ hσ y).2) (fun σ hσ => (hU.boxG σ hσ y).2.2.1) (convex_Ici 0) (x := s) (y := s + r) hs (by exact (by linarith : (0 : ℝ) ≤ s + r))
    rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr] at h1
    exact h1
  have hsurj : ∀ s ≥ 0, Function.Surjective (X s) := by
    intro s hs
    refine (hXc s hs).surjective ?_ ?_
    · have h1 : Tendsto (fun y => X s 0 + m * y) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm)
      refine tendsto_atTop_mono' _ ?_ h1
      filter_upwards [eventually_ge_atTop 0] with y hy
      have := (hXy s hs 0 y hy).1; linarith
    · have h1 : Tendsto (fun y => X s 0 + m * y) atBot atBot := tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hm)
      refine tendsto_atBot_mono' _ ?_ h1
      filter_upwards [eventually_le_atBot 0] with y hy
      have := (hXy s hs y 0 hy).1; linarith
  set c₂ : ℝ := B / m + 1 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set K₁ : ℝ := 1 + K * C 0 * c₂ + B * (2 * C 0 + 1 + B / m) with hK₁
  have z1 : 0 ≤ K * C 0 * c₂ := by positivity
  have z2 : 0 ≤ B * (2 * C 0 + 1 + B / m) := by positivity
  refine ⟨K₁, by linarith, ?_⟩
  intro s hs r hr x
  have hsr : 0 ≤ s + r := by linarith [hr.1]
  have h1s : 0 < 1 + s := by linarith
  obtain ⟨y, hy⟩ := hsurj s hs x
  obtain ⟨y', hy'⟩ := hsurj (s + r) hsr x
  have hyy : |y' - y| ≤ B / m * r := by
    have h1 := (hXabs (s + r) hsr y y').1
    have h2 := hXs s hs r hr.1 y
    rw [hy', ← hy, abs_sub_comm (X s y)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
  have e1 : U s x = G.state s y := by rw [hU.state s hs y, hy]
  have e2 : U (s + r) x = G.state (s + r) y' := by rw [hU.state _ hsr y', hy']
  have hsum : |y' - y| + r ≤ c₂ * r := by rw [hc₂]; linarith
  constructor
  · rw [e1, e2]
    refine (hst s r y y' (C 0 / (1 + s)) hs hr.1 (by positivity) (fun σ hσ η _ => ?_)).trans ?_
    · refine (hU.slope σ (hs.trans hσ.1) η).2.1.trans ?_
      exact div_le_div_of_nonneg_left hA h1s (by linarith [hσ.1])
    · have hr0 := hr.1
      calc _ ≤ K * (C 0 / (1 + s)) * (c₂ * r) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (K * C 0 * c₂) * r / (1 + s) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr0) h1s.le
  · intro hx
    have hd := hst s r y y' 0 hs hr.1 le_rfl (fun σ hσ η hη => ?_)
    · rw [mul_zero, zero_mul] at hd
      rw [e1, e2]
      unfold stateDist at hd
      have a1 := abs_nonneg ((G.state s y).ρ - (G.state (s + r) y').ρ)
      have a2 := abs_nonneg ((G.state s y).u - (G.state (s + r) y').u)
      have a3 := abs_nonneg ((G.state s y).θ - (G.state (s + r) y').θ)
      exact State.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith))) (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))
    · have h1 : |x| ≤ B * (s + |y|) := by
        have k1 := (hXabs s hs 0 y).2
        have k2 := hXs 0 le_rfl s hs 0
        rw [zero_add, hU.base, sub_zero] at k2
        rw [sub_zero, hy] at k1
        have k3 : |x| ≤ |x - X s 0| + |X s 0| := by have := abs_add_le (x - X s 0) (X s 0); rwa [sub_add_cancel] at this
        linarith
      have h2 : (2 * C 0 + 1 + B / m) * (1 + s) ≤ s + |y| := by
        have k1 : B * ((2 * C 0 + 1 + B / m) * (1 + s)) ≤ B * (s + |y|) := by
          calc _ = B * (2 * C 0 + 1 + B / m) * (1 + s) := by ring
            _ ≤ K₁ * (1 + s) := mul_le_mul_of_nonneg_right (by linarith) h1s.le
            _ ≤ _ := hx.trans h1
        exact le_of_mul_le_mul_left k1 hB0
      have h3 : |y| - B / m ≤ |η| := by
        have k1 : |η - y| ≤ |y' - y| := abs_sub_left_of_mem_uIcc hη
        have k2 : |y| ≤ |η - y| + |η| := by
          have := abs_sub_abs_le_abs_sub y η
          rw [abs_sub_comm] at this; linarith
        have k3 : B / m * r ≤ B / m := mul_le_of_le_one_right (by positivity) hr.2
        linarith
      have h4 : C 0 * (1 + σ) ≤ |η| := by
        have k1 : C 0 * (1 + σ) ≤ C 0 * (2 * (1 + s)) := mul_le_mul_of_nonneg_left (by linarith [hσ.2, hr.2]) hA
        have k2 : 0 ≤ B / m * s := by positivity
        nlinarith
      exact ((hU.slope σ (hs.trans hσ.1) η).2.2.2 h4).le

end

end GasFollowsEuler.LayerAux
