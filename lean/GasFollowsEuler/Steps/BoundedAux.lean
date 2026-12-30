-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBound

public import GasFollowsEuler.Steps.NormBound

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.Tail

public import GasFollowsEuler.Steps.LinInverse

@[expose] public section

/-!
# Tools for Proposition 4.4 with an arbitrary expanding reference

The bounds as long as the norm is at most `W`, by the continuity argument for the entropy and its production, and the
continuation of a solution up to a given time.
-/

namespace GasFollowsEuler

namespace Bounded

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Shorter intervals -/

theorem isSolution_mono {ε p t₀ : ℝ} {I J : Set ℝ} (hIJ : I ⊆ J) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p t₀ J f f₀) : IsSolution ε p t₀ I f f₀ where
  meas := hf.meas
  nonneg := fun t ht => hf.nonneg t (hIJ ht)
  bounded := fun T hT => hf.bounded T (hIJ hT)
  init := hf.init
  mild := hf.mild.mono fun _ hz t ht => hz t (hIJ ht)

theorem isMassCoord_mono {t₀ x₀ : ℝ} {I J : Set ℝ} (hIJ : I ⊆ J) {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hy : IsMassCoord t₀ x₀ J f y) : IsMassCoord t₀ x₀ I f y where
  base := hy.base
  space := fun t ht => hy.space t (hIJ ht)
  time := hy.time.mono fun _ hx t ht => hx t (hIJ ht)
  cont := hy.cont.mono (prod_mono hIJ subset_rfl)

theorem isRef_mono {c : RefConst} {t₀ T T' : ℝ} (hT : T' ≤ T) {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) : IsRef c t₀ T' F A r := by
  have hs : Icc t₀ T' ⊆ Icc t₀ T := Icc_subset_Icc_right hT
  obtain ⟨g, hg, hg1, hg2⟩ := hF.r_sup
  exact
    { smooth_τ := fun t ht => hF.smooth_τ t (hs ht)
      smooth_u := fun t ht => hF.smooth_u t (hs ht)
      smooth_θ := fun t ht => hF.smooth_θ t (hs ht)
      box_τ := fun t ht => hF.box_τ t (hs ht)
      box_u := fun t ht => hF.box_u t (hs ht)
      box_θ := fun t ht => hF.box_θ t (hs ht)
      mass := fun t ht => hF.mass t (hs ht)
      energy := fun t ht => hF.energy t (hs ht)
      A_meas := hF.A_meas
      A_nonneg := fun t ht => hF.A_nonneg t (hs ht)
      slopes := fun t ht => hF.slopes t (hs ht)
      A_le := fun t ht => hF.A_le t (hs ht)
      A_int := fun t ht => hF.A_int t (hs ht)
      r_meas := hF.r_meas
      r_lower := fun t ht => hF.r_lower t (hs ht)
      r₀_le := fun t ht => hF.r₀_le t (hs ht)
      r_le := fun t ht => hF.r_le t (hs ht)
      r_int₁ := fun t ht => hF.r_int₁ t (hs ht)
      r_sup := ⟨g, hg, fun t ht => hg1 t (hs ht), (lintegral_mono_set hs).trans hg2⟩
      r_int := fun l hl => (lintegral_mono_set hs).trans (hF.r_int l hl) }

/-! ### Integrals over time intervals -/

theorem lintegral_Icc_split (g : ℝ → ℝ≥0∞) (s q t : ℝ) :
    ∫⁻ r in Icc s t, g r ≤ (∫⁻ r in Icc s q, g r) + ∫⁻ r in Icc q t, g r := by
  refine (lintegral_mono_set ?_).trans (lintegral_union_le _ _ _)
  intro r hr
  rcases le_total r q with h | h
  · exact Or.inl ⟨hr.1, h⟩
  · exact Or.inr ⟨h, hr.2⟩

theorem lintegral_Icc_mono (g : ℝ → ℝ≥0∞) {s t s' t' : ℝ} (hs : s' ≤ s) (ht : t ≤ t') :
    ∫⁻ r in Icc s t, g r ≤ ∫⁻ r in Icc s' t', g r :=
  lintegral_mono_set (Icc_subset_Icc hs ht)

/-- An integral is finite on a bounded interval, if it is bounded on all intervals of the length one. -/
theorem lintegral_Icc_ne_top {g : ℝ → ℝ≥0∞} {t₀ T : ℝ} (hT : t₀ ≤ T) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (h : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ s + 1 → t ≤ T → ∫⁻ r in Icc s t, g r ≤ D) :
    ∫⁻ r in Icc t₀ T, g r ≠ ⊤ := by
  have key : ∀ N : ℕ, ∫⁻ r in Icc t₀ (min (t₀ + N) T), g r ≤ ((N : ℝ≥0∞) + 1) * D := by
    intro N
    induction N with
    | zero =>
      have := h t₀ (min (t₀ + ((0 : ℕ) : ℝ)) T) le_rfl (le_min (by simp) hT)
        ((min_le_left _ _).trans (by simp)) (min_le_right _ _)
      simpa using this
    | succ N ih =>
      have hN : (0 : ℝ) ≤ N := by positivity
      refine (lintegral_Icc_split g t₀ (min (t₀ + N) T) _).trans ?_
      have h2 := h (min (t₀ + (N : ℝ)) T) (min (t₀ + ((N + 1 : ℕ) : ℝ)) T) (le_min (by linarith) hT)
        (min_le_min_right _ (by push_cast; linarith))
        (by
          rcases le_total (t₀ + (N : ℝ)) T with h1 | h1
          · rw [min_eq_left h1]
            exact (min_le_left _ _).trans (by push_cast; linarith)
          · rw [min_eq_right h1]
            exact (min_le_right _ _).trans (by linarith)) (min_le_right _ _)
      calc _ ≤ ((N : ℝ≥0∞) + 1) * D + D := add_le_add ih h2
        _ = _ := by push_cast; ring
  obtain ⟨N, hN⟩ := exists_nat_ge (T - t₀)
  have h1 := key N
  rw [min_eq_right (by linarith : T ≤ t₀ + N)] at h1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hD) h1

/-- An integral that is finite is small on short intervals. -/
theorem lintegral_Icc_small {g : ℝ → ℝ≥0∞} {t₀ T : ℝ} (h : ∫⁻ r in Icc t₀ T, g r ≠ ⊤) :
    ∃ η > (0 : ℝ), ∀ s t, t₀ ≤ s → t ≤ T → t - s ≤ η → ∫⁻ r in Icc s t, g r ≤ 1 := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt h (one_ne_zero (α := ℝ≥0∞))
  obtain ⟨η, hη, hηδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  refine ⟨η, by exact_mod_cast hη, fun s t hs ht hst => ?_⟩
  have hsub : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs ht
  have h1 := hsmall (Icc s t) (by
    refine lt_of_le_of_lt ((Measure.restrict_apply_le _ _).trans ?_) hηδ
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_le_ofReal hst).trans (by simp))
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub] at h1
  exact h1.le

/-- Intervals of one length side by side have at most the integral over the whole interval. -/
theorem sum_lintegral_le {g : ℝ → ℝ≥0∞} {t₀ T T₁ : ℝ} (hT₁ : 0 < T₁) (J : Finset ℕ) (j : ℕ) :
    ∑ k ∈ J, ∫⁻ r in Icc (t₀ + (k + j) * T₁) (t₀ + (k + j + 1) * T₁) ∩ Icc t₀ T, g r ≤ ∫⁻ r in Icc t₀ T, g r := by
  rw [← lintegral_biUnion_finset₀ (t := fun k : ℕ => Icc (t₀ + ((k : ℝ) + j) * T₁) (t₀ + (k + j + 1) * T₁) ∩ Icc t₀ T)]
  · refine lintegral_mono_set ?_
    exact iUnion₂_subset fun k _ => inter_subset_right
  · have key : ∀ k l : ℕ, k < l → volume ((Icc (t₀ + ((k : ℝ) + j) * T₁) (t₀ + (k + j + 1) * T₁) ∩ Icc t₀ T) ∩
        (Icc (t₀ + ((l : ℝ) + j) * T₁) (t₀ + (l + j + 1) * T₁) ∩ Icc t₀ T)) = 0 := by
      intro k l hkl
      refine measure_mono_null (t := {t₀ + ((l : ℝ) + j) * T₁}) ?_ (by simp)
      rintro r ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
      have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
      have : ((k : ℝ) + j + 1) * T₁ ≤ (l + j) * T₁ :=
        mul_le_mul_of_nonneg_right (by linarith) hT₁.le
      exact le_antisymm (by linarith [h1.2]) h2.1
    intro k _ l _ hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact key k l h
    · change volume _ = 0
      rw [inter_comm]
      exact key l k h
  · intro k _
    exact (measurableSet_Icc.inter measurableSet_Icc).nullMeasurableSet

/-- The number of the intervals `[t₀ + k T₁, t₀ + (k + 2) T₁]` with an integral of at least `ε` is bounded. -/
theorem card_mul_le {g : ℝ → ℝ≥0∞} {t₀ T T₁ : ℝ} (hT₁ : 0 < T₁) (J : Finset ℕ) {ε : ℝ≥0∞}
    (hJ : ∀ k ∈ J, ε ≤ ∫⁻ r in Icc (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁)), g r) :
    J.card * ε ≤ 2 * ∫⁻ r in Icc t₀ T, g r := by
  have h1 : ∀ k ∈ J, ε ≤ (∫⁻ r in Icc (t₀ + ((k : ℝ) + (0 : ℕ)) * T₁) (t₀ + (k + (0 : ℕ) + 1) * T₁) ∩ Icc t₀ T, g r) +
      ∫⁻ r in Icc (t₀ + ((k : ℝ) + (1 : ℕ)) * T₁) (t₀ + (k + (1 : ℕ) + 1) * T₁) ∩ Icc t₀ T, g r := by
    intro k hk
    refine (hJ k hk).trans ((lintegral_mono_set ?_).trans (lintegral_union_le _ _ _))
    rintro r ⟨hr1, hr2⟩
    have hr3 := hr2.trans (min_le_left _ _)
    have hr4 := hr2.trans (min_le_right _ _)
    have hk0 : 0 ≤ (k : ℝ) * T₁ := by positivity
    rcases le_total r (t₀ + (k + 1) * T₁) with h | h
    · refine Or.inl ⟨⟨?_, ?_⟩, ⟨by linarith, hr3⟩⟩ <;> push_cast <;> linarith
    · refine Or.inr ⟨⟨?_, ?_⟩, ⟨by linarith, hr3⟩⟩ <;> push_cast <;> linarith
  calc (J.card : ℝ≥0∞) * ε = ∑ _k ∈ J, ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h1
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, two_mul]
      exact add_le_add (sum_lintegral_le hT₁ J 0) (sum_lintegral_le hT₁ J 1)

/-! ### The continuity argument -/

/-- The continuity argument for the entropy `E` and the production `D`, without the equation: if weak bounds on `[t₀, T']`
imply strong bounds there, the entropy grows slowly, and the production is small on short intervals, then the strong
bounds hold on the whole interval. -/
theorem bootstrap {t₀ T h₁ a κ C η : ℝ} (hT : t₀ ≤ T) (hh₁ : 0 ≤ h₁) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hη : 0 < η)
    {E : ℝ → ℝ≥0∞} {D : ℝ → ℝ → ℝ≥0∞} (hE₀ : E t₀ ≤ ENNReal.ofReal h₁)
    (hgrow : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ s + 1 → t ≤ T → E t ≤ E s + ENNReal.ofReal (C * (t - s)) * (1 + E s))
    (hshort : ∀ s t, t₀ ≤ s → t ≤ T → t - s ≤ η → D s t ≤ 1)
    (hsplit : ∀ s q t, D s t ≤ D s q + D q t)
    (himp : ∀ T' ∈ Icc t₀ T, (∀ t ∈ Icc t₀ T', E t ≤ ENNReal.ofReal (2 * h₁ + 2)) →
      (∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → D s t ≤ ENNReal.ofReal (a + 1 + κ * (t - s))) →
        (∀ t ∈ Icc t₀ T', E t ≤ ENNReal.ofReal (2 * h₁ + 1)) ∧
          ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → D s t ≤ ENNReal.ofReal (a + κ * (t - s))) :
    (∀ t ∈ Icc t₀ T, E t ≤ ENNReal.ofReal (2 * h₁ + 1)) ∧
      ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → D s t ≤ ENNReal.ofReal (a + κ * (t - s)) := by
  obtain ⟨ζ, hζ, hζη, hζ1, hζC⟩ : ∃ ζ > (0 : ℝ), ζ ≤ η ∧ ζ ≤ 1 ∧ C * ζ * (2 * h₁ + 2) ≤ 1 := by
    have hK : 0 < C * (2 * h₁ + 2) + 1 := by positivity
    refine ⟨min (min η 1) (C * (2 * h₁ + 2) + 1)⁻¹, by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min η 1) (C * (2 * h₁ + 2) + 1)⁻¹ ≤ (C * (2 * h₁ + 2) + 1)⁻¹ := min_le_right _ _
    calc C * min (min η 1) (C * (2 * h₁ + 2) + 1)⁻¹ * (2 * h₁ + 2)
        ≤ C * (C * (2 * h₁ + 2) + 1)⁻¹ * (2 * h₁ + 2) := by gcongr
      _ = (C * (2 * h₁ + 2)) / (C * (2 * h₁ + 2) + 1) := by field_simp
      _ ≤ 1 := by rw [div_le_one hK]; linarith
  have key : ∀ N : ℕ, (∀ t ∈ Icc t₀ (min (t₀ + N * ζ) T), E t ≤ ENNReal.ofReal (2 * h₁ + 1)) ∧
      ∀ s t, t₀ ≤ s → s ≤ t → t ≤ min (t₀ + N * ζ) T → D s t ≤ ENNReal.ofReal (a + κ * (t - s)) := by
    intro N
    induction N with
    | zero =>
      have h0 : min (t₀ + ((0 : ℕ) : ℝ) * ζ) T = t₀ := by simp [hT]
      rw [h0]
      refine himp t₀ ⟨le_rfl, hT⟩ ?_ ?_
      · intro t ht
        rw [le_antisymm ht.2 ht.1]
        exact hE₀.trans (ENNReal.ofReal_le_ofReal (by linarith))
      · intro s t hs hst ht
        refine (hshort s t hs (ht.trans hT) (by linarith)).trans ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ κ * (t - s) := mul_nonneg hκ (by linarith)
        linarith
    | succ N ih =>
      obtain ⟨ih1, ih2⟩ := ih
      set T₂ := min (t₀ + ((N + 1 : ℕ) : ℝ) * ζ) T with hT₂
      set T₃ := min (t₀ + (N : ℝ) * ζ) T with hT₃
      have hN0 : 0 ≤ (N : ℝ) * ζ := by positivity
      have hT₃0 : t₀ ≤ T₃ := le_min (by linarith) hT
      have hT₃T : T₃ ≤ T := min_le_right _ _
      have hT₂T : T₂ ≤ T := min_le_right _ _
      have hsucc : t₀ + ((N + 1 : ℕ) : ℝ) * ζ = t₀ + N * ζ + ζ := by push_cast; ring
      have hT₂₃ : T₂ ≤ T₃ + ζ := by
        rw [hT₂, hT₃, hsucc]
        rcases le_total (t₀ + (N : ℝ) * ζ) T with h1 | h1
        · rw [min_eq_left h1]; exact min_le_left _ _
        · rw [min_eq_right h1]; exact (min_le_right _ _).trans (by linarith)
      have hT₃₂ : T₃ ≤ T₂ := min_le_min_right _ (by rw [hsucc]; linarith)
      refine himp T₂ ⟨hT₃0.trans hT₃₂, hT₂T⟩ ?_ ?_
      · intro t ht
        rcases le_total t T₃ with h | h
        · exact (ih1 t ⟨ht.1, h⟩).trans (ENNReal.ofReal_le_ofReal (by linarith))
        · have hE := ih1 T₃ ⟨hT₃0, le_rfl⟩
          have h1 := hgrow T₃ t hT₃0 h (by linarith [ht.2]) (ht.2.trans hT₂T)
          have h2 : (1 : ℝ≥0∞) + E T₃ ≤ ENNReal.ofReal (2 * h₁ + 2) := by
            calc (1 : ℝ≥0∞) + E T₃ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * h₁ + 1) := by
                  rw [ENNReal.ofReal_one]; gcongr
              _ = ENNReal.ofReal (2 * h₁ + 2) := by
                  rw [← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
          have h3 : C * (t - T₃) * (2 * h₁ + 2) ≤ 1 := by
            refine le_trans ?_ hζC
            have : t - T₃ ≤ ζ := by linarith [ht.2]
            gcongr
          calc E t ≤ E T₃ + ENNReal.ofReal (C * (t - T₃)) * (1 + E T₃) := h1
            _ ≤ ENNReal.ofReal (2 * h₁ + 1) + ENNReal.ofReal (C * (t - T₃)) * ENNReal.ofReal (2 * h₁ + 2) := by gcongr
            _ = ENNReal.ofReal (2 * h₁ + 1 + C * (t - T₃) * (2 * h₁ + 2)) := by
                have h4 : 0 ≤ C * (t - T₃) := mul_nonneg hC (by linarith)
                rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_add (by linarith) (by positivity)]
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
      · intro s t hs hst ht
        have hκst : 0 ≤ κ * (t - s) := mul_nonneg hκ (by linarith)
        have h1e : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        rcases le_total t T₃ with h | h
        · exact (ih2 s t hs hst h).trans (ENNReal.ofReal_le_ofReal (by linarith))
        rcases le_total T₃ s with h' | h'
        · refine (hshort s t hs (ht.trans hT₂T) (by linarith)).trans ?_
          rw [h1e]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · have h5 : 0 ≤ κ * (T₃ - s) := mul_nonneg hκ (by linarith)
          have h6 : κ * (T₃ - s) ≤ κ * (t - s) := by gcongr
          calc D s t ≤ D s T₃ + D T₃ t := hsplit _ _ _
            _ ≤ ENNReal.ofReal (a + κ * (T₃ - s)) + ENNReal.ofReal 1 := by
                rw [← h1e]
                exact add_le_add (ih2 s T₃ hs h' le_rfl) (hshort T₃ t hT₃0 (ht.trans hT₂T) (by linarith))
            _ = ENNReal.ofReal (a + κ * (T₃ - s) + 1) := (ENNReal.ofReal_add (by linarith) zero_le_one).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge ((T - t₀) / ζ)
  rw [div_le_iff₀ hζ] at hN
  have h1 := key N
  rwa [min_eq_right (by linarith : T ≤ t₀ + N * ζ)] at h1

/-! ### The states of the reference in the gas -/

/-- The states of the reference at the mass coordinate of the gas, continued as constants outside of the time interval. -/
noncomputable def trackState (F : Ref) (y : ℝ → ℝ → ℝ) (t₀ T t x : ℝ) : State :=
  F.state (max t₀ (min t T)) (y (max t₀ (min t T)) x)

theorem trackState_eq {F : Ref} {y : ℝ → ℝ → ℝ} {t₀ T t x : ℝ} (ht : t ∈ Icc t₀ T) :
    trackState F y t₀ T t x = F.state t (y t x) := by
  simp only [trackState, min_eq_left ht.2, max_eq_right ht.1]

theorem measurable_trackState {c : RefConst} {t₀ T : ℝ} (hT : t₀ ≤ T) {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) {y : ℝ → ℝ → ℝ} (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ)) :
    Measurable (fun q : ℝ × Phase => (trackState F y t₀ T q.1 q.2.1).gas q.2.2) := by
  have hσm : ∀ t, max t₀ (min t T) ∈ Icc t₀ T := fun t => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hψ : Continuous fun q : ℝ × Phase => (max t₀ (min q.1 T), y (max t₀ (min q.1 T)) q.2.1) := by
    refine Continuous.prodMk (by fun_prop) ?_
    exact hy.comp_continuous (f := fun q : ℝ × Phase => (max t₀ (min q.1 T), q.2.1)) (by fun_prop)
      (fun q => ⟨hσm _, mem_univ _⟩)
  have comp : ∀ k : ℝ → ℝ → ℝ, (∀ t ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 2 (Function.uncurry k) (t, y')) →
      Measurable fun q : ℝ × Phase => k (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1) := fun k hk =>
    (continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (g := Function.uncurry k) (hk _ (hσm _) _).continuousAt hψ.continuousAt).measurable
  have h1 := comp F.τ hF.smooth_τ
  have h2 := comp F.u hF.smooth_u
  have h3 := comp F.θ hF.smooth_θ
  change Measurable fun q : ℝ × Phase =>
    (F.τ (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1))⁻¹ *
      (2 * Real.pi * F.θ (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-‖q.2.2 - F.u (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1) • e1‖ ^ 2 /
        (2 * F.θ (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1)))
  fun_prop

theorem relEnt_le_weightedEnt {c : RefConst} (hc : c.Good) {t₀ T t : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (ht : t ∈ Icc t₀ T) :
    relEnt (f t) (fun z => (trackState F y t₀ T t z.1).gas z.2) ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := by
  have hm := hc.m_pos
  unfold relEnt weightedEnt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  beta_reduce
  rw [trackState_eq ht, ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (relDensity (f t z) (refGas F y t z)) ≤ _
  set k := relDensity (f t z) (refGas F y t z)
  rcases le_total k 0 with hk | hk
  · rw [ENNReal.ofReal_of_nonpos hk]
    exact bot_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hF.box_θ t ht (y t z.1)).1
    calc k = c.m⁻¹ * (c.m * k) := by field_simp
      _ ≤ c.m⁻¹ * (F.θ t (y t z.1) * k) := by gcongr

theorem entropyHyp_of_bounds {c : RefConst} (hc : c.Good) {t₀ T T' e H₁ κ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) {y : ℝ → ℝ → ℝ} (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ))
    {f : ℝ → Phase → ℝ} (hT' : T' ∈ Icc t₀ T) (he : c.m⁻¹ * e ≤ H₁)
    (hE : ∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal e)
    (hD : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → totalProd f s t ≤ ENNReal.ofReal (H₁ + κ * (t - s))) :
    EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₀ T' f (trackState F y t₀ T) := by
  have hs : Icc t₀ T' ⊆ Icc t₀ T := Icc_subset_Icc_right hT'.2
  have hm := hc.m_pos
  refine ⟨measurable_trackState (hT'.1.trans hT'.2) hF hy, ?_, ?_, hD⟩
  · intro t ht x
    rw [trackState_eq (hs ht)]
    obtain ⟨h1, h2⟩ := hF.box_τ t (hs ht) (y t x)
    obtain ⟨h3, h4⟩ := hF.box_θ t (hs ht) (y t x)
    exact ⟨(min_le_right _ _).trans (inv_anti₀ (hm.trans_le h1) h2), (inv_anti₀ hm h1).trans (le_max_right _ _),
      (hF.box_u t (hs ht) (y t x)).trans (le_max_left _ _), (min_le_left _ _).trans h3, h4.trans (le_max_left _ _)⟩
  · intro t ht
    calc relEnt (f t) (fun z => (trackState F y t₀ T t z.1).gas z.2)
        ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := relEnt_le_weightedEnt hc hF y f (hs ht)
      _ ≤ ENNReal.ofReal c.m⁻¹ * ENNReal.ofReal e := by gcongr; exact hE t ht
      _ = ENNReal.ofReal (c.m⁻¹ * e) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal he

/-! ### Small lemmas -/

theorem two_lt_growthExp {p : ℝ} (hp : 6 < p) : 2 < growthExp (min p 13) := by
  have h : 6 < min p 13 := lt_min hp (by norm_num)
  exact lt_min (by norm_num) (by linarith)

theorem phaseNorm_mono_exp {q q' : ℝ} (hq : q' ≤ q) (g : Phase → ℝ) : phaseNorm q' g ≤ phaseNorm q g := by
  refine essSup_mono_ae (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
  have h1 := one_le_ang z.2
  gcongr

theorem tailSplit_weaken {p q q' W W' γ t₀ T : ℝ} {f : ℝ → Phase → ℝ} (hq : q' ≤ q) (hW : W ≤ W')
    (h : TailSplit p q W γ t₀ T f) : TailSplit p q' W' γ t₀ T f := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hpos, h⟩ := h
  refine ⟨f₁, f₂, hf₁, hf₂, hpos, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h t ht
  exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    (phaseNorm_mono_exp hq _).trans (h3.trans (ENNReal.ofReal_le_ofReal hW))⟩

/-- The last term in the bound for the production. -/
theorem rest_le {C h₁ s t : ℝ} (hC : 0 ≤ C) (hh₁ : 0 ≤ h₁) (hs : 0 < s) (hst : s ≤ t) {E : ℝ → ℝ≥0∞}
    (hE : ∀ q ∈ Icc s t, E q ≤ ENNReal.ofReal (2 * h₁ + 1)) :
    ENNReal.ofReal C * ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + E q) ≤
      ENNReal.ofReal (C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) * (t - s)) := by
  have h1 : ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + E q) ≤
      ∫⁻ _q in Icc s t, ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (2 * h₁ + 2) := by
    refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
    have h2 : (1 : ℝ≥0∞) + E q ≤ ENNReal.ofReal (2 * h₁ + 2) := by
      calc (1 : ℝ≥0∞) + E q ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * h₁ + 1) := by
            rw [ENNReal.ofReal_one]; gcongr; exact hE q hq
        _ = ENNReal.ofReal (2 * h₁ + 2) := by
            rw [← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
    have h3 : q ^ (-(1 / 2) : ℝ) ≤ s ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hs hq.1 (by norm_num)
    gcongr
  have h4 : 0 ≤ s ^ (-(1 / 2) : ℝ) := by positivity
  calc _ ≤ ENNReal.ofReal C * ∫⁻ _q in Icc s t, ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (2 * h₁ + 2) := by
        gcongr
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hC]
        congr 1; ring

/-- All conditions on the first time hold for late times. -/
theorem exists_late {α : ℝ} (hα : 0 < α) (C C' κ δ T₁ ts : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ t' ≥ (1 : ℝ), ts ≤ t' ∧ ∀ t₀ ≥ t', C * t₀ ^ (-α) ≤ 1 ∧ C' * t₀ ^ (-(1 / 2) : ℝ) ≤ κ ∧
      C' * t₀ ^ (-(1 / 2) : ℝ) * (2 * T₁) ≤ δ / 2 := by
  have h1 : Tendsto (fun t : ℝ => C * t ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  have h2 : Tendsto (fun t : ℝ => C' * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C'
  have h3 : Tendsto (fun t : ℝ => C' * t ^ (-(1 / 2) : ℝ) * (2 * T₁)) atTop (𝓝 0) := by
    simpa using h2.mul_const (2 * T₁)
  have h := (h1.eventually_le_const zero_lt_one).and
    ((h2.eventually_le_const hκ).and (h3.eventually_le_const (half_pos hδ)))
  obtain ⟨t', ht'⟩ := eventually_atTop.1 h
  exact ⟨max t' (max 1 ts), (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    fun t₀ ht₀ => ht' t₀ ((le_max_left _ _).trans ht₀)⟩

/-! ### The bounds as long as the norm is at most `W` -/

/-- As long as the norm is at most `W = C₄ Ψ`, it is at most `Ψ`, and the entropy and its production are bounded by numbers
that depend only on the entropy at the beginning. -/
theorem apriori (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ l₁ > (1 : ℝ), ∀ c : RefConst, c.Good → c.l₀ ≤ l₁ → ∀ h₁ ≥ (0 : ℝ), ∀ P ≥ (1 : ℝ), ∀ C₄ ≥ (1 : ℝ),
      ∃ Ψ ≥ P, ∃ (χ₁ χ₄ : Vec3 → ℝ) (β C ts : ℝ), 1 ≤ ts ∧
        ∀ (t₀ T x₀ : ℝ) (F : Ref) (r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
          ts ≤ t₀ → t₀ ≤ T → IsRef c t₀ T F F.a r → IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
          (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ)) → IsMassCoord t₀ x₀ (Icc t₀ T) f y →
          weightedEnt F y f t₀ ≤ ENNReal.ofReal h₁ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
            (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal Ψ) ∧
            (∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 1)) ∧
            corrProd F χ₁ χ₄ β t₀ y f t₀ T ≤ ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) ∧
            ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₀ y f s t +
              ENNReal.ofReal (C * s ^ (-(1 / 2) : ℝ) * (t - s)) := by
  obtain ⟨l₁, hl₁, hEB⟩ := entropy_bound H hp
  refine ⟨l₁, hl₁, fun c hc hcl h₁ hh₁ P hP C₄ hC₄ => ?_⟩
  obtain ⟨χ₁, χ₄, hχ₁, hχ₄⟩ := exists_linSolutions H (two_lt_growthExp hp)
  have hm := hc.m_pos
  -- the numbers
  set a : ℝ := 2 * ((2 * h₁ + 1) * (2 / c.m)) with ha
  have ha0 : 0 ≤ a := by positivity
  set H₁ : ℝ := a + 1 + c.m⁻¹ * (2 * h₁ + 2) with hH₁
  have hH₁a : a + 1 ≤ H₁ := by
    have : 0 ≤ c.m⁻¹ * (2 * h₁ + 2) := by positivity
    linarith
  obtain ⟨κ, hκ, δ, hδ, T₁, hT₁, Γ, hΓ, hNB⟩ := norm_bound H (m := min c.m c.B⁻¹) (B := max c.B c.m⁻¹) (H₁ := H₁) hp
    (lt_min hm (inv_pos.2 (zero_lt_one.trans_le hc.one_le_B))) (hc.one_le_B.trans (le_max_left _ _)) (by linarith)
  set n : ℕ := ⌊4 * a / δ⌋₊ with hn
  set Ψ : ℝ := Γ ^ (n + 2) * (P + 1) with hΨ
  have hPΨ : P ≤ Ψ := by
    have : 1 ≤ Γ ^ (n + 2) := one_le_pow₀ hΓ
    calc P ≤ 1 * (P + 1) := by linarith
      _ ≤ _ := by rw [hΨ]; gcongr
  have hW : 1 ≤ C₄ * Ψ := one_le_mul_of_one_le_of_one_le hC₄ (hP.trans hPΨ)
  obtain ⟨γ, hγ, Ct, hCt, hTS⟩ := tail_split H (q := max p 13) hp (le_max_left _ _) hW hT₁
  obtain ⟨C, hC, ts, hts, α, hα, β, hβ, hEB⟩ := hEB c hc hcl χ₁ χ₄ hχ₁ hχ₄ (max (C₄ * Ψ) Ct)
    (hW.trans (le_max_left _ _)) γ hγ
  obtain ⟨Cc, hCc, hcrude⟩ := entropy_crude hc hp hW
  obtain ⟨t', ht'1, ht'ts, hlate⟩ := exists_late hα.1 C (C * (2 * h₁ + 2)) κ δ T₁ ts hκ.1 hδ.1
  refine ⟨Ψ, hPΨ, χ₁, χ₄, β, C * (2 * h₁ + 2), t', ht'1, ?_⟩
  intro t₀ T x₀ F r f f₀ y ht₀ hT hF hf hfn hy hE₀ hf₀
  obtain ⟨hl1, hl2, hl3⟩ := hlate t₀ ht₀
  have ht₀1 : 1 ≤ t₀ := ht'1.trans ht₀
  have hE₀' : weightedEnt F y f t₀ < ⊤ := hE₀.trans_lt ENNReal.ofReal_lt_top
  have hCpos : 0 ≤ C * t₀ ^ (-α) := by positivity
  -- the consequences of the hypothesis on the entropy
  have hcons : ∀ T' ∈ Icc t₀ T, (∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 2)) →
      (∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → totalProd f s t ≤ ENNReal.ofReal (a + 1 + κ * (t - s))) →
        EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₀ T' f (trackState F y t₀ T) ∧
        (∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 1)) ∧
        corrProd F χ₁ χ₄ β t₀ y f t₀ T' ≤ ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) ∧
        ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₀ y f s t +
          ENNReal.ofReal (C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) * (t - s)) := by
    intro T' hT' hE hD
    have hs : Icc t₀ T' ⊆ Icc t₀ T := Icc_subset_Icc_right hT'.2
    have hyp : EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₀ T' f (trackState F y t₀ T) := by
      refine entropyHyp_of_bounds hc hF hy.cont hT' (by linarith) hE fun s t h1 h2 h3 => (hD s t h1 h2 h3).trans ?_
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hf' := isSolution_mono hs hf
    have hfn' : ∀ t ∈ Icc t₀ T', phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ) := fun t ht => hfn t (hs ht)
    have hloss := (hNB t₀ T' f f₀ _ hT'.1 hf' hyp).1
    have htail := tailSplit_weaken (le_max_right p 13) (le_max_right (C₄ * Ψ) Ct) (hTS t₀ T' f f₀ hT'.1 hf' hfn' hloss)
    obtain ⟨hb1, hb2⟩ := hEB t₀ T' x₀ F r f f₀ y (ht'ts.trans ht₀) hT'.1 (isRef_mono hT'.2 hF) hf'
      (fun t ht => (hfn' t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) htail
      (isMassCoord_mono hs hy) hE₀'
    have hsum : ENNReal.ofReal (1 + C * t₀ ^ (-α)) * weightedEnt F y f t₀ + ENNReal.ofReal (C * t₀ ^ (-α)) ≤
        ENNReal.ofReal (2 * h₁ + 1) := by
      calc _ ≤ ENNReal.ofReal (1 + C * t₀ ^ (-α)) * ENNReal.ofReal h₁ + ENNReal.ofReal (C * t₀ ^ (-α)) := by gcongr
        _ = ENNReal.ofReal ((1 + C * t₀ ^ (-α)) * h₁ + C * t₀ ^ (-α)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hCpos]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith
    have hE1 : ∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 1) := fun t ht =>
      (le_self_add.trans (hb1 t ht)).trans hsum
    refine ⟨hyp, hE1, ?_, ?_⟩
    · have h1 := (le_add_self.trans (hb1 T' ⟨hT'.1, le_rfl⟩)).trans hsum
      have h2 : ENNReal.ofReal (2 / c.m) * ENNReal.ofReal (c.m / 2) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1; field_simp
      calc corrProd F χ₁ χ₄ β t₀ y f t₀ T'
          = ENNReal.ofReal (2 / c.m) * (ENNReal.ofReal (c.m / 2) * corrProd F χ₁ χ₄ β t₀ y f t₀ T') := by
            rw [← mul_assoc, h2, one_mul]
        _ ≤ ENNReal.ofReal (2 / c.m) * ENNReal.ofReal (2 * h₁ + 1) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    · intro s t h1 h2 h3
      refine (hb2 s t h1 h2 h3).trans ?_
      gcongr
      exact rest_le (by linarith) hh₁ (by linarith) h2 fun q hq => hE1 q ⟨h1.trans hq.1, hq.2.trans h3⟩
  -- the continuity argument
  obtain ⟨⟨A₀, hA₀⟩, hgrow⟩ := hcrude t₀ T x₀ F F.a r f f₀ y ht₀1 hT hF hf hfn hy hE₀'
  have hfin : totalProd f t₀ T ≠ ⊤ := by
    refine lintegral_Icc_ne_top hT (D := ENNReal.ofReal Cc *
      (ENNReal.ofReal A₀ + ENNReal.ofReal Cc * (1 + ENNReal.ofReal A₀))) ?_ ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)⟩)
    · intro s t h1 h2 h3 h4
      change totalProd f s t ≤ _
      have h5 := le_add_self.trans (hgrow s t h1 h2 h3 h4)
      have h6 : ENNReal.ofReal Cc * ENNReal.ofReal Cc⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
      have h7 := hA₀ s ⟨h1, h2.trans h4⟩
      have h8 : Cc * (t - s) ≤ Cc := by nlinarith
      calc totalProd f s t = ENNReal.ofReal Cc * (ENNReal.ofReal Cc⁻¹ * totalProd f s t) := by
            rw [← mul_assoc, h6, one_mul]
        _ ≤ ENNReal.ofReal Cc * (weightedEnt F y f s + ENNReal.ofReal (Cc * (t - s)) * (1 + weightedEnt F y f s)) := by
            gcongr
        _ ≤ _ := by gcongr
  obtain ⟨η, hη, hshort⟩ := lintegral_Icc_small hfin
  have hstrong := bootstrap (a := a) (κ := κ) (C := Cc) hT hh₁ ha0 hκ.1.le (by linarith) hη
    (E := fun t => weightedEnt F y f t) (D := fun s t => totalProd f s t) hE₀
    (fun s t h1 h2 h3 h4 => le_self_add.trans (hgrow s t h1 h2 h3 h4)) hshort
    (fun s q t => lintegral_Icc_split _ s q t) (by
      intro T' hT' hE hD
      obtain ⟨-, h1, h2, h3⟩ := hcons T' hT' hE hD
      refine ⟨h1, fun s t hs hst ht => (h3 s t hs hst ht).trans ?_⟩
      have h4 : corrProd F χ₁ χ₄ β t₀ y f s t ≤ ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) :=
        (lintegral_Icc_mono _ hs ht).trans h2
      have h5 : C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) * (t - s) ≤ κ * (t - s) := by
        have h6 : s ^ (-(1 / 2) : ℝ) ≤ t₀ ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hs (by norm_num)
        have h7 : C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) ≤ C * (2 * h₁ + 2) * t₀ ^ (-(1 / 2) : ℝ) := by gcongr
        exact mul_le_mul_of_nonneg_right (h7.trans hl2) (by linarith)
      have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      have h9 : 0 ≤ κ * (t - s) := mul_nonneg hκ.1.le (by linarith)
      calc _ ≤ 2 * ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) + ENNReal.ofReal (κ * (t - s)) := by gcongr
        _ = _ := by rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ha0 h9])
  obtain ⟨hE, hD⟩ := hstrong
  obtain ⟨hyp, -, hcorr, hprod⟩ := hcons T ⟨hT, le_rfl⟩
    (fun t ht => (hE t ht).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (fun s t h1 h2 h3 => (hD s t h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  refine ⟨?_, hE, hcorr, hprod⟩
  -- the number of the time intervals with a large production
  have hT₁0 : 0 < T₁ := by linarith
  classical
  let J : Finset ℕ := (Finset.range (⌊(T - t₀) / T₁⌋₊ + 1)).filter fun k =>
    ENNReal.ofReal δ < totalProd f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁))
  have hJcard : J.card ≤ n := by
    have h1 := card_mul_le (g := fun r => ∫⁻ x : ℝ,
      entProdCorr (F.θ r (y r x)) (corr F χ₁ χ₄ β t₀ r (y r x)) (fun v => f r (x, v))) (t₀ := t₀) (T := T) hT₁0 J
      (ε := ENNReal.ofReal (δ / 4)) (by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        have hk0 : 0 ≤ (k : ℝ) * T₁ := by positivity
        have hkT : t₀ + k * T₁ ≤ T := by
          have h3 : k ≤ ⌊(T - t₀) / T₁⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1)
          have h4 : (k : ℝ) ≤ (T - t₀) / T₁ :=
            (Nat.le_floor_iff (div_nonneg (by linarith) hT₁0.le)).1 h3
          rw [le_div_iff₀ hT₁0] at h4
          linarith
        have hkm : t₀ + k * T₁ ≤ min T (t₀ + (k + 2) * T₁) := le_min hkT (by nlinarith)
        have h5 := hprod (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁)) (by linarith) hkm (min_le_left _ _)
        have h6 : C * (2 * h₁ + 2) * (t₀ + k * T₁) ^ (-(1 / 2) : ℝ) *
            (min T (t₀ + (k + 2) * T₁) - (t₀ + k * T₁)) ≤ δ / 2 := by
          refine le_trans ?_ hl3
          have h7 : (t₀ + k * T₁) ^ (-(1 / 2) : ℝ) ≤ t₀ ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
          have h8 : min T (t₀ + (k + 2) * T₁) - (t₀ + k * T₁) ≤ 2 * T₁ := by
            have := min_le_right T (t₀ + ((k : ℝ) + 2) * T₁)
            linarith
          have h9 : 0 ≤ min T (t₀ + (k + 2) * T₁) - (t₀ + k * T₁) := by linarith
          have h10 : 0 ≤ (t₀ + k * T₁) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
          gcongr
        change ENNReal.ofReal (δ / 4) ≤ corrProd F χ₁ χ₄ β t₀ y f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁))
        by_contra hlt
        rw [not_le] at hlt
        refine absurd hk2 (not_lt.2 (h5.trans ?_))
        have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        have hδ0 := hδ.1
        calc _ ≤ 2 * ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) := by gcongr
          _ = ENNReal.ofReal δ := by
            rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring)
    have h2 : (J.card : ℝ≥0∞) * ENNReal.ofReal (δ / 4) ≤ ENNReal.ofReal a := by
      refine h1.trans ?_
      have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      calc _ ≤ 2 * ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) := by gcongr; exact hcorr
        _ = _ := by rw [h8, ← ENNReal.ofReal_mul (by norm_num)]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff ha0] at h2
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ.1]
    linarith
  refine (hNB t₀ T f f₀ _ hT hf hyp).2 n J hJcard ?_ P hP hf₀
  intro k hk hkT
  by_contra hlt
  refine hk (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_), not_le.1 hlt⟩)
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hT₁0]
  linarith

/-! ### Continuation up to a given time -/

/-- If the norm of each solution that is at most `W` is even at most `Ψ`, and a solution with a datum of the norm `Ψ` exists
on an interval of a fixed length with a norm of at most `W`, then there is a solution up to the time `T`. -/
theorem exists_upto {p Ψ W τ t₀ T : ℝ} (hp : 6 < p) (hτ : 0 < τ) (hT : t₀ ≤ T) {f₀ : Phase → ℝ} (hm₀ : Measurable f₀)
    (hpos : ∀ z, 0 ≤ f₀ z) (hn₀ : phaseNorm p f₀ ≤ ENNReal.ofReal Ψ)
    (hloc : ∀ (t₁ : ℝ) (g₀ : Phase → ℝ), Measurable g₀ → (∀ z, 0 ≤ g₀ z) → phaseNorm p g₀ ≤ ENNReal.ofReal Ψ →
      ∃ g : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ (t₁ + τ)) g g₀ ∧
        ∀ t ∈ Icc t₁ (t₁ + τ), phaseNorm p (g t) ≤ ENNReal.ofReal W)
    (hap : ∀ T' ∈ Icc t₀ T, ∀ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ T') f f₀ →
      (∀ t ∈ Icc t₀ T', phaseNorm p (f t) ≤ ENNReal.ofReal W) →
        ∀ t ∈ Icc t₀ T', phaseNorm p (f t) ≤ ENNReal.ofReal Ψ) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ T) f f₀ ∧ ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  have key : ∀ N : ℕ, ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ (min T (t₀ + N * τ))) f f₀ ∧
      ∀ t ∈ Icc t₀ (min T (t₀ + N * τ)), phaseNorm p (f t) ≤ ENNReal.ofReal W := by
    intro N
    induction N with
    | zero =>
      obtain ⟨g, hg, hgn⟩ := hloc t₀ f₀ hm₀ hpos hn₀
      have hsub : Icc t₀ (min T (t₀ + ((0 : ℕ) : ℝ) * τ)) ⊆ Icc t₀ (t₀ + τ) :=
        Icc_subset_Icc_right ((min_le_right _ _).trans (by simp [hτ.le]))
      exact ⟨g, isSolution_mono hsub hg, fun t ht => hgn t (hsub ht)⟩
    | succ N ih =>
      obtain ⟨f, hf, hfn⟩ := ih
      set T' := min T (t₀ + N * τ) with hT'
      set T'' := min T (t₀ + ((N + 1 : ℕ) : ℝ) * τ) with hT''
      have hN0 : 0 ≤ (N : ℝ) * τ := by positivity
      have hle : t₀ ≤ T' := le_min hT (by linarith)
      have hsucc : t₀ + ((N + 1 : ℕ) : ℝ) * τ = t₀ + N * τ + τ := by push_cast; ring
      have h1 : T' ≤ T'' := min_le_min_left _ (by rw [hsucc]; linarith)
      have h2 : T'' ≤ T' + τ := by
        rw [hT', hT'', hsucc, ← min_add_add_right]
        exact min_le_min_right _ (by linarith)
      obtain ⟨g, hg, hgn⟩ := hloc T' (f T') (hf.meas.comp measurable_prodMk_left)
        (hf.nonneg _ ⟨hle, le_rfl⟩) (hap _ ⟨hle, min_le_left _ _⟩ f hf hfn _ ⟨hle, le_rfl⟩)
      refine ⟨fun t => if t ≤ T' then f t else g t,
        solution_glue hp hle h1 hf (isSolution_mono (Icc_subset_Icc_right h2) hg), ?_⟩
      intro t ht
      by_cases h : t ≤ T'
      · simpa only [h, ite_true] using hfn t ⟨ht.1, h⟩
      · simpa only [h, ite_false] using hgn t ⟨(not_le.1 h).le, ht.2.trans h2⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((T - t₀) / τ)
  rw [div_le_iff₀ hτ] at hN
  have h := key N
  rwa [min_eq_left (by linarith : T ≤ t₀ + N * τ)] at h

/-- The weighted entropy at the beginning, with the mass coordinate of the datum. -/
theorem weightedEnt_start {t₀ T x₀ : ℝ} (hT : t₀ ≤ T) (F : Ref) {p : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {y : ℝ → ℝ → ℝ} {y₀ : ℝ → ℝ} (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    (h₀ : y₀ x₀ = 0) (hy₀ : ∀ x x', y₀ x' - y₀ x = ∫ q in x..x', dens (fun v => f₀ (q, v))) :
    weightedEnt F y f t₀ =
      ∫⁻ z : Phase, ENNReal.ofReal (F.θ t₀ (y₀ z.1) * relDensity (f₀ z) (F.gas t₀ (y₀ z.1) z.2)) := by
  have hae : ∀ᵐ x : ℝ, dens (fun v => f t₀ (x, v)) = dens (fun v => f₀ (x, v)) := by
    have h := hf.init
    rw [EventuallyEq, Measure.volume_eq_prod] at h
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    exact integral_congr_ae hx
  have hyy : ∀ x, y t₀ x = y₀ x := by
    intro x
    have h1 := hy.space t₀ ⟨le_rfl, hT⟩ x₀ x
    have h2 := hy₀ x₀ x
    rw [hy.base, sub_zero] at h1
    rw [h₀, sub_zero] at h2
    rw [h1, h2]
    exact intervalIntegral.integral_congr_ae (hae.mono fun x hx _ => hx)
  unfold weightedEnt refGas
  refine lintegral_congr_ae ?_
  filter_upwards [hf.init] with z hz
  rw [hz, hyy]

end Bounded

end GasFollowsEuler
