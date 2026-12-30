-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxB

@[expose] public section

/-!
# Diagonal systems with a bounded speed: monotone solutions for all times, also for a short time before zero
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- Data of the system: smooth, with slopes that are zero outside of a bounded interval. -/
structure RData (r₀ s₀ : ℝ → ℝ) (L : ℝ) : Prop where
  smooth_r : ContDiff ℝ (⊤ : ℕ∞) r₀
  smooth_s : ContDiff ℝ (⊤ : ℕ∞) s₀
  flat : ∀ y, L ≤ |y| → deriv r₀ y = 0 ∧ deriv s₀ y = 0

/-- There is a solution for a time interval that is longer than `[0, t]`. -/
def Reach (F : ℝ → ℝ) (r₀ s₀ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ T > t, ∃ r s : ℝ → ℝ → ℝ, RSol F T r s ∧ r 0 = r₀ ∧ s 0 = s₀

/-- A solution on `(-δ, ∞) × ℝ`. -/
structure GSol (F : ℝ → ℝ) (δ : ℝ) (r s : ℝ → ℝ → ℝ) : Prop where
  smooth_r : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry r) (Ioi (-δ) ×ˢ univ)
  smooth_s : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry s) (Ioi (-δ) ×ˢ univ)
  eq_r : ∀ t > -δ, ∀ y, HasDerivAt (fun t' => r t' y) (-(F ((r t y - s t y) / 6) * deriv (r t) y)) t
  eq_s : ∀ t > -δ, ∀ y, HasDerivAt (fun t' => s t' y) (F ((r t y - s t y) / 6) * deriv (s t) y) t

theorem GSol.rsol {F : ℝ → ℝ} {δ : ℝ} {r s : ℝ → ℝ → ℝ} (h : GSol F δ r s) (hδ : 0 < δ) (T : ℝ) : RSol F T r s := by
  have hsub : Ico 0 T ×ˢ (univ : Set ℝ) ⊆ Ioi (-δ) ×ˢ univ :=
    prod_mono (fun t ht => (neg_lt_zero.2 hδ).trans_le ht.1) Subset.rfl
  exact ⟨h.smooth_r.mono hsub, h.smooth_s.mono hsub,
    fun t ht y => (h.eq_r t ((neg_lt_zero.2 hδ).trans_le ht.1) y).hasDerivWithinAt,
    fun t ht y => (h.eq_s t ((neg_lt_zero.2 hδ).trans_le ht.1) y).hasDerivWithinAt⟩

section

variable {F : ℝ → ℝ} {c₀ V : ℝ} {r₀ s₀ : ℝ → ℝ} {L : ℝ}

theorem RData.bounded (hd : RData r₀ s₀ L) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y, |r₀ y| ≤ A ∧ |s₀ y| ≤ A ∧ |deriv r₀ y| ≤ A ∧
    |deriv s₀ y| ≤ A := by
  obtain ⟨A, hA0, hA⟩ := flat_bounded hd.smooth_r fun y hy => (hd.flat y hy).1
  obtain ⟨B, hB0, hB⟩ := flat_bounded hd.smooth_s fun y hy => (hd.flat y hy).2
  exact ⟨A + B, by positivity, fun y => ⟨(hA y).1.trans (by linarith), (hB y).1.trans (by linarith),
    (hA y).2.trans (by linarith), (hB y).2.trans (by linarith)⟩⟩

theorem rsol_congr (hF : Speed F c₀ V) (hd : RData r₀ s₀ L) {T T' : ℝ} {r s r' s' : ℝ → ℝ → ℝ} (h : RSol F T r s)
    (h' : RSol F T' r' s') (hr : r 0 = r₀) (hs : s 0 = s₀) (hr' : r' 0 = r₀) (hs' : s' 0 = s₀) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t < T) (ht' : t < T') : r t = r' t ∧ s t = s' t := by
  obtain ⟨A, -, hA⟩ := hd.bounded
  exact (h.mono (min_le_left T T')).unique hF (h'.mono (min_le_right T T')) (hr.trans hr'.symm) (hs.trans hs'.symm)
    (L := L) (A := A) (by rw [hr, hs]; exact hd.flat) (by rw [hr, hs]; exact fun y => ⟨(hA y).1, (hA y).2.1⟩) t
    ⟨h0, lt_min ht ht'⟩

/-- Solutions on shorter time intervals define one solution. -/
theorem glue (hF : Speed F c₀ V) (hd : RData r₀ s₀ L) :
    ∃ r s : ℝ → ℝ → ℝ, r 0 = r₀ ∧ s 0 = s₀ ∧ ∀ Tm, (∀ t, 0 ≤ t → t < Tm → Reach F r₀ s₀ t) → RSol F Tm r s := by
  classical
  let r : ℝ → ℝ → ℝ := fun t => if h : Reach F r₀ s₀ t then h.choose_spec.2.choose t else r₀
  let s : ℝ → ℝ → ℝ := fun t => if h : Reach F r₀ s₀ t then h.choose_spec.2.choose_spec.choose t else s₀
  have key : ∀ (T : ℝ) (r' s' : ℝ → ℝ → ℝ), RSol F T r' s' → r' 0 = r₀ → s' 0 = s₀ → ∀ t ∈ Ico 0 T,
      r t = r' t ∧ s t = s' t := by
    intro T r' s' h' hr' hs' t ht
    have hR : Reach F r₀ s₀ t := ⟨T, ht.2, r', s', h', hr', hs'⟩
    have h1 : r t = hR.choose_spec.2.choose t := dif_pos hR
    have h2 : s t = hR.choose_spec.2.choose_spec.choose t := dif_pos hR
    have h3 := hR.choose_spec.2.choose_spec.choose_spec
    rw [h1, h2]
    exact rsol_congr hF hd h3.1 h' h3.2.1 h3.2.2 hr' hs' ht.1 hR.choose_spec.1 ht.2
  have hr0 : r 0 = r₀ := by
    by_cases h : Reach F r₀ s₀ 0
    · have h1 : r 0 = h.choose_spec.2.choose 0 := dif_pos h
      rw [h1]; exact h.choose_spec.2.choose_spec.choose_spec.2.1
    · exact dif_neg h
  have hs0 : s 0 = s₀ := by
    by_cases h : Reach F r₀ s₀ 0
    · have h1 : s 0 = h.choose_spec.2.choose_spec.choose 0 := dif_pos h
      rw [h1]; exact h.choose_spec.2.choose_spec.choose_spec.2.2
    · exact dif_neg h
  refine ⟨r, s, hr0, hs0, fun Tm hTm => ?_⟩
  have hnear : ∀ t ∈ Ico 0 Tm, ∀ T > t, ∀ y : ℝ, Ico 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝[Ico 0 Tm ×ˢ univ] ((t, y) : ℝ × ℝ) := by
    intro t _ T hT y
    have h1 : Iio T ×ˢ (univ : Set ℝ) ∈ 𝓝 ((t, y) : ℝ × ℝ) := prod_mem_nhds (Iio_mem_nhds hT) univ_mem
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq hq'
    exact ⟨⟨hq'.1.1, hq.1⟩, mem_univ _⟩
  have hev : ∀ t ∈ Ico 0 Tm, ∀ T > t, ∀ᶠ t' in 𝓝[Ici 0] t, t' ∈ Ico 0 T := by
    intro t _ T hT
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT), self_mem_nhdsWithin] with t' h1 h2
    exact ⟨h2, h1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨ht, -⟩
    obtain ⟨T, hT, r', s', h', hr', hs'⟩ := hTm t ht.1 ht.2
    refine ContDiffWithinAt.mono_of_mem_nhdsWithin ?_ (hnear t ht T hT y)
    refine (h'.smooth_r (t, y) ⟨⟨ht.1, hT⟩, mem_univ _⟩).congr (fun q hq => ?_) ?_
    · exact congrFun (key T r' s' h' hr' hs' q.1 hq.1).1 q.2
    · exact congrFun (key T r' s' h' hr' hs' t ⟨ht.1, hT⟩).1 y
  · rintro ⟨t, y⟩ ⟨ht, -⟩
    obtain ⟨T, hT, r', s', h', hr', hs'⟩ := hTm t ht.1 ht.2
    refine ContDiffWithinAt.mono_of_mem_nhdsWithin ?_ (hnear t ht T hT y)
    refine (h'.smooth_s (t, y) ⟨⟨ht.1, hT⟩, mem_univ _⟩).congr (fun q hq => ?_) ?_
    · exact congrFun (key T r' s' h' hr' hs' q.1 hq.1).2 q.2
    · exact congrFun (key T r' s' h' hr' hs' t ⟨ht.1, hT⟩).2 y
  · intro t ht y
    obtain ⟨T, hT, r', s', h', hr', hs'⟩ := hTm t ht.1 ht.2
    obtain ⟨e1, e2⟩ := key T r' s' h' hr' hs' t ⟨ht.1, hT⟩
    rw [e1, e2]
    refine (h'.eq_r t ⟨ht.1, hT⟩ y).congr_of_eventuallyEq ?_ (congrFun e1 y)
    filter_upwards [hev t ht T hT] with t' ht'
    exact congrFun (key T r' s' h' hr' hs' t' ht').1 y
  · intro t ht y
    obtain ⟨T, hT, r', s', h', hr', hs'⟩ := hTm t ht.1 ht.2
    obtain ⟨e1, e2⟩ := key T r' s' h' hr' hs' t ⟨ht.1, hT⟩
    rw [e1, e2]
    refine (h'.eq_s t ⟨ht.1, hT⟩ y).congr_of_eventuallyEq ?_ (congrFun e2 y)
    filter_upwards [hev t ht T hT] with t' ht'
    exact congrFun (key T r' s' h' hr' hs' t' ht').2 y

end

end GasFollowsEuler.XFlow
