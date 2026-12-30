-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.MassCoord

@[expose] public section

/-!
# Tools for Proposition 4.4

Solutions and mass coordinates on all bounded intervals give one for all times, a solution whose norm does not grow can be
continued, and the continuity argument for the entropy and its production in an abstract form.
-/

namespace GasFollowsEuler

namespace Global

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

/-! ### All times -/

/-- Solutions on longer and longer intervals, each one an extension of the last one, give a solution for all times. -/
theorem solution_limit {p t₀ τ : ℝ} (hτ : 0 < τ) {fN : ℕ → ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : ∀ N : ℕ, IsSolution 1 p t₀ (Icc t₀ (t₀ + N * τ)) (fN N) f₀)
    (hext : ∀ N : ℕ, ∀ t ≤ t₀ + N * τ, fN (N + 1) t = fN N t) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f f₀ ∧ ∀ N : ℕ, ∀ t ≤ t₀ + N * τ, f t = fN N t := by
  have hext' : ∀ N M : ℕ, N ≤ M → ∀ t ≤ t₀ + N * τ, fN M t = fN N t := by
    intro N M hNM
    induction M, hNM using Nat.le_induction with
    | base => intro t _; rfl
    | succ M hM ih =>
      intro t ht
      have hle : (N : ℝ) * τ ≤ M * τ := by
        have : (N : ℝ) ≤ M := by exact_mod_cast hM
        gcongr
      rw [hext M t (by linarith), ih t ht]
  have hlarge : ∀ t : ℝ, ∃ N : ℕ, t ≤ t₀ + N * τ := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_ge ((t - t₀) / τ)
    refine ⟨N, ?_⟩
    rw [div_le_iff₀ hτ] at hN
    linarith
  choose Nt hNt using hlarge
  have key : ∀ N : ℕ, ∀ t ≤ t₀ + N * τ, fN (Nt t) t = fN N t := by
    intro N t ht
    rcases le_total N (Nt t) with h | h
    · exact hext' N _ h t ht
    · exact (hext' _ N h t (hNt t)).symm
  refine ⟨fun t => fN (Nt t) t, ?_, key⟩
  have hpos : ∀ N : ℕ, t₀ ≤ t₀ + N * τ := fun N => by
    have : 0 ≤ (N : ℝ) * τ := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable (fun N => (hf N).meas) (tendsto_pi_nhds.2 fun q => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nt q.1)] with N hN
    exact (congrFun (hext' _ N hN q.1 (hNt q.1)) q.2).symm
  · intro t ht z
    exact (hf (Nt t)).nonneg t ⟨ht, hNt t⟩ z
  · intro T hT
    obtain ⟨W, hW⟩ := (hf (Nt T)).bounded T ⟨hT, hNt T⟩
    refine ⟨W, fun t ht => ?_⟩
    have := hW t ht
    rwa [← key (Nt T) t (ht.2.trans (hNt T))] at this
  · have h0 : fN (Nt t₀) t₀ = fN 0 t₀ := key 0 t₀ (by simp)
    change fN (Nt t₀) t₀ =ᵐ[volume] f₀
    rw [h0]
    exact (hf 0).init
  · have hall := ae_all_iff.2 fun N => (hf N).mild
    filter_upwards [hall] with z hz t ht
    obtain ⟨hi, he⟩ := hz (Nt t) t ⟨ht, hNt t⟩
    have hle : ∀ s ∈ uIcc t₀ t, fN (Nt s) s = fN (Nt t) s := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact key (Nt t) s (hs.2.trans (hNt t))
    have hcongr : EqOn (fun s => Q (fun w => fN (Nt s) s (z.1 + (s - t₀) * z.2 0, w)) z.2)
        (fun s => Q (fun w => fN (Nt t) s (z.1 + (s - t₀) * z.2 0, w)) z.2) (uIcc t₀ t) := by
      intro s hs
      simp only [hle s hs]
    refine ⟨?_, ?_⟩
    · refine hi.congr ?_
      intro s hs
      exact (hcongr (uIoc_subset_uIcc hs)).symm
    · rw [intervalIntegral.integral_congr hcongr]
      have h0 : fN (Nt t₀) t₀ = fN (Nt t) t₀ := key (Nt t) t₀ (hpos _)
      simp only [h0]
      exact he

/-- If the norm of each solution that is at most `W` is even at most `Ψ`, and a solution with a datum of the norm `Ψ` exists
on an interval of a fixed length with a norm of at most `W`, then there is a solution for all times. -/
theorem exists_forever {p Ψ W τ t₀ : ℝ} (hp : 6 < p) (hτ : 0 < τ) {f₀ : Phase → ℝ} (hm₀ : Measurable f₀)
    (hpos : ∀ z, 0 ≤ f₀ z) (hn₀ : phaseNorm p f₀ ≤ ENNReal.ofReal Ψ)
    (hloc : ∀ (t₁ : ℝ) (g₀ : Phase → ℝ), Measurable g₀ → (∀ z, 0 ≤ g₀ z) → phaseNorm p g₀ ≤ ENNReal.ofReal Ψ →
      ∃ g : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ (t₁ + τ)) g g₀ ∧
        ∀ t ∈ Icc t₁ (t₁ + τ), phaseNorm p (g t) ≤ ENNReal.ofReal W)
    (hap : ∀ T ≥ t₀, ∀ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
      (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
        ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal Ψ) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f f₀ ∧ ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  let good : ℕ → (ℝ → Phase → ℝ) → Prop := fun N f =>
    IsSolution 1 p t₀ (Icc t₀ (t₀ + N * τ)) f f₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + N * τ), phaseNorm p (f t) ≤ ENNReal.ofReal W
  have step : ∀ (N : ℕ) (f : ℝ → Phase → ℝ), good N f →
      ∃ g : ℝ → Phase → ℝ, good (N + 1) g ∧ ∀ t ≤ t₀ + N * τ, g t = f t := by
    rintro N f ⟨hf, hfn⟩
    have hle : t₀ ≤ t₀ + N * τ := by
      have : 0 ≤ (N : ℝ) * τ := by positivity
      linarith
    have hsucc : t₀ + ((N + 1 : ℕ) : ℝ) * τ = t₀ + N * τ + τ := by push_cast; ring
    obtain ⟨g, hg, hgn⟩ := hloc (t₀ + N * τ) (f (t₀ + N * τ)) (hf.meas.comp measurable_prodMk_left)
      (hf.nonneg _ ⟨hle, le_rfl⟩) (hap _ hle f hf hfn _ ⟨hle, le_rfl⟩)
    refine ⟨fun t => if t ≤ t₀ + N * τ then f t else g t, ⟨?_, ?_⟩, ?_⟩
    · rw [hsucc]
      exact solution_glue hp hle (by linarith) hf hg
    · intro t ht
      rw [hsucc] at ht
      by_cases h : t ≤ t₀ + N * τ
      · simpa only [h, ite_true] using hfn t ⟨ht.1, h⟩
      · simpa only [h, ite_false] using hgn t ⟨(not_le.1 h).le, ht.2⟩
    · intro t ht
      simp only [ht, ite_true]
  choose! nxt hnxt using step
  obtain ⟨g, hg, hgn⟩ := hloc t₀ f₀ hm₀ hpos hn₀
  let fN : ℕ → ℝ → Phase → ℝ := fun N => Nat.rec g (fun N f => nxt N f) N
  have hgood : ∀ N, good N (fN N) := by
    intro N
    induction N with
    | zero =>
      have hsub : Icc t₀ (t₀ + ((0 : ℕ) : ℝ) * τ) ⊆ Icc t₀ (t₀ + τ) := by
        refine Icc_subset_Icc_right ?_
        simp [hτ.le]
      exact ⟨isSolution_mono hsub hg, fun t ht => hgn t (hsub ht)⟩
    | succ N ih => exact (hnxt N _ ih).1
  obtain ⟨f, hf, hfN⟩ := solution_limit hτ (fun N => (hgood N).1) (fun N => (hnxt N _ (hgood N)).2)
  refine ⟨f, hf, fun t ht => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((t - t₀) / τ)
  rw [div_le_iff₀ hτ] at hN
  have hN' : t ≤ t₀ + N * τ := by linarith
  rw [hfN N t hN']
  exact (hgood N).2 t ⟨ht, hN'⟩

/-- The mass coordinate of a solution for all times. -/
theorem exists_massCoord_forever {p t₀ : ℝ} (x₀ : ℝ) (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) : ∃ y : ℝ → ℝ → ℝ, IsMassCoord t₀ x₀ (Ici t₀) f y := by
  have hle : ∀ N : ℕ, t₀ ≤ t₀ + N := fun N => by
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  have hsol : ∀ N : ℕ, IsSolution 1 p t₀ (Icc t₀ (t₀ + N)) f f₀ := fun N => isSolution_mono Icc_subset_Ici_self hf
  choose yN hyN using fun N : ℕ => exists_massCoord (x₀ := x₀) hp (hle N) (hsol N)
  have agree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), ∀ x, yN M t x = yN N t x := by
    intro N M hNM
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    exact massCoord_unique hp (hle N) (hsol N)
      (isMassCoord_mono (Icc_subset_Icc_right (by linarith)) (hyN M)) (hyN N)
  have hceil : ∀ t : ℝ, t ≤ t₀ + (⌈t - t₀⌉₊ : ℝ) := fun t => by
    have := Nat.le_ceil (t - t₀)
    linarith
  have key : ∀ N : ℕ, ∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), ∀ x, yN ⌈t - t₀⌉₊ t x = yN N t x := by
    intro N t ht x
    refine (agree _ N (Nat.ceil_le.2 (by linarith [ht.2])) t ⟨ht.1, hceil t⟩ x).symm
  refine ⟨fun t x => yN ⌈t - t₀⌉₊ t x, ?_, ?_, ?_, ?_⟩
  · exact (hyN _).base
  · intro t ht x x'
    exact (hyN _).space t ⟨ht, hceil t⟩ x x'
  · filter_upwards [ae_all_iff.2 fun N => (hyN N).time] with x hx t ht
    have h0 := key ⌈t - t₀⌉₊ t₀ ⟨le_rfl, hle _⟩ x
    change yN ⌈t - t₀⌉₊ t x - yN ⌈t₀ - t₀⌉₊ t₀ x = _
    rw [h0]
    exact hx ⌈t - t₀⌉₊ t ⟨ht, hceil t⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    have ht' : t₀ ≤ t := ht
    set N : ℕ := ⌈t - t₀⌉₊ + 1 with hN
    have hlt : t < t₀ + (N : ℝ) := by
      have := hceil t
      rw [hN]; push_cast; linarith
    have hc : ContinuousWithinAt (Function.uncurry fun t x => yN ⌈t - t₀⌉₊ t x) (Icc t₀ (t₀ + (N : ℝ)) ×ˢ univ)
        (t, x) := by
      refine ((hyN N).cont (t, x) ⟨⟨ht', hlt.le⟩, mem_univ _⟩).congr ?_ ?_
      · rintro ⟨s, x'⟩ ⟨hs, -⟩
        exact key N s hs x'
      · exact key N t ⟨ht', hlt.le⟩ x
    refine hc.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Iio (t₀ + (N : ℝ)) ×ˢ univ, ?_, ?_⟩
    · exact (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, mem_univ _⟩
    · rintro ⟨s, x'⟩ ⟨⟨hs, -⟩, ⟨hs', -⟩⟩
      exact ⟨⟨hs', (mem_Iio.1 hs).le⟩, mem_univ _⟩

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

/-- An integral over all times that is finite is small on late intervals. -/
theorem lintegral_Icc_tendsto {g : ℝ → ℝ≥0∞} {t₀ : ℝ} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (h : ∀ T ≥ t₀, ∫⁻ r in Icc t₀ T, g r ≤ D) (ℓ : ℝ) :
    Tendsto (fun t => ∫⁻ r in Icc t (t + ℓ), g r) atTop (𝓝 0) := by
  set ν : Measure ℝ := volume.withDensity g with hν
  have hIcc : ∀ s t : ℝ, ν (Icc s t) = ∫⁻ r in Icc s t, g r := fun s t => withDensity_apply _ measurableSet_Icc
  have hfin : ν (Ici t₀) ≤ D := by
    have hU : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + n) := by
      ext r
      simp only [mem_Ici, mem_iUnion, mem_Icc]
      constructor
      · intro hr
        obtain ⟨n, hn⟩ := exists_nat_ge (r - t₀)
        exact ⟨n, hr, by linarith⟩
      · rintro ⟨n, hn, -⟩
        exact hn
    have hmono : Monotone fun n : ℕ => Icc t₀ (t₀ + (n : ℝ)) := by
      intro n n' hn
      have : (n : ℝ) ≤ n' := by exact_mod_cast hn
      exact Icc_subset_Icc_right (by linarith)
    rw [hU, hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    rw [hIcc]
    refine h _ ?_
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have hanti : Antitone fun t : ℝ => Ici t := fun s t hst => Ici_subset_Ici.2 hst
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (s := fun t : ℝ => Ici t)
    (fun t => measurableSet_Ici.nullMeasurableSet) hanti ⟨t₀, ne_top_of_le_ne_top hD hfin⟩
  have hempty : (⋂ t : ℝ, Ici t) = (∅ : Set ℝ) := by
    ext r
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨r + 1, by linarith⟩
  rw [hempty, measure_empty] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun t => ?_
  rw [← hIcc]
  exact measure_mono Icc_subset_Ici_self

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

end Global

end GasFollowsEuler
