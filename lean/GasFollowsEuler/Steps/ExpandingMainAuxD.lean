-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.ExpandingMainAuxB

@[expose] public section

/-!
# Tools for Theorem 1.3, part D

The flow and the centered wave at late times, solutions for all times, and the change of the units of length and time.
-/

namespace GasFollowsEuler

namespace XMain

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The norm -/

theorem ae_le_phaseNorm (p : ℝ) (g : Phase → ℝ) :
    ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := by
  unfold phaseNorm
  exact ae_le_essSup ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩

theorem phaseNorm_le_of_ae {p : ℝ} {g : Phase → ℝ} {b : ℝ≥0∞}
    (h : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ b) : phaseNorm p g ≤ b := by
  unfold phaseNorm
  exact essSup_le_of_ae_le _ h

theorem phaseNorm_triangle (p : ℝ) (f g h : Phase → ℝ) :
    phaseNorm p (fun z => f z - h z) ≤ phaseNorm p (fun z => f z - g z) + phaseNorm p (fun z => g z - h z) := by
  refine phaseNorm_le_of_ae ?_
  filter_upwards [ae_le_phaseNorm p (fun z => f z - g z), ae_le_phaseNorm p (fun z => g z - h z)] with z hz₁ hz₂
  have hw : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos z.2).le p
  calc
    ENNReal.ofReal (ang z.2 ^ p * |f z - h z|) ≤ ENNReal.ofReal (ang z.2 ^ p * (|f z - g z| + |g z - h z|)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_sub_le (f z) (g z) (h z)) hw)
    _ = ENNReal.ofReal (ang z.2 ^ p * |f z - g z|) + ENNReal.ofReal (ang z.2 ^ p * |g z - h z|) := by
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg hw (abs_nonneg _)) (mul_nonneg hw (abs_nonneg _))]
    _ ≤ _ := add_le_add hz₁ hz₂

/-! ### The change of the unit of length -/

theorem scale_qmp {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun z : Phase => ((z.1 / c, z.2) : Phase)) volume volume := by
  have h1 : QuasiMeasurePreserving (fun x : ℝ => x / c) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    have h2 : (fun x : ℝ => x / c) = fun x => c⁻¹ * x := by funext x; ring
    rw [h2, Real.map_volume_mul_left (inv_ne_zero hc)]
    exact Measure.smul_absolutelyContinuous
  exact h1.prodMap (QuasiMeasurePreserving.id _)

theorem ae_unscale {c : ℝ} (hc : c ≠ 0) {P : Phase → Prop} (h : ∀ᵐ z : Phase ∂volume, P (z.1 / c, z.2)) :
    ∀ᵐ z : Phase ∂volume, P z := by
  have h1 := (scale_qmp (inv_ne_zero hc)).ae h
  filter_upwards [h1] with z hz
  have h2 : z.1 / c⁻¹ / c = z.1 := by field_simp
  simpa only [h2] using hz

theorem phaseNorm_scale {c : ℝ} (hc : c ≠ 0) (p : ℝ) (g : Phase → ℝ) :
    phaseNorm p (fun z => g (z.1 / c, z.2)) = phaseNorm p g := by
  refine le_antisymm (phaseNorm_le_of_ae ?_) (phaseNorm_le_of_ae ?_)
  · exact (scale_qmp hc).ae (ae_le_phaseNorm p g)
  · exact ae_unscale (P := fun z => ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p (fun z => g (z.1 / c, z.2))) hc
      (ae_le_phaseNorm p (fun z => g (z.1 / c, z.2)))

theorem relEnt_scale {c : ℝ} (hc : 0 < c) (g k : Phase → ℝ) :
    relEnt (fun z => g (z.1 / c, z.2)) (fun z => k (z.1 / c, z.2)) = ENNReal.ofReal c * relEnt g k := by
  let E : Phase ≃ᵐ Phase :=
    { toFun := fun z => (z.1 / c, z.2)
      invFun := fun z => (z.1 * c, z.2)
      left_inv := fun z => by ext <;> simp [hc.ne']
      right_inv := fun z => by ext <;> simp [hc.ne']
      measurable_toFun := (by fun_prop : Measurable fun z : Phase => ((z.1 / c, z.2) : Phase))
      measurable_invFun := (by fun_prop : Measurable fun z : Phase => ((z.1 * c, z.2) : Phase)) }
  have h1 : Measure.map (fun x : ℝ => x / c) volume = ENNReal.ofReal c • volume := by
    have h2 : (fun x : ℝ => x / c) = fun x => c⁻¹ * x := by funext x; ring
    rw [h2, Real.map_volume_mul_left (inv_ne_zero hc.ne'), inv_inv, abs_of_pos hc]
  have hmap : Measure.map E (volume : Measure Phase) = ENNReal.ofReal c • (volume : Measure Phase) := by
    have h3 : (E : Phase → Phase) = Prod.map (fun x : ℝ => x / c) (id : Vec3 → Vec3) := by funext z; rfl
    rw [h3, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, h1, Measure.map_id,
      Measure.prod_smul_left]
  unfold relEnt
  have h4 := E.measurableEmbedding.lintegral_map (μ := (volume : Measure Phase))
    (fun z => ENNReal.ofReal (relDensity (g z) (k z)))
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h4
  exact h4.symm

/-! ### All times -/

theorem solution_mono {ε p t₀ : ℝ} {I J : Set ℝ} (hIJ : I ⊆ J) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p t₀ J f f₀) : IsSolution ε p t₀ I f f₀ where
  meas := hf.meas
  nonneg := fun t ht => hf.nonneg t (hIJ ht)
  bounded := fun T hT => hf.bounded T (hIJ hT)
  init := hf.init
  mild := hf.mild.mono fun _ hz t ht => hz t (hIJ ht)

theorem solution_all_times {ε p t₀ t₁ : ℝ} (h₁ : t₀ ≤ t₁) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : ∀ T ≥ t₁, IsSolution ε p t₀ (Icc t₀ T) f f₀) : IsSolution ε p t₀ (Ici t₀) f f₀ where
  meas := (hf t₁ le_rfl).meas
  nonneg := fun t ht => (hf (max t₁ t) (le_max_left _ _)).nonneg t ⟨ht, le_max_right _ _⟩
  bounded := fun T hT => (hf (max t₁ T) (le_max_left _ _)).bounded T ⟨hT, le_max_right _ _⟩
  init := (hf t₁ le_rfl).init
  mild := by
    have h := ae_all_iff.2 fun n : ℕ => (hf (t₁ + n) (by simp)).mild
    filter_upwards [h] with z hz t ht
    obtain ⟨n, hn⟩ := exists_nat_ge (t - t₁)
    exact hz n t ⟨ht, by linarith⟩

theorem glue_all_times {p t₀ t₁ : ℝ} (hp : 6 < p) (h₀ : t₀ ≤ t₁) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ t₁) f f₀) (hg : IsSolution 1 p t₁ (Ici t₁) g (f t₁)) :
    IsSolution 1 p t₀ (Ici t₀) (fun t => if t ≤ t₁ then f t else g t) f₀ :=
  solution_all_times h₀ fun _T hT => solution_glue hp h₀ hT hf (solution_mono Icc_subset_Ici_self hg)

/-! ### Late times -/

theorem stateDist_triangle (S₁ S₂ S₃ : State) : stateDist S₁ S₃ ≤ stateDist S₁ S₂ + stateDist S₂ S₃ := by
  unfold stateDist
  linarith [abs_sub_le S₁.ρ S₂.ρ S₃.ρ, abs_sub_le S₁.u S₂.u S₃.u, abs_sub_le S₁.θ S₂.θ S₃.θ]

theorem inBox_mono {m m' B B' : ℝ} (hm : m' ≤ m) (hB : B ≤ B') {S : State} (h : S.InBox m B) : S.InBox m' B' :=
  ⟨hm.trans h.1, h.2.1.trans hB, h.2.2.1.trans hB, hm.trans h.2.2.2.1, h.2.2.2.2.trans hB⟩

section flow

variable {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}

theorem end_inBox (hU : IsExpandingFlow L₀ m B C S U G X) (x : ℝ) : (S x).InBox m B := by
  rw [← hU.init]; exact hU.box 0 le_rfl x

/-- After the time `t₀ + t₀²` the flow is close to the centered wave. -/
theorem late_compare (hU : IsExpandingFlow L₀ m B C S U G X) :
    ∃ m' > (0 : ℝ), ∃ B' ≥ (1 : ℝ), ∃ K ≥ (0 : ℝ), (∀ s ≥ 0, ∀ x, (U s x).InBox m' B') ∧
      (∀ ξ, (centeredWave (S (-L₀)) (S L₀) ξ).InBox m' B') ∧
      (∀ t : ℝ, StateMeas (fun x => centeredWave (S (-L₀)) (S L₀) (x / t))) ∧
      ∀ t₀ t : ℝ, 1 ≤ t₀ → t₀ + t₀ ^ 2 ≤ t →
        (∀ x, stateDist (U (t / t₀ - 1) (x / t₀)) (centeredWave (S (-L₀)) (S L₀) (x / t)) ≤ K / (t / t₀ - 1)) ∧
        (∫⁻ x, ENNReal.ofReal (stateDist (U (t / t₀ - 1) (x / t₀)) (centeredWave (S (-L₀)) (S L₀) (x / t)) ^ 2)) ≤
          ENNReal.ofReal K := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  have hC := flow_C_nonneg hU
  obtain ⟨K₁, hK₁, hwave⟩ := centered_wave_props hm hB
  obtain ⟨-, -, hbox, -, hlip, -, -, hleft, hright⟩ :=
    hwave (S (-L₀)) (S L₀) hU.conn (end_inBox hU _) (end_inBox hU _) hU.boxM
  set cW := centeredWave (S (-L₀)) (S L₀) with hcW
  set D := C 0 + K₁ ^ 2 with hD
  set R := K₁ + C 0 with hR
  have hD0 : 0 ≤ D := by positivity
  have hR0 : 0 < R := by linarith
  refine ⟨m / K₁, by positivity, K₁ * B, one_le_mul_of_one_le_of_one_le hK₁ hB, D + 4 * R * D ^ 2, by positivity,
    fun s hs x => inBox_mono (div_le_self hm.le hK₁) (le_mul_of_one_le_left (by linarith) hK₁) (hU.box s hs x), hbox,
    fun t => ?_, fun t₀ t ht₀ ht => ?_⟩
  · have hc : ∀ k : State → ℝ, (∀ S S', |k S - k S'| ≤ stateDist S S') → Continuous fun ξ => k (cW ξ) := by
      intro k hk
      refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K₁) fun ξ ξ' => ?_).continuous
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
      exact (hk _ _).trans (hlip ξ ξ')
    have h4 : Continuous fun x : ℝ => x / t := by fun_prop
    refine ⟨((hc State.ρ fun S S' => ?_).comp h4).measurable, ((hc State.u fun S S' => ?_).comp h4).measurable,
      ((hc State.θ fun S S' => ?_).comp h4).measurable⟩ <;> unfold stateDist
    · linarith [abs_nonneg (S.u - S'.u), abs_nonneg (S.θ - S'.θ)]
    · linarith [abs_nonneg (S.ρ - S'.ρ), abs_nonneg (S.θ - S'.θ)]
    · linarith [abs_nonneg (S.ρ - S'.ρ), abs_nonneg (S.u - S'.u)]
  have ht₀0 : 0 < t₀ := by linarith
  have ht0 : 0 < t := by nlinarith
  set s := t / t₀ - 1 with hs
  have hts : t = t₀ * (1 + s) := by rw [hs]; field_simp; ring
  have hs1 : t₀ ≤ s := by
    have h1 : t₀ * (1 + t₀) ≤ t₀ * (1 + s) := by rw [← hts]; linarith
    have := le_of_mul_le_mul_left h1 ht₀0
    linarith
  have hs0 : 0 < s := by linarith
  have hx1 : ∀ x : ℝ, x / t₀ / s = x / t + x / t / s := by
    intro x
    rw [hts]
    field_simp
    ring
  -- the two centered waves outside of a bounded interval
  have hout : ∀ x : ℝ, K₁ < |x / t| → cW (x / t₀ / s) = cW (x / t) := by
    intro x hx
    rw [hx1]
    rcases le_total 0 (x / t) with h | h
    · rw [abs_of_nonneg h] at hx
      have h1 : 0 ≤ x / t / s := by positivity
      rw [hright _ (by linarith), hright _ (by linarith)]
    · rw [abs_of_nonpos h] at hx
      have h1 : x / t / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hs0.le
      rw [hleft _ (by linarith), hleft _ (by linarith)]
  have hpt : ∀ x, stateDist (U s (x / t₀)) (cW (x / t)) ≤ D / s := by
    intro x
    have h1 := (hU.late s (by linarith) (x / t₀)).1
    have h2 : stateDist (cW (x / t₀ / s)) (cW (x / t)) ≤ K₁ ^ 2 / s := by
      rcases le_or_gt |x / t| K₁ with h | h
      · refine (hlip _ _).trans ?_
        rw [hx1, add_sub_cancel_left, abs_div, abs_of_pos hs0]
        calc K₁ * (|x / t| / s) ≤ K₁ * (K₁ / s) := by gcongr
          _ = _ := by ring
      · rw [hout x h, stateDist_self]
        positivity
    calc _ ≤ _ := stateDist_triangle _ (cW (x / t₀ / s)) _
      _ ≤ C 0 / s + K₁ ^ 2 / s := add_le_add h1 h2
      _ = _ := by rw [hD]; ring
  have hfar : ∀ x, R * t < |x| → U s (x / t₀) = cW (x / t) := by
    intro x hx
    have h1 : K₁ < |x / t| := by
      rw [abs_div, abs_of_pos ht0, lt_div_iff₀ ht0]
      nlinarith
    have h2 : C 0 * s ≤ |x / t₀| := by
      rw [abs_div, abs_of_pos ht₀0, le_div_iff₀ ht₀0]
      have h3 : C 0 * s * t₀ ≤ C 0 * t := by
        rw [hts]
        have : 0 ≤ C 0 * t₀ := by positivity
        nlinarith
      nlinarith
    rw [(hU.late s (by linarith) (x / t₀)).2 h2]
    exact hout x h1
  refine ⟨fun x => (hpt x).trans (by gcongr; nlinarith [mul_nonneg hR0.le (sq_nonneg D)]), ?_⟩
  have hpt2 : ∀ x, ENNReal.ofReal (stateDist (U s (x / t₀)) (cW (x / t)) ^ 2) ≤
      (Icc (-(R * t)) (R * t)).indicator (fun _ => ENNReal.ofReal ((D / s) ^ 2)) x := by
    intro x
    by_cases hx : |x| ≤ R * t
    · rw [indicator_of_mem (mem_Icc.2 (abs_le.1 hx))]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (stateDist_nonneg _ _) (hpt x) 2)
    · rw [hfar x (not_le.1 hx), stateDist_self]
      simp
  refine (lintegral_mono hpt2).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : t ≤ 2 * s ^ 2 := by
    rw [hts]
    nlinarith
  calc (D / s) ^ 2 * (R * t - -(R * t)) = 2 * R * D ^ 2 * (t / s ^ 2) := by field_simp; ring
    _ ≤ 2 * R * D ^ 2 * 2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        exact h1
    _ ≤ _ := by linarith

end flow

end XMain

end GasFollowsEuler
