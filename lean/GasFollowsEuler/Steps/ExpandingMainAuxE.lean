-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.Bounded

public import GasFollowsEuler.Steps.ExpandingRef

public import GasFollowsEuler.Steps.WaveMean

public import GasFollowsEuler.Steps.Converge

public import GasFollowsEuler.Steps.Space

public import GasFollowsEuler.Steps.ExpandingMainAuxC

public import GasFollowsEuler.Steps.ExpandingMainAuxD

@[expose] public section

/-!
# Tools for Theorem 1.3, part E

Theorem 1.3 in the units of the mean free path, where the time starts at `t₀ = 1/ε`: first the flow is the reference, up to
the time `t₀ + t₀²`, and then the rarefaction wave.
-/

namespace GasFollowsEuler

namespace XMain

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}

theorem dens_intervalIntegrable {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Phase → ℝ} (hg : Measurable g)
    (h : phaseNorm p g ≤ ENNReal.ofReal W) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => dens (fun v => g (x, v))) volume a b := by
  have hdm : Measurable fun x : ℝ => dens (fun v => g (x, v)) :=
    (measurable_dens (f := fun _ => g) (hg.comp measurable_snd)).comp (measurable_prodMk_left (x := (0 : ℝ)))
  refine (intervalIntegrable_const (c := W * velConst)).mono_fun hdm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (slice_good hp hW hg h)] with x hx
  have h1 := (abs_nonneg _).trans hx.2.2.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
  exact hx.2.2.1

/-- **The first stage**, up to the time `t₀ + t₀²`. -/
theorem first_stage (H : CitedInputs) (hU : IsExpandingFlow L₀ m B C S U G X) {p P h : ℝ} (hp : 6 < p) (hP : 1 ≤ P)
    (hh : 0 ≤ h) : ∃ ts ≥ (1 : ℝ), ∃ W ≥ (1 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ t₀ ≥ ts, ∀ g₀ : Phase → ℝ, Measurable g₀ →
      (∀ z, 0 ≤ g₀ z) → phaseNorm p g₀ ≤ ENNReal.ofReal P →
      relEnt g₀ (fun z => (U 0 (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal h →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ (t₀ + t₀ ^ 2)) f g₀ ∧
          ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), phaseNorm p (f t) ≤ ENNReal.ofReal W ∧
            relEnt (f t) (fun z => (U (t / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal C' := by
  have hm := hU.m_pos
  obtain ⟨l₁, hl₁, hbd⟩ := bounded_solution H hp
  obtain ⟨c, hc, hcl, href⟩ := expanding_reference hU hl₁
  obtain ⟨h₁, hh₁, hstart⟩ := flow_start hU hp hh (P := P) (by linarith)
  obtain ⟨ts, hts, W, hW, hbd⟩ := hbd c hc hcl P hP h₁ hh₁
  obtain ⟨C', hC', hstep2⟩ := step2_ent hU hp (W := W) (e := m⁻¹ * (2 * h₁ + 1)) (by linarith) (by positivity)
  refine ⟨ts, hts, W, hW, C', hC', fun t₀ ht₀ g₀ hg hg0 hgn hge => ?_⟩
  have h1t₀ : 1 ≤ t₀ := hts.trans ht₀
  have ht₀0 : 0 < t₀ := by linarith
  have hT : t₀ ≤ t₀ + t₀ ^ 2 := by nlinarith
  obtain ⟨r, F', hst, hF'⟩ := href t₀ h1t₀
  replace hst : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y, F'.state t y = G.state (t / t₀ - 1) (y / t₀) := hst
  have hθ : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y, F'.θ t y = G.θ (t / t₀ - 1) (y / t₀) := fun t ht y =>
    congrArg State.θ (hst t ht y)
  have hgas : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), ∀ y, F'.gas t y = (G.state (t / t₀ - 1) (y / t₀)).gas := fun t ht y =>
    congrArg State.gas (hst t ht y)
  have h0 : t₀ / t₀ - 1 = 0 := by rw [div_self ht₀0.ne', sub_self]
  have hdi := dens_intervalIntegrable hp (by linarith) hg hgn
  let y₀ : ℝ → ℝ := fun x => ∫ q in (0 : ℝ)..x, dens (fun v => g₀ (q, v))
  have hy₀ : y₀ 0 = 0 := intervalIntegral.integral_same
  have hy₀' : ∀ x x', y₀ x' - y₀ x = ∫ q in x..x', dens (fun v => g₀ (q, v)) := fun x x' =>
    intervalIntegral.integral_interval_sub_left (hdi _ _) (hdi _ _)
  have hE₀ : (∫⁻ z : Phase, ENNReal.ofReal (F'.θ t₀ (y₀ z.1) * relDensity (g₀ z) (F'.gas t₀ (y₀ z.1) z.2))) ≤
      ENNReal.ofReal h₁ := by
    have h1 := hstart t₀ h1t₀ g₀ hg hg0 hgn hge y₀ hy₀ hy₀'
    simpa only [hθ t₀ ⟨le_rfl, hT⟩, hgas t₀ ⟨le_rfl, hT⟩, h0] using h1
  obtain ⟨f, y, hf, hy, hfb⟩ := hbd t₀ (t₀ + t₀ ^ 2) 0 F' r g₀ y₀ ht₀ hT hF' hg hg0 hgn hy₀ hy₀' hE₀
  have h2 : Step2 G p W (m⁻¹ * (2 * h₁ + 1)) t₀ (t₀ + t₀ ^ 2) f g₀ y :=
    { one_le := h1t₀
      le := hT
      sol := hf
      norm := fun t ht => (hfb t ht).1
      coord := hy
      ent := by
        intro t ht
        have h3 := (hfb t ht).2
        have hs0 := scaled_nonneg h1t₀ ht.1
        calc relEnt (f t) (fun z => (G.state (t / t₀ - 1) (y t z.1 / t₀)).gas z.2)
            ≤ ENNReal.ofReal m⁻¹ * weightedEnt F' y f t := by
              unfold relEnt weightedEnt refGas
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono fun z => ?_
              beta_reduce
              rw [hθ t ht, hgas t ht, ← ENNReal.ofReal_mul (by positivity)]
              set k := relDensity (f t z) ((G.state (t / t₀ - 1) (y t z.1 / t₀)).gas z.2)
              rcases le_total k 0 with hk | hk
              · rw [ENNReal.ofReal_of_nonpos hk]
                exact bot_le
              · refine ENNReal.ofReal_le_ofReal ?_
                have h4 := (hU.boxG _ hs0 (y t z.1 / t₀)).2.2.2.1
                calc k = m⁻¹ * (m * k) := by field_simp
                  _ ≤ _ := by gcongr
          _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (2 * h₁ + 1) := by gcongr
          _ = _ := (ENNReal.ofReal_mul (by positivity)).symm }
  exact ⟨f, hf, fun t ht => ⟨(hfb t ht).1, hstep2 t₀ _ f g₀ y h2 t ht⟩⟩

theorem wave_converges (H : CitedInputs) {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B)
    (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) := by
  have h₁ := norm_converges H hp hm hB hf
  have h₂ := space_converges hp hm hB hf h₁
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun t => phaseNorm_triangle p (f t) (refGas F y t) (waveGas L R t)

/-- The bound for the entropy may be larger. -/
theorem tracksWave_mono {c : RefConst} {m B K p W H₂ H₂' t₀ : ℝ} {L R : State} {F : Ref} {y : ℝ → ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : H₂ ≤ H₂') (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    TracksWave c m B K p W H₂' t₀ L R F y f f₀ :=
  { hf with ent := fun t ht => (hf.ent t ht).trans (ENNReal.ofReal_le_ofReal h) }

/-- The entropy relative to the centered wave. `entropy_to_wave` is stated in two forms, with the constant `C H₂` and with a
constant that depends on all numbers; the proof works for both. -/
theorem wave_entropy {c : RefConst} {m B K p W H₂ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ (t₀ : ℝ) (L R : State) (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      C ≤ t₀ → TracksWave c m B K p W H₂ t₀ L R F y f f₀ →
        ∀ t ≥ t₀, relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal C := by
  first
  | exact entropy_to_wave hp hm hB
  | (obtain ⟨C, hC, h⟩ := entropy_to_wave (c := c) hm hB hK
     have h1 : (1 : ℝ) ≤ max H₂ 1 := le_max_right _ _
     exact ⟨C * max H₂ 1, one_le_mul_of_one_le_of_one_le hC h1, fun t₀ L R F y f f₀ ht₀ hf =>
       h p W (max H₂ 1) t₀ L R F y f f₀ hp h1 ht₀ (tracksWave_mono (le_max_left _ _) hf)⟩)

/-- **Theorem 1.3** in the units of the mean free path. -/
theorem scaled_main (H : CitedInputs) (hU : IsExpandingFlow L₀ m B C S U G X) {p P h : ℝ} (hp : 6 < p) (hP : 1 ≤ P)
    (hh : 0 ≤ h) : ∃ ts ≥ (1 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ t₀ ≥ ts, ∀ g₀ : Phase → ℝ, Measurable g₀ →
      (∀ z, 0 ≤ g₀ z) → phaseNorm p g₀ ≤ ENNReal.ofReal P →
      relEnt g₀ (fun z => (U 0 (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal h →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f g₀ ∧
          (∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal C' ∧
            relEnt (f t) (fun z => (U (t / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal C') ∧
          Tendsto (fun t => phaseNorm p (fun z => f t z - (U (t / t₀ - 1) (z.1 / t₀)).gas z.2)) atTop (𝓝 0) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨ts₁, hts₁, W₁, hW₁, C₁, hC₁, hfirst⟩ := first_stage H hU hp hP hh
  obtain ⟨m', hm', B', hB', K, hK, hboxU, hboxW, hmeasW, hlate⟩ := late_compare hU
  obtain ⟨Cc, hCc, hchange⟩ := relEnt_change hm' hB'
  obtain ⟨Cg, hCg, hgas⟩ := box_gas_dist hm' hB' p (by linarith)
  have hm₁ : 0 < min m 1 := lt_min hm one_pos
  obtain ⟨c, K₂, ts₂, W₂, H₂, hK₂, hts₂, hW₂, hglob⟩ := global_solution H hp hm₁ (min_le_right m 1) hB hW₁
    (h := Cc * C₁ + Cc * K) (by positivity)
  obtain ⟨C₃, hC₃, hwave⟩ := wave_entropy (c := c) (K := K₂) (W := W₂) (H₂ := H₂) hp hm₁ hB hK₂
  set C' := W₁ + W₂ + C₁ + (Cc * C₃ + Cc * K) with hC'
  have hCcK : 0 ≤ Cc * K := by positivity
  have hCcC : 0 ≤ Cc * C₃ := by positivity
  refine ⟨max (max ts₁ ts₂) C₃, hts₁.trans ((le_max_left _ _).trans (le_max_left _ _)), C', by linarith, ?_⟩
  intro t₀ ht₀ g₀ hg hg0 hgn hge
  have ht₀1 : ts₁ ≤ t₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ht₀
  have ht₀2 : ts₂ ≤ t₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ht₀
  have ht₀3 : C₃ ≤ t₀ := (le_max_right _ _).trans ht₀
  have h1t₀ : 1 ≤ t₀ := hts₁.trans ht₀1
  have ht₀0 : 0 < t₀ := by linarith
  obtain ⟨f₁, hf₁, hfb₁⟩ := hfirst t₀ ht₀1 g₀ hg hg0 hgn hge
  set t₁ := t₀ + t₀ ^ 2 with ht₁
  have hT : t₀ ≤ t₁ := by nlinarith
  have hmem : t₁ ∈ Icc t₀ t₁ := ⟨hT, le_rfl⟩
  have hs : ∀ t ≥ t₁, 0 ≤ t / t₀ - 1 := fun t ht => scaled_nonneg h1t₀ (hT.trans ht)
  -- the second stage
  have hent₁ : relEnt (f₁ t₁) (waveGas (S (-L₀)) (S L₀) t₁) ≤ ENNReal.ofReal (Cc * C₁ + Cc * K) :=
    hchange (fun x => U (t₁ / t₀ - 1) (x / t₀)) (fun x => centeredWave (S (-L₀)) (S L₀) (x / t₁)) (f₁ t₁)
      (stateMeas_flow hU (hs t₁ le_rfl) t₀) (hmeasW t₁) (fun x => hboxU _ (hs t₁ le_rfl) _) (fun x => hboxW _)
      (hf₁.meas.comp measurable_prodMk_left) (hf₁.nonneg t₁ hmem) C₁ K hC₁ hK (hfb₁ t₁ hmem).2
      (hlate t₀ t₁ h1t₀ le_rfl).2
  have hbox : ∀ {S' : State}, S'.InBox m B → S'.InBox (min m 1) B := fun h => inBox_mono (min_le_left m 1) le_rfl h
  obtain ⟨F, y, f₂, htr⟩ := hglob (S (-L₀)) (S L₀) hU.conn (hbox (end_inBox hU _)) (hbox (end_inBox hU _))
    (hbox hU.boxM) t₁ (ht₀2.trans hT) (f₁ t₁) (hf₁.meas.comp measurable_prodMk_left) (hf₁.nonneg t₁ hmem)
    (hfb₁ t₁ hmem).1 hent₁
  have hent₂ : ∀ t ≥ t₁, relEnt (f₂ t) (fun z => (U (t / t₀ - 1) (z.1 / t₀)).gas z.2) ≤
      ENNReal.ofReal (Cc * C₃ + Cc * K) := by
    intro t ht
    have h1 := hwave t₁ (S (-L₀)) (S L₀) F y f₂ (f₁ t₁) (ht₀3.trans hT) htr t ht
    refine hchange (fun x => centeredWave (S (-L₀)) (S L₀) (x / t)) (fun x => U (t / t₀ - 1) (x / t₀)) (f₂ t)
      (hmeasW t) (stateMeas_flow hU (hs t ht) t₀) (fun x => hboxW _) (fun x => hboxU _ (hs t ht) _)
      (htr.sol.meas.comp measurable_prodMk_left) (htr.sol.nonneg t ht) C₃ K (by linarith) hK h1 ?_
    simp only [stateDist_comm (centeredWave _ _ _)]
    exact (hlate t₀ t h1t₀ ht).2
  refine ⟨fun t => if t ≤ t₁ then f₁ t else f₂ t, glue_all_times hp hT hf₁ htr.sol, fun t ht => ?_, ?_⟩
  · rcases le_or_gt t t₁ with h1 | h1
    · simp only [h1, ite_true]
      obtain ⟨h2, h3⟩ := hfb₁ t ⟨ht, h1⟩
      exact ⟨h2.trans (ENNReal.ofReal_le_ofReal (by linarith)), h3.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
    · simp only [not_le.2 h1, ite_false]
      exact ⟨(htr.norm t h1.le).trans (ENNReal.ofReal_le_ofReal (by linarith)),
        (hent₂ t h1.le).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · have h1 := wave_converges H hp hm₁ hB htr
    have h2 : Tendsto (fun t => ENNReal.ofReal (Cg * (K / (t / t₀ - 1)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => t / t₀ - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const ht₀0)
      have h4 := ((tendsto_const_nhds (x := K)).div_atTop h3).const_mul Cg
      rw [mul_zero] at h4
      have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp h4
      rwa [ENNReal.ofReal_zero] at h5
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop t₁] with t ht
    simp only [not_le.2 ht, ite_false]
    refine (phaseNorm_triangle p (f₂ t) (waveGas (S (-L₀)) (S L₀) t) _).trans (add_le_add le_rfl ?_)
    refine phaseNorm_le_of_ae (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
    refine (hgas (centeredWave (S (-L₀)) (S L₀) (z.1 / t)) (U (t / t₀ - 1) (z.1 / t₀)) (hboxW _)
      (hboxU _ (hs t ht.le) _) z.2).trans ?_
    rw [stateDist_comm]
    gcongr
    exact (hlate t₀ t h1t₀ ht.le).1 z.1

end XMain

end GasFollowsEuler
