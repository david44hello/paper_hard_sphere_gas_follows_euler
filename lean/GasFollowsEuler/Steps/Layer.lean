-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LayerEstimates

public import GasFollowsEuler.Steps.SmoothFlow

public import GasFollowsEuler.Steps.ExpandingMain

public import GasFollowsEuler.Steps.LayerAux3

public import GasFollowsEuler.Steps.LayerAux5

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open LayerAux in
/-- The homogeneous solutions with the data `F(x, ·)` exist, and they converge to the Maxwellians of the data. -/
private lemma far_decay (H : CitedInputs) (HR : HomogeneousInputs) {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) :
    (∃ φ : ℝ → ℝ → Vec3 → ℝ, ∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) ∧
    ∃ Cr ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∀ φ : ℝ → ℝ → Vec3 → ℝ, (∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) →
      ∀ x, ∀ t ≥ 0, VB p (Cr * Real.exp (-lam * t)) (fun v => φ t x v - (gasState (F x)).gas v) := by
  obtain ⟨m, B, hm, hm1, hB, hbox⟩ := far_box hp hF
  obtain ⟨K, hK, hFb, _, _⟩ := far_diff hF
  have hFm : ∀ x, Measurable (F x) := fun x => hF.meas.comp (measurable_const.prodMk measurable_id)
  obtain ⟨lam, hlam, Cr, hCr, hrel⟩ := hom_gen H HR (m := m) (B := B) (P := K 0 + 1) hp hm (by linarith [hK 0])
  have h1 := fun x => hrel (F x) (hFm x) (hF.nonneg x) ((hFb x).mono (by linarith)) (hbox x)
  constructor
  · choose φ hφ using fun x => (h1 x).1
    exact ⟨fun τ x => φ x τ, fun x => homV_iff.mpr (hφ x)⟩
  · refine ⟨Cr, hCr, lam, hlam.1, fun φ hφ x t ht => ?_⟩
    rw [far_state hF x]
    exact (h1 x).2 _ (homV_iff.mp (hφ x)) t ht

/-- **Theorem 1.1.** The limit to the equations of Euler for data that may be far from every Maxwellian at each point. After an
initial layer of the order `ε |log ε|` the gas follows the flow, uniformly in space and in the norm `‖·‖_p`. -/
theorem layer_theorem (H : CitedInputs) (HR : HomogeneousInputs) {p T L₀ : ℝ} (hp : 6 < p) {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) (hFU : ∀ x, gasState (F x) = U 0 x)
    {φ : ℝ → ℝ → Vec3 → ℝ} (hφm : Measurable fun q : (ℝ × ℝ) × Vec3 => φ q.1.1 q.1.2 q.2)
    (hφ : ∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ f : ℝ → ℝ → Phase → ℝ,
      (∀ ε ∈ Ioc (0 : ℝ) ε₀, IsSolution ε p 0 (Icc 0 T) (f ε) (fun z => F z.1 z.2) ∧
        ∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) g (fun z => F z.1 z.2) → ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f ε t) ∧
      Tendsto (fun ε => ⨆ t ∈ Icc 0 T,
        phaseNorm p (fun z => f ε t z - φ (t / ε) z.1 z.2 + flowGas U 0 z - flowGas U t z)) (𝓝[>] 0) (𝓝 0) ∧
      ∃ Λ > (0 : ℝ), ∃ a > (0 : ℝ), ∃ C : ℝ,
        (∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ t, Λ * ε * |Real.log ε| ≤ t → t ≤ T →
          relEnt (f ε t) (flowGas U t) ≤ ENNReal.ofReal (C * ε ^ (1 + a))) ∧
        Tendsto (fun ε => ⨆ t ∈ Icc (Λ * ε * |Real.log ε|) T, phaseNorm p (fun z => f ε t z - flowGas U t z))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, Cr, hCr, lam, hlam, hdec⟩ := far_decay H HR hp hF
  obtain ⟨Λ, hΛ, α, hα, C, hC, ts, hts, δ, hδ, hlay⟩ := layer_estimates H HR hp hF hφm hφ
  -- the numbers `δ` can be taken positive
  refine LayerAux.thm_layer H hp hU hFU hφm (by linarith : 0 ≤ Cr) hlam (hdec φ hφ) (by linarith : 0 < Λ) hα hC (tL := ts)
    (δ := fun t => max (δ t) 0) (by
      have h0 := hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [max_self] at h0) fun t₀ ht₀ => ?_
  obtain ⟨f, h1, h2, h3, h4⟩ := hlay t₀ ht₀
  have ht0 : 0 < t₀ := by linarith
  have hpα := Real.rpow_pos_of_pos ht0 (-α)
  exact ⟨f, h1, fun t ht => (LayerAux.pb_iff (by linarith)).mp (h2 t ht).1, fun t ht => LayerAux.pb_of_le (h2 t ht).2,
    (LayerAux.pb_iff (by positivity)).mp h3, h4⟩

/-- **Theorem 1.3**, the last sentence: the same for data far from local equilibrium, if the flow expands. -/
theorem expanding_layer_theorem (H : CitedInputs) (HR : HomogeneousInputs) {p L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hp : 6 < p) (hU : IsExpandingFlow L₀ m B C₀ S U G X)
    {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) (hFU : ∀ x, gasState (F x) = S x) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ Λ > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f (fun z => F z.1 z.2) ∧
        (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g (fun z => F z.1 z.2) → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
        (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C) ∧
        (∀ t ≥ Λ * ε * |Real.log ε|, relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * ε)) ∧
        Tendsto (fun t => phaseNorm p (fun z => f t z - flowGas U t z)) atTop (𝓝 0) := by
  obtain ⟨⟨φ, hφ⟩, _⟩ := far_decay H HR hp hF
  obtain ⟨Λ, hΛ, α, hα, C, hC, h⟩ := layer_eps H HR hp hF hφ
  obtain ⟨ts, hts, h1⟩ := h 1 one_pos
  refine LayerAux.thm_expanding H hp hU hFU (by linarith : 0 < Λ) hα.1 hC (tL := ts) fun t₀ ht₀ => ?_
  obtain ⟨f, k1, k2, _, k4⟩ := h1 t₀ ht₀
  exact ⟨f, k1, fun t ht => (k2 t ht).1, k4⟩

end GasFollowsEuler
