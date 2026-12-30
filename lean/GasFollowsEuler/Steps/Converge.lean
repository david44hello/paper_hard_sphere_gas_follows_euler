-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Means

import GasFollowsEuler.Steps.ConvergeAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation ConvergeAux

open scoped ENNReal Topology

/-- **Proposition 4.6:** the convergence is uniform in space, in the norm of the solution. -/
theorem norm_converges (H : CitedInputs) {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B)
    (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    Tendsto (fun t => phaseNorm p (fun z => f t z - refGas F y t z)) atTop (𝓝 0) := by
  have ht₀ : 0 < t₀ := lt_of_lt_of_le one_pos hf.t₀_ge
  obtain ⟨m', B', A, K', E, S, g, d, J, hm', hB', hA, hK, hE, hD, hd⟩ := tracks_lineData H hp hm hB hf
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
  obtain ⟨a₀, ha₀, h⟩ := decay_all H hp hm' hB' hA hK hE ht₀ hD he
  filter_upwards [eventually_ge_atTop a₀] with t ht
  refine le_trans (phaseNorm_le_of_ae ?_) heε
  filter_upwards [h t ht] with z hz
  rwa [← hd t (ha₀.trans ht) z]

end GasFollowsEuler
