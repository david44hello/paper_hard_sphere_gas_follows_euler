-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Global

import GasFollowsEuler.Steps.SpaceAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation ConvergeAux SpaceAux

open scoped ENNReal Topology

/-- **Lemma 4.7:** the reference, which is given in the mass coordinate of the gas, converges to the centered wave. -/
theorem space_converges {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B)
    (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀)
    (hconv : Tendsto (fun t => phaseNorm p (fun z => f t z - refGas F y t z)) atTop (𝓝 0)) :
    Tendsto (fun t => phaseNorm p (fun z => refGas F y t z - waveGas L R t z)) atTop (𝓝 0) := by
  obtain ⟨m', hm', B', hB', hb1, hb2, hclose⟩ := states_close hp hm hB hf hconv
  obtain ⟨C, hC, hdist⟩ := box_gas_dist hm' hB' p (by linarith)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
  obtain ⟨a, ha, h⟩ := hclose (e / C) (by positivity)
  filter_upwards [eventually_ge_atTop a] with t ht
  refine le_trans (phaseNorm_le_of_ae (Eventually.of_forall fun z => ?_)) heε
  have h1 := hdist (F.state t (y t z.1)) (centeredWave L R (z.1 / t)) (hb1 t (ha.trans ht) _) (hb2 _) z.2
  calc ang z.2 ^ p * |refGas F y t z - waveGas L R t z|
      ≤ C * stateDist (F.state t (y t z.1)) (centeredWave L R (z.1 / t)) := h1
    _ ≤ C * (e / C) := mul_le_mul_of_nonneg_left (h t ht z.1) hC.le
    _ = e := by field_simp

end GasFollowsEuler
