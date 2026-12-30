-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Global

public import GasFollowsEuler.Steps.MeansAuxSeq

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **Proposition 4.5:** the gas converges to the reference in the mean over bounded intervals. -/
theorem means_converge (H : CitedInputs) {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B)
    (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    Tendsto (fun t => ⨆ a : ℝ, ∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |f t z - refGas F y t z|)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hcon
  have hfr := (Filter.not_eventually.mp hcon).and_eventually (eventually_ge_atTop t₀)
  obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently hfr
  have hex : ∀ n, ∃ a : ℝ, ε < ∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |f (t n) z - refGas F y (t n) z|) :=
    fun n => lt_iSup_iff.mp (not_le.mp (hbad n).1)
  choose a ha using hex
  obtain ⟨φ, -, hlim⟩ := MeansAux.mean_limit (a := a) H hp hf Λ (fun n => (hbad n).2) ht
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact absurd (ha (φ n)) (not_lt.mpr hn.le)

end GasFollowsEuler
