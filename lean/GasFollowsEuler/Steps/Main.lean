-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Converge

public import GasFollowsEuler.Steps.Space

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma main_inBox {m B : ℝ} {S : State} (hS : S.InBox m B) :
    S.InBox (min m 1) (max B 1) := by
  obtain ⟨hρ, hρ', hu, hθ, hθ'⟩ := hS
  exact ⟨(min_le_left m 1).trans hρ, hρ'.trans (le_max_left B 1),
    hu.trans (le_max_left B 1), (min_le_left m 1).trans hθ,
    hθ'.trans (le_max_left B 1)⟩

private lemma main_solution_restrict {p t₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) (T : ℝ) :
    IsSolution 1 p t₀ (Icc t₀ T) f f₀ where
  meas := hf.meas
  nonneg := fun t ht => hf.nonneg t ht.1
  bounded := fun s hs => hf.bounded s hs.1
  init := hf.init
  mild := by
    filter_upwards [hf.mild] with z hz
    intro t ht
    exact hz t ht.1

private lemma main_solution_unique {p t₀ : ℝ} (hp : 6 < p)
    {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀)
    (hg : IsSolution 1 p t₀ (Ici t₀) g f₀) :
    ∀ t ≥ t₀, g t =ᵐ[volume] f t := by
  intro t ht
  exact solution_unique hp ht (main_solution_restrict hg t)
    (main_solution_restrict hf t) t ⟨ht, le_rfl⟩

private lemma main_ae_le_phaseNorm (p : ℝ) (g : Phase → ℝ) :
    ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := by
  unfold phaseNorm
  apply ae_le_essSup
  exact ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩

private lemma main_phaseNorm_triangle (p : ℝ) (f g h : Phase → ℝ) :
    phaseNorm p (fun z => f z - h z) ≤
      phaseNorm p (fun z => f z - g z) + phaseNorm p (fun z => g z - h z) := by
  unfold phaseNorm
  apply essSup_le_of_ae_le
  case hfbdd =>
    exact ⟨⊥, fun _ _ => bot_le⟩
  filter_upwards [main_ae_le_phaseNorm p (fun z => f z - g z),
    main_ae_le_phaseNorm p (fun z => g z - h z)] with z hz₁ hz₂
  have hw : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos z.2).le p
  calc
    ENNReal.ofReal (ang z.2 ^ p * |f z - h z|) ≤
        ENNReal.ofReal (ang z.2 ^ p * (|f z - g z| + |g z - h z|)) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (abs_sub_le (f z) (g z) (h z)) hw)
    _ = ENNReal.ofReal (ang z.2 ^ p * |f z - g z|) +
        ENNReal.ofReal (ang z.2 ^ p * |g z - h z|) := by
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg hw (abs_nonneg _))
        (mul_nonneg hw (abs_nonneg _))]
    _ ≤ _ := add_le_add hz₁ hz₂

private lemma main_wave_converges (H : CitedInputs) {c : RefConst}
    {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B)
    (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) := by
  have h₁ := norm_converges H hp hm hB hf
  have h₂ := space_converges hp hm hB hf h₁
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum ?_ ?_
  · intro t
    exact bot_le
  · intro t
    exact main_phaseNorm_triangle p (f t) (refGas F y t) (waveGas L R t)

/-- **Theorem 1.4**, with the last sentence of the theorem: the time `t_*` and the bound depend only on `p`, `P`, `h` and
on a compact set (a box) that contains the states of the wave. -/
theorem rarefaction_survives (H : CitedInputs) {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P) (hh : 0 < h) :
    ∃ ts ≥ (1 : ℝ), ∃ W : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B →
      (midState L R).InBox m B → ∀ t₀ ≥ ts, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (waveGas L R t₀) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) g f₀ → ∀ t ≥ t₀, g t =ᵐ[volume] f t) ∧
            (∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) := by
  have hm' : 0 < min m 1 := lt_min hm zero_lt_one
  have hm1' : min m 1 ≤ 1 := min_le_right _ _
  have hB' : 1 ≤ max B 1 := le_max_right _ _
  have hP' : 1 ≤ max P 1 := le_max_right _ _
  obtain ⟨c, K, ts, W, H₂, _, hts, _, hglobal⟩ :=
    global_solution H hp hm' hm1' hB' hP' hh.le
  refine ⟨ts, hts, W, ?_⟩
  intro L R hconn hL hR hM t₀ ht₀ f₀ hmeas hnonneg hnorm hent
  have hnorm' : phaseNorm p f₀ ≤ ENNReal.ofReal (max P 1) :=
    hnorm.trans (ENNReal.ofReal_le_ofReal (le_max_left P 1))
  obtain ⟨F, y, f, hf⟩ :=
    hglobal L R hconn (main_inBox hL) (main_inBox hR) (main_inBox hM)
      t₀ ht₀ f₀ hmeas hnonneg hnorm' hent
  refine ⟨f, hf.sol, ?_, hf.norm, main_wave_converges H hp hm' hB' hf⟩
  intro g hg
  exact main_solution_unique hp hf.sol hg

end GasFollowsEuler
