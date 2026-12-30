-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeanFlow

public import GasFollowsEuler.Steps.Mirror

public import GasFollowsEuler.Steps.Profile

public import GasFollowsEuler.Steps.HomInput

public import GasFollowsEuler.Steps.Cited

public import GasFollowsEuler.Steps.Layer

public import GasFollowsEuler.Steps.ExpandingMain

public import GasFollowsEuler.Steps.TwoDefs

public import GasFollowsEuler.Steps.TwoAge

public import GasFollowsEuler.Steps.TwoLimit

public import GasFollowsEuler.Steps.TwoMirror

@[expose] public section

/-!
# The main theorems

One theorem for each main result of the paper, with its number there. They have no hypotheses besides the ones in the paper: the
results of others that the paper cites are proved in this library too.
-/

namespace GasFollowsEuler.Results

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **Theorem 1.1.** The limit to the equations of Euler for data that may be far from every Maxwellian at each point. The function
`φ(τ, x, ·)` is the solution of the homogeneous equation with the datum `F(x, ·)`. It exists and is unique. After an initial
layer of the order `ε |log ε|` the gas follows the flow, uniformly in space and in the norm `‖·‖_p`. -/
theorem theorem_1_1 {p T L₀ : ℝ} (hp : 6 < p) {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) (hFU : ∀ x, gasState (F x) = U 0 x) :
    ∃ φ : ℝ → ℝ → Vec3 → ℝ, Measurable (fun q : (ℝ × ℝ) × Vec3 => φ q.1.1 q.1.2 q.2) ∧
      (∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) ∧
      (∀ x, ∀ ψ : ℝ → Vec3 → ℝ, IsHomSolution p ψ (F x) → ∀ τ ≥ 0, ψ τ =ᵐ[volume] φ τ x) ∧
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
  have HR := homogeneousInputs_of_companion companionInputs
  obtain ⟨φ, hφm, hφ⟩ := layer_profile_exists citedInputs HR hp hF
  exact ⟨φ, hφm, hφ, fun x ψ hψ => layer_profile_unique hp hψ (hφ x), layer_theorem citedInputs HR hp hU hF hFU hφm hφ⟩

/-- **Theorem 1.2.** Rough disturbances of a smooth flow, whose relative entropy is at most `h ε`. -/
theorem theorem_1_2 {p P h T L₀ : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h)
    (hU : IsSmoothFlow T L₀ U) :
    ∃ ε₀ > (0 : ℝ), ∃ C : ℝ,
      (∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
          ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) g f₀ → ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f t) ∧
            ∀ t ∈ Icc 0 T, phaseNorm p (f t) ≤ ENNReal.ofReal C ∧
              relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * ε)) ∧
      ∀ κ > (0 : ℝ), ∃ C' : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
        IsSolution ε p 0 (Icc 0 T) f f₀ →
          ∃ Bad : Set ℝ, MeasurableSet Bad ∧ volume Bad ≤ ENNReal.ofReal (C' * ε) ∧
            ∀ t ∈ Icc 0 T, t ∉ Bad → phaseNorm p (fun z => f t z - flowGas U t z) ≤ ENNReal.ofReal κ :=
  smooth_flow_survives citedInputs hp hP hh hU

/-- **Theorem 1.3.** For the datum `S` of an expanding flow there is exactly one flow `U`, it is smooth for all times, and the gas
follows it for all times: first for all data whose entropy relative to the flow is at most `h ε`, then for data that may be
far from every Maxwellian at each point. -/
theorem theorem_1_3 {L₀ : ℝ} {S : ℝ → State}
    (hS : IsExpandingDatum L₀ S) :
    ∃ U : ℝ → ℝ → State, U 0 = S ∧ (∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U) ∧
      (∀ (V : ℝ → ℝ → State) (T L : ℝ), IsSmoothFlow T L V → V 0 = S → ∀ t ∈ Icc 0 T, V t = U t) ∧
      (∀ p P h : ℝ, 6 < p → 0 < P → 0 < h →
        ∃ ε₀ > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
          phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
            ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f f₀ ∧
              (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
              (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C ∧ relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * ε)) ∧
              Tendsto (fun t => phaseNorm p (fun z => f t z - flowGas U t z)) atTop (𝓝 0)) ∧
      ∀ (p : ℝ) (F : ℝ → Vec3 → ℝ), 6 < p → IsFarDatum p L₀ F → (∀ x, gasState (F x) = S x) →
        ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ Λ > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
          ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f (fun z => F z.1 z.2) ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g (fun z => F z.1 z.2) → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
            (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C) ∧
            (∀ t ≥ Λ * ε * |Real.log ε|, relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * ε)) ∧
            Tendsto (fun t => phaseNorm p (fun z => f t z - flowGas U t z)) atTop (𝓝 0) := by
  have HR := homogeneousInputs_of_companion companionInputs
  obtain ⟨m, B, C, U, G, X, hU⟩ := expanding_flow_exists hS
  refine ⟨U, hU.init, hU.flow, ?_, fun p P h hp hP hh => expanding_flow_survives citedInputs hp hP hh hU,
    fun p F hp hF hFS => expanding_layer_theorem citedInputs HR hp hU hF hFS⟩
  intro V T L hV hV0
  obtain ⟨L', hU'⟩ := hU.flow T hV.T_pos
  exact smooth_flow_unique citedInputs hV hU' (hV0.trans hU.init.symm)

/-- **Theorem 1.4.** Rarefaction waves of any strength survive disturbances of any size, once they are old enough. The time `t_*`
and the bound depend only on `p`, `P`, `h` and on a compact set (a box) that contains the states of the wave. -/
theorem theorem_1_4 {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P) (hh : 0 < h) :
    ∃ ts ≥ (1 : ℝ), ∃ W : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B →
      (midState L R).InBox m B → ∀ t₀ ≥ ts, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (waveGas L R t₀) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) g f₀ → ∀ t ≥ t₀, g t =ᵐ[volume] f t) ∧
            (∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) :=
  rarefaction_survives citedInputs hp hm hP hh

/-- **Corollary 1.5.** Weak waves need not be old: the wave may start from a jump. -/
theorem corollary_1_5 {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P) (hh : 0 < h) :
    ∃ δ₀ > (0 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → waveStrength L R ≤ δ₀ →
      ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P →
        relEnt f₀ (jumpGas L R) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
            (∃ W : ℝ, ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) :=
  weak_wave_survives citedInputs hp hm hP hh

/-- **Corollary 1.6**, the first part: Theorem 1.4 holds for a gas that flows away from a mirror. -/
theorem corollary_1_6 {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P) (hh : 0 < h) :
    ∃ ts ≥ (1 : ℝ), ∃ W : ℝ, ∀ S : State, S.InBox m B → (midState S.mirror S).InBox m B → 0 < S.u → S.u < 3 * S.sound →
      ∀ t₀ ≥ ts, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        mirrorNorm p f₀ ≤ ENNReal.ofReal P → mirrorEnt f₀ (waveGas S.mirror S t₀) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolution p t₀ f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolution p t₀ g f₀ →
              ∀ t ≥ t₀, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            (∀ t ≥ t₀, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => mirrorNorm p (fun z => f t z - waveGas S.mirror S t z)) atTop (𝓝 0) :=
  mirror_wave_survives citedInputs hp hm hP hh

/-- **Corollary 1.6**, the second part: if the gas far away flows slowly, the wave need not be old. -/
theorem corollary_1_6_slow {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P) (hh : 0 < h) :
    ∃ δ₀ > (0 : ℝ), ∀ S : State, S.InBox m B → 0 < S.u → S.u ≤ δ₀ →
      ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → mirrorNorm p f₀ ≤ ENNReal.ofReal P →
        mirrorEnt f₀ (fun z => S.gas z.2) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolution p 0 f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolution p 0 g f₀ →
              ∀ t ≥ 0, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            (∃ W : ℝ, ∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => mirrorNorm p (fun z => f t z - waveGas S.mirror S t z)) atTop (𝓝 0) :=
  mirror_weak_wave_survives citedInputs hp hm hP hh

/-- The sentence after **Theorem 1.2**: over a bounded interval of `x` the gas and the flow differ in the mean by at most a
constant times `ε^{1/2}`. -/
theorem theorem_1_2_mean {p P h T L₀ a b : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h)
    (hU : IsSmoothFlow T L₀ U) :
    ∃ ε₀ > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
        IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
          ∫⁻ z in Icc a b ×ˢ (univ : Set Vec3), ENNReal.ofReal |f t z - flowGas U t z| ≤
            ENNReal.ofReal (C * ε ^ (1 / 2 : ℝ)) :=
  smooth_flow_in_mean citedInputs hp hP hh hU

/-- **Proposition 5.5.** The entropy relative to the wave in Theorem 1.4 stays bounded for all times, and so the gas is near the
wave in the mean, with a rate. The constant depends only on `p` and on a compact set (a box) with the states of the wave. -/
theorem proposition_5_5 {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) :
    ∃ C : ℝ, ∀ P h : ℝ, 0 < P → 0 < h → ∃ ts ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B →
      R.InBox m B → (midState L R).InBox m B → ∀ t₀ ≥ ts, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ →
        (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (waveGas L R t₀) ≤ ENNReal.ofReal h →
          IsSolution 1 p t₀ (Ici t₀) f f₀ → ∀ t ≥ t₀,
            relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal (C * (h + 1)) ∧
            ∀ K' ≥ (1 : ℝ), ∫⁻ z in Icc (-(K' * t)) (K' * t) ×ˢ (univ : Set Vec3), ENNReal.ofReal |f t z - waveGas L R t z| ≤
              ENNReal.ofReal (C * ((h + 1) * K' * t) ^ (1 / 2 : ℝ)) :=
  wave_in_mean citedInputs hp hm

/-! ### Data with finite entropy (Part II of the paper) -/

/-- **Theorem 1.10.** Rarefaction waves of any strength and of any age `t₀ ≥ 0` absorb every disturbance with a finite norm and a
finite entropy. For `t₀ = 0` the wave is the jump. The constant in the bound for the entropy depends only on a compact set (a
box) that contains the states of the waves. -/
theorem theorem_1_10 {m B : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ p > (6 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ < ⊤ → relEnt f₀ (agedGas L R t₀) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) g f₀ → ∀ t ≥ t₀, g t =ᵐ[volume] f t) ∧
            (∃ W : ℝ, ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) ∧
            ∀ t ≥ t₀, 0 < t → relEnt (f t) (waveGas L R t) ≤
              ENNReal.ofReal C * (relEnt f₀ (agedGas L R t₀) + 1) :=
  age_theorem citedInputs hm

/-- The remark after **Theorem 1.10**: the bound for the norm of the solution depends only on `p`, on the compact set (a box) and on
bounds for the norm and for the entropy of the datum, but not on the age `t₀`. -/
theorem theorem_1_10_norm {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (P h : ℝ) :
    ∃ W : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ t₀ ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
          IsSolution 1 p t₀ (Ici t₀) f f₀ → ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W :=
  age_theorem_norm citedInputs hp hm P h

/-- **Theorem 1.11** for the rarefaction waves that start from a jump. The bound holds for all times, and the constant depends only
on a compact set (a box) that contains the states of the waves. -/
theorem theorem_1_11_waves {m B : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ < ⊤ → relEnt f₀ (agedGas L R 0) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
            ∀ t ≥ 0, relEnt (f t) (agedGas L R t) ≤
              ENNReal.ofReal C * (relEnt f₀ (agedGas L R 0) + ENNReal.ofReal ε) :=
  limit_waves citedInputs hm

/-- **Theorem 1.11** for an expanding flow `U`. By Theorem 1.3 there is exactly one such flow for each datum `U 0`. The constant
depends only on the flow. -/
theorem theorem_1_11_flow {L₀ : ℝ} {U : ℝ → ℝ → State} (hS : IsExpandingDatum L₀ (U 0))
    (hU : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U) :
    ∃ C : ℝ, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ < ⊤ → relEnt f₀ (flowGas U 0) < ⊤ →
        ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
          ∀ t ≥ 0, relEnt (f t) (flowGas U t) ≤
            ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) :=
  limit_flow citedInputs hS hU

/-- **Corollary 11.2 (i).** A gas that flows away from a mirror, `0 < u₊ < 3 c₊`: first Theorem 1.10, then the part of Theorem 1.11
on the waves. Above the mirror the jump `agedGas S.mirror S 0` is the Maxwellian `M₊` of the gas far away. -/
theorem corollary_11_2_mirror {m B : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ S : State, S.InBox m B → (midState S.mirror S).InBox m B → 0 < S.u → S.u < 3 * S.sound →
      (∀ p > (6 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        mirrorNorm p f₀ < ⊤ → mirrorEnt f₀ (agedGas S.mirror S t₀) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolutionEps 1 p t₀ f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolutionEps 1 p t₀ g f₀ →
              ∀ t ≥ t₀, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            (∃ W : ℝ, ∀ t ≥ t₀, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => mirrorNorm p (fun z => f t z - waveGas S.mirror S t z)) atTop (𝓝 0) ∧
            ∀ t ≥ t₀, 0 < t → mirrorEnt (f t) (waveGas S.mirror S t) ≤
              ENNReal.ofReal C * (mirrorEnt f₀ (agedGas S.mirror S t₀) + 1)) ∧
      ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        mirrorNorm p f₀ < ⊤ → mirrorEnt f₀ (fun z => S.gas z.2) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolutionEps ε p 0 f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolutionEps ε p 0 g f₀ →
              ∀ t ≥ 0, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            ∀ t ≥ 0, mirrorEnt (f t) (agedGas S.mirror S t) ≤
              ENNReal.ofReal C * (mirrorEnt f₀ (fun z => S.gas z.2) + ENNReal.ofReal ε) :=
  mirror_theorem citedInputs hm

/-- **Corollary 11.2 (ii)** for the rarefaction waves: every solution in Theorem 1.11 is bounded in `‖·‖_p` for all times and
converges to the wave, uniformly in `x`. -/
theorem corollary_11_2_waves {p ε : ℝ} (hp : 6 < p) (hε : ε ∈ Ioc (0 : ℝ) 1) {L R : State}
    (hLR : RarefactionConnected L R) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (he : relEnt f₀ (agedGas L R 0) < ⊤) (hf : IsSolution ε p 0 (Ici 0) f f₀) :
    (∃ W : ℝ, ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
      Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) :=
  converge_waves citedInputs hp hε hLR hm h0 hn he hf

/-- **Corollary 11.2 (ii)** for an expanding flow: every solution in Theorem 1.11 is bounded in `‖·‖_p` for all times and converges to
the flow, uniformly in `x`. -/
theorem corollary_11_2_flow {p ε L₀ : ℝ} (hp : 6 < p) (hε : ε ∈ Ioc (0 : ℝ) 1) {U : ℝ → ℝ → State}
    (hS : IsExpandingDatum L₀ (U 0)) (hU : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤) (he : relEnt f₀ (flowGas U 0) < ⊤)
    (hf : IsSolution ε p 0 (Ici 0) f f₀) :
    (∃ W : ℝ, ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
      Tendsto (fun t => phaseNorm p (fun z => f t z - flowGas U t z)) atTop (𝓝 0) :=
  converge_flow citedInputs hp hε hS hU hm h0 hn he hf

end GasFollowsEuler.Results
