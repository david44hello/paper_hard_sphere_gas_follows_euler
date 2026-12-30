-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions

@[expose] public section
set_option autoImplicit false

/-! Density, velocity and temperature, the norm, the relative entropy, solutions, states of the gas, and the centered wave. -/

namespace GasFollowsEuler

open MeasureTheory Set BoltzmannRelaxation

open scoped ENNReal

/-- The unit vector in the direction of the `x`-axis. -/
noncomputable def e1 : Vec3 := stdBasis 0

/-- The density `ρ = ∫ g dv`. -/
noncomputable def dens (g : Vec3 → ℝ) : ℝ := ∫ v, g v

/-- The flux of mass `ρ u = ∫ v₁ g dv`. -/
noncomputable def massFlux (g : Vec3 → ℝ) : ℝ := ∫ v, v 0 * g v

/-- The mean velocity `U = ρ⁻¹ ∫ v g dv`. -/
noncomputable def meanV (g : Vec3 → ℝ) : Vec3 := (dens g)⁻¹ • ∫ v, g v • v

/-- The temperature `θ = (3 ρ)⁻¹ ∫ |v - U|² g dv`. -/
noncomputable def tempV (g : Vec3 → ℝ) : ℝ := (3 * dens g)⁻¹ * ∫ v, ‖v - meanV g‖ ^ 2 * g v

/-- The density `h[a|b] = a log (a / b) - a + b` of the relative entropy. -/
noncomputable def relDensity (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

/-- The entropy production `𝔇(g) = ¼ ∫ |v - w| (g'g'_* - g g_*) log (g'g'_* / (g g_*))`. -/
noncomputable def entProd (g : Vec3 → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * dissipTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb

/-- The phase space `ℝ × ℝ³` of a gas whose state depends on one space variable. -/
abbrev Phase := ℝ × Vec3

/-- `sup_x ‖g(x, ·)‖_p = ess sup ⟨v⟩^p |g(x, v)|`. -/
noncomputable def phaseNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume

/-- The relative entropy `H(f | g) = ∫∫ (f log (f / g) - f + g) dv dx`. Its integrand is not negative. -/
noncomputable def relEnt (f g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (relDensity (f z) (g z))

/-- `f` is a solution of `∂_t f + v₁ ∂_x f = ε⁻¹ Q(f, f)` for the times in `I`, with the datum `f₀` at the time `t₀`:
it is measurable and not negative, bounded in `‖·‖_p` on bounded time intervals, and along almost every free path
`(t, x + (t - t₀) v₁, v)` it is the integral of its derivative `ε⁻¹ Q(f, f)`. -/
structure IsSolution (ε p t₀ : ℝ) (I : Set ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ∈ I, ∀ z, 0 ≤ f t z
  bounded : ∀ T ∈ I, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume] f₀
  mild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ I,
    IntervalIntegrable (fun s => Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2) volume t₀ t ∧
    f t (z.1 + (t - t₀) * z.2 0, z.2) =
      f t₀ z + ε⁻¹ * ∫ s in t₀..t, Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2

/-- A state of the gas: density, velocity in the direction of the `x`-axis, and temperature. -/
@[ext] structure State where
  ρ : ℝ
  u : ℝ
  θ : ℝ

namespace State

/-- The Maxwellian of a state. -/
noncomputable def gas (S : State) : Vec3 → ℝ := maxwellian S.ρ (S.u • e1) S.θ

/-- The speed of sound `c = (5 θ / 3)^{1/2}`. -/
noncomputable def sound (S : State) : ℝ := Real.sqrt (5 / 3 * S.θ)

/-- The state lies in the box of all states with density and temperature in `[m, B]` and velocity in `[-B, B]`. -/
def InBox (m B : ℝ) (S : State) : Prop :=
  m ≤ S.ρ ∧ S.ρ ≤ B ∧ |S.u| ≤ B ∧ m ≤ S.θ ∧ S.θ ≤ B

end State

/-- The speed of sound of the constant state between the two rarefaction waves that connect `L` with `R`. -/
noncomputable def midSound (L R : State) : ℝ := (L.sound + R.sound) / 2 - (R.u - L.u) / 6

/-- The state on the isentrope of `L` with the speed of sound `c` and the velocity `u`. -/
noncomputable def isentropic (L : State) (c u : ℝ) : State where
  ρ := L.ρ * (c / L.sound) ^ 3
  u := u
  θ := 3 / 5 * c ^ 2

/-- The constant state between the two waves. -/
noncomputable def midState (L R : State) : State :=
  isentropic L (midSound L R) (L.u + 3 * (L.sound - midSound L R))

/-- The equations of Euler with the adiabatic exponent `5/3` connect `L` at `-∞` with `R` at `+∞` by a rarefaction wave
of the first family, by one of the third family, or by both with a constant state between them, without vacuum: the
entropy is the same, and the state in the middle has a positive speed of sound that is at most the ones of `L` and `R`. -/
structure RarefactionConnected (L R : State) : Prop where
  ρL : 0 < L.ρ
  θL : 0 < L.θ
  ρR : 0 < R.ρ
  θR : 0 < R.θ
  entropy : L.θ * L.ρ ^ (-(2 / 3) : ℝ) = R.θ * R.ρ ^ (-(2 / 3) : ℝ)
  noVacuum : 0 < midSound L R
  first : midSound L R ≤ L.sound
  third : midSound L R ≤ R.sound

/-- The speed of sound in the wave of the first family at `ξ = x / t`: there `u - c = ξ` and `u + 3 c` is constant. -/
noncomputable def fanSound₁ (L R : State) (ξ : ℝ) : ℝ :=
  max (midSound L R) (min L.sound ((L.u + 3 * L.sound - ξ) / 4))

/-- The speed of sound in the wave of the third family at `ξ = x / t`: there `u + c = ξ` and `u - 3 c` is constant. -/
noncomputable def fanSound₃ (L R : State) (ξ : ℝ) : ℝ :=
  max (midSound L R) (min R.sound ((ξ - R.u + 3 * R.sound) / 4))

/-- The centered wave as a function of `ξ = x / t`. -/
noncomputable def centeredWave (L R : State) (ξ : ℝ) : State :=
  isentropic L (fanSound₁ L R ξ + fanSound₃ L R ξ - midSound L R)
    (L.u + 3 * (L.sound - fanSound₁ L R ξ) + 3 * (fanSound₃ L R ξ - midSound L R))

/-- `M^R(x / t, v)`, the Maxwellian of the centered wave. -/
noncomputable def waveGas (L R : State) (t : ℝ) (z : Phase) : ℝ := (centeredWave L R (z.1 / t)).gas z.2

namespace Ref

end Ref

end GasFollowsEuler
