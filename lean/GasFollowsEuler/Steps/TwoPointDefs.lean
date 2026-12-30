-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoCorr

public import GasFollowsEuler.Steps.TwoPress

public import GasFollowsEuler.Steps.TwoFluxBound

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound (Section 10.3): definitions

The three errors of Proposition 10.2 and its claim at one point.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Definitions -/

/-- `𝖳 + θ̄ 𝔇` in (10.8): the right side of the balance of `𝓔 - 𝒞` without the term `-θ̄ 𝔇`. -/
noncomputable def pointT (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (δ₂ b ε t y : ℝ) (g : Vec3 → ℝ) : ℝ :=
  balance R t y g - (∫ v, Q g v * phiII R χ₁ χ₄ δ₂ b ε t y v) -
    ∫ v, g v * phiIIDeriv R χ₁ χ₄ δ₂ b ε t y (fun v => v 0 * dens g - massFlux g) v

/-- The gas is *near* the wave: `𝖾 ≤ κ₀`. -/
def NearWave (κ₀ : ℝ) (R : Ref) (t y : ℝ) (g : Vec3 → ℝ) : Prop := velEnt g (R.gas t y) ≤ κ₀

open scoped Classical in
/-- `𝔇^♯`: the production with the completed square if the gas is near and `𝔇(g) ≤ R^{-16}` in the units of its bulk, and `𝔇` else. -/
noncomputable def sharpProd (κ₀ : ℝ) (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (δ₂ b ε t y : ℝ) (g : Vec3 → ℝ) : ℝ≥0∞ :=
  if NearWave κ₀ R t y g ∧ entProd (bulkScale g) ≤ ENNReal.ofReal (radR b ε t ^ 16)⁻¹ then
    entProdCorr (R.θ t y) (phiII R χ₁ χ₄ δ₂ b ε t y) g
  else entProd g

/-- `𝖤₁` without the constant. The numbers `rs` and `zs` are bounds for `𝗋_*` and `|𝗋₀|` at the time `t`. -/
noncomputable def errOne (b ε t rs zs e : ℝ) : ℝ := (slopeA ε t ^ (3 / 2 : ℝ) + radR b ε t ^ 6 * rs + zs) * e

open scoped Classical in
/-- `𝖤₂` without the constant: the error of a dense gas. The number `bs` is a bound for `𝗋² / 𝖺` at the time `t`. -/
noncomputable def errTwo (κ₀ : ℝ) (R : Ref) (b ε t y bs : ℝ) (g : Vec3 → ℝ) : ℝ :=
  if NearWave κ₀ R t y g then 0 else (slopeA ε t ^ 2 + radR b ε t ^ 8 * bs) * (dens g ^ 2 * bulkRadius g)

open scoped Classical in
/-- `𝖤₃` without the constant: the error where the gas is near the wave. -/
noncomputable def errThree (κ₀ : ℝ) (R : Ref) (b ε t y : ℝ) (g : Vec3 → ℝ) : ℝ :=
  if NearWave κ₀ R t y g then
    (R.a t y ^ 2 * radR b ε t ^ 6 + R.rs ε t y + |R.r₀ t y|) * Real.sqrt (velEnt g (R.gas t y)) +
      R.a t y ^ 3 * radR b ε t ^ 12 + R.rs ε t y ^ 2 * radR b ε t ^ 6 + R.rs ε t y * R.a t y * radR b ε t ^ 3 +
      slopeA ε t ^ 2 * (R.a t y + R.rs ε t y)
  else 0

/-- The claim of Proposition 10.2 at one point. -/
def PointBound (c₃ C κ₀ : ℝ) (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (δ₂ b ε t y rs zs bs : ℝ) (g : Vec3 → ℝ) : Prop :=
  entProd g ≠ ⊤ → sharpProd κ₀ R χ₁ χ₄ δ₂ b ε t y g ≠ ⊤ ∧
    pointT R χ₁ χ₄ δ₂ b ε t y g - R.θ t y * (entProd g).toReal ≤
      -(c₃ * (sharpProd κ₀ R χ₁ χ₄ δ₂ b ε t y g).toReal) +
        C * (errOne b ε t rs zs (velEnt g (R.gas t y)) + errTwo κ₀ R b ε t y bs g + errThree κ₀ R b ε t y g)

/-- `rs`, `zs`, `bs` are bounds for `𝗋_*`, `|𝗋₀|` and `𝗋² / 𝖺` at the point `(t, y)`. In Section 10 they are the suprema over `y`. -/
structure ErrBounds (R : Ref) (ε t y rs zs bs : ℝ) : Prop where
  rs : R.rs ε t y ≤ rs
  zs : |R.r₀ t y| ≤ zs
  bs_nonneg : 0 ≤ bs
  bs : R.rr t y ^ 2 ≤ bs * R.a t y

end GasFollowsEuler
