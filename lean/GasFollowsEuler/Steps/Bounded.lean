-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.EntropyBound

public import GasFollowsEuler.Steps.NormBound

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.Tail

public import GasFollowsEuler.Steps.LinInverse

public import GasFollowsEuler.Steps.BoundedAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **Proposition 4.4 for an arbitrary expanding reference:** if at the beginning the weighted entropy is at most `h₁`, there is a
solution up to the time up to which the reference is given, and the bounds do not depend on this time. -/
theorem bounded_solution (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ l₁ > (1 : ℝ), ∀ c : RefConst, c.Good → c.l₀ ≤ l₁ → ∀ P ≥ (1 : ℝ), ∀ h₁ ≥ (0 : ℝ), ∃ ts ≥ (1 : ℝ), ∃ W ≥ (1 : ℝ),
      ∀ (t₀ T x₀ : ℝ) (F : Ref) (r : ℝ → ℝ → ℝ) (f₀ : Phase → ℝ) (y₀ : ℝ → ℝ), ts ≤ t₀ → t₀ ≤ T →
        IsRef c t₀ T F F.a r → Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P →
        y₀ x₀ = 0 → (∀ x x', y₀ x' - y₀ x = ∫ q in x..x', dens (fun v => f₀ (q, v))) →
        (∫⁻ z : Phase, ENNReal.ofReal (F.θ t₀ (y₀ z.1) * relDensity (f₀ z) (F.gas t₀ (y₀ z.1) z.2))) ≤ ENNReal.ofReal h₁ →
          ∃ (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ), IsSolution 1 p t₀ (Icc t₀ T) f f₀ ∧ IsMassCoord t₀ x₀ (Icc t₀ T) f y ∧
            ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W ∧
              weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 1) := by
  obtain ⟨l₁, hl₁, hap⟩ := Bounded.apriori H hp
  refine ⟨l₁, hl₁, fun c hc hcl P hP h₁ hh₁ => ?_⟩
  obtain ⟨C₄, hC₄, hloc⟩ := local_existence hp
  obtain ⟨Ψ, hΨ, χ₁, χ₄, β, C, ts, hts, hap⟩ := hap c hc hcl h₁ hh₁ P hP C₄ hC₄
  obtain ⟨τ, hτ, hloc⟩ := hloc Ψ (hP.trans hΨ)
  refine ⟨ts, hts, C₄ * Ψ, one_le_mul_of_one_le_of_one_le hC₄ (hP.trans hΨ), ?_⟩
  intro t₀ T x₀ F r f₀ y₀ ht₀ hT hF hm₀ hpos hn₀ hy₀ hy₀' hE₀
  have hstart : ∀ T' ∈ Icc t₀ T, ∀ (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ), IsSolution 1 p t₀ (Icc t₀ T') f f₀ →
      IsMassCoord t₀ x₀ (Icc t₀ T') f y → weightedEnt F y f t₀ ≤ ENNReal.ofReal h₁ := fun T' hT' f y hf hy =>
    (Bounded.weightedEnt_start hT'.1 F hf hy hy₀ hy₀').trans_le hE₀
  obtain ⟨f, hf, hfn⟩ := Bounded.exists_upto (Ψ := Ψ) (W := C₄ * Ψ) hp hτ hT hm₀ hpos
    (hn₀.trans (ENNReal.ofReal_le_ofReal hΨ)) hloc (by
      intro T' hT' f hf hfn
      obtain ⟨y, hy⟩ := exists_massCoord (x₀ := x₀) hp hT'.1 hf
      exact (hap t₀ T' x₀ F r f f₀ y ht₀ hT'.1 (Bounded.isRef_mono hT'.2 hF) hf hfn hy
        (hstart T' hT' f y hf hy) hn₀).1)
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := x₀) hp hT hf
  have h := hap t₀ T x₀ F r f f₀ y ht₀ hT hF hf hfn hy (hstart T ⟨hT, le_rfl⟩ f y hf hy) hn₀
  exact ⟨f, y, hf, hy, fun t ht => ⟨hfn t ht, h.2.1 t ht⟩⟩

end GasFollowsEuler
