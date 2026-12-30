-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.Homogeneous

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.ProfileAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- For data `F(x, ·)` far from local equilibrium the solutions `φ(τ, x, ·)` of the homogeneous equation exist for all times,
and they can be chosen as one measurable function of `(τ, x, v)`. This is the function `φ` in Theorem 1.1. -/
theorem layer_profile_exists (H : CitedInputs) (HR : HomogeneousInputs) {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ}
    (hF : IsFarDatum p L₀ F) :
    ∃ φ : ℝ → ℝ → Vec3 → ℝ, Measurable (fun q : (ℝ × ℝ) × Vec3 => φ q.1.1 q.1.2 q.2) ∧
      ∀ x, IsHomSolution p (fun τ => φ τ x) (F x) := by
  have hFm : ∀ x, Measurable (F x) := Profile.measurable_slice hF.meas
  -- the solutions for the data at the points of the set with the number `n`
  have hrel : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Profile.goodSet p F n, (∃ φ : ℝ → Vec3 → ℝ, IsHomSolution p φ (F x)) ∧
      ∀ φ : ℝ → Vec3 → ℝ, IsHomSolution p φ (F x) → ∀ t ≥ 0,
        weightedSupENNVel p (fun v => φ t v - (gasState (F x)).gas v) ≤ ENNReal.ofReal C := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨lam, hlam, C, hC, h⟩ := homogeneous_relaxation (p := p) (m := 1 / ((n : ℝ) + 1)) (B := (n : ℝ) + 1)
      (P := (n : ℝ) + 1) H HR hp (by positivity) (by linarith)
    refine ⟨C, by linarith, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h (F x) ⟨hFm x, hF.nonneg x, Profile.norm_le_of_ae hx.1⟩ hx.2 (hF.parallel x)
    refine ⟨h1, fun φ hφ t ht => (h2 φ hφ t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h3 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hlam.1])
    exact mul_le_of_le_one_right (by linarith) h3
  choose C hC0 hC using hrel
  have hex : ∀ x, ∃ φ : ℝ → Vec3 → ℝ, IsHomSolution p φ (F x) := fun x => by
    obtain ⟨n, hn⟩ := Profile.exists_goodSet hF x
    exact (hC n x hn).1
  choose ψ hψ using hex
  have hψ' := fun x => Profile.velSol_of_isHomSolution (hψ x)
  have hW : ∀ n, ∀ x ∈ Profile.goodSet p F n, ∀ t ≥ 0,
      weightedSupENNVel p (ψ x t) ≤ ENNReal.ofReal (2 * C n + ((n : ℝ) + 1)) := fun n x hx t ht =>
    Profile.norm_le_of_relax (hC0 n) (hψ' x) hx.1 ((hC n x hx).2 _ (hψ x)) ht
  have hW0 : ∀ n : ℕ, 0 ≤ 2 * C n + ((n : ℝ) + 1) := fun n => by have h := hC0 n; positivity
  -- one measurable function that agrees with all of them almost everywhere
  obtain ⟨Φ, hΦ, hΦψ⟩ := Profile.exists_measurable_version (ψ := fun (q : ℝ × ℝ) => ψ q.2 (max q.1 0))
    (fun q => by
      obtain ⟨n, hn⟩ := Profile.exists_goodSet hF q.2
      exact Profile.integrable_of_ae_bound (by linarith : 5 < p) (Profile.measurable_slice (hψ' q.2).meas _)
        (Profile.ae_of_norm_le (hW0 n) (hW n q.2 hn _ (le_max_right _ _))))
    (fun v r _ => Profile.measurable_ball_integral hp hψ' (Profile.measurableSet_goodSet hF.meas)
      (Profile.exists_goodSet hF) hW0 hW (Profile.tendsto_datum hp hF) _)
  obtain ⟨φ, hφ, h⟩ := Profile.exists_good_version hp hF.meas hψ' hΦ (fun x t ht => by
    have h := hΦψ (t, x)
    simpa only [max_eq_left ht] using h)
  exact ⟨φ, hφ, fun x => (h x).isHomSolution⟩

/-- The solution of the homogeneous equation is unique. -/
theorem layer_profile_unique {p : ℝ} (hp : 6 < p) {g₀ : Vec3 → ℝ} {φ ψ : ℝ → Vec3 → ℝ} (hφ : IsHomSolution p φ g₀)
    (hψ : IsHomSolution p ψ g₀) : ∀ t ≥ 0, φ t =ᵐ[volume] ψ t := by
  intro t ht
  exact Profile.velSol_unique hp (Profile.velSol_of_isHomSolution hφ) (Profile.velSol_of_isHomSolution hψ) ht

end GasFollowsEuler
