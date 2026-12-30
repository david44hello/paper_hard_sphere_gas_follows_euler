-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

@[expose] public section

/-!
# Estimates for the gain term with Carleman's representation
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology

/-- Helper 1D exponential integral `∫₀^∞ exp(-c u) du = 1 / c` for `c > 0`. -/
lemma lintegral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * u))) = ENNReal.ofReal (1 / c) := by
  let F : ℝ → ℝ := fun u => -(1 / c) * Real.exp (-c * u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -c * s) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    convert (h1.exp).const_mul (-(1 / c)) using 1
    field_simp
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => c * u) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    have h2 : Tendsto (fun u : ℝ => Real.exp (-(c * u))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have hF : F = fun u => -(1 / c) * Real.exp (-(c * u)) := by
      ext u; simp [F, neg_mul]
    rw [hF]; simpa using h2.const_mul (-(1 / c))
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
      (fun u hu => hderiv u (le_of_lt hu))
      (fun u _ => (Real.exp_pos _).le) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => (Real.exp_pos _).le)]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 0 le_rfl).continuousAt.continuousWithinAt
    (fun u hu => hderiv u (le_of_lt hu)) hint htend
  rw [hval]
  simp [F]

lemma measurable_ang : Measurable ang := by
  unfold ang angR
  fun_prop

end BoltzmannRelaxation
