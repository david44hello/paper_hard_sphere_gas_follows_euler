-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPoint

public import GasFollowsEuler.Steps.TwoDense

public import GasFollowsEuler.Steps.EntropyCutoff

public import GasFollowsEuler.Steps.EntropyCrude

public import GasFollowsEuler.Steps.Cited

import GasFollowsEuler.Steps.TwoBalanceAuxD

import GasFollowsEuler.Steps.TwoBalanceAuxE

import GasFollowsEuler.Steps.TwoBalanceAuxH

import GasFollowsEuler.Steps.TwoBalanceAuxI

import GasFollowsEuler.Steps.TwoBalanceAuxK

import Mathlib.Tactic

@[expose] public section

/-!
# The entropy stays bounded (Proposition 9.5, proof in Section 10.4)

No bound for the norm enters the constants. That the norm is finite on compact time intervals serves only to know that all
integrals converge.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The balance -/

/-- `𝒞(t) = ∫∫ f φ dv dx`. -/
noncomputable def corrInt (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (δ₂ b ε : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  ∫ z : Phase, f t z * phiII R χ₁ χ₄ δ₂ b ε t (y t z.1) z.2

/-- The crude bound of Part I (`entropy_crude`) for an admissible reference: on a compact time interval the entropy and the total
entropy production are finite, and the entropy does not jump upwards. The constant `K` may depend on everything. -/
theorem adm_crude {c : RefList} (hc : c.Good) {δ₁ ε p t₀ T x₀ : ℝ} {J : Set ℝ} {R : Ref} (hR : IsAdmRef c δ₁ ε J R) (hp : 6 < p)
    (hT : t₀ ≤ T) (hJ : Icc t₀ T ⊆ J) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y) (h0 : weightedEnt R y f t₀ < ⊤) :
    ∃ K ≥ (1 : ℝ), (∀ t ∈ Icc t₀ T, weightedEnt R y f t ≤ ENNReal.ofReal K) ∧ totalProd f t₀ T ≤ ENNReal.ofReal K ∧
      ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → weightedEnt R y f t ≤ weightedEnt R y f s + ENNReal.ofReal (K * (t - s)) :=
  TwoBal.crude hc hR hp hT hJ hf hy h0

/-- (10.8), integrated over a time interval. All integrals converge. -/
theorem adm_balance (H : CitedInputs) {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁)
    (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) {δ₁ ε p t₀ T x₀ : ℝ} {J : Set ℝ} {R : Ref}
    (hR : IsAdmRef c δ₁ ε J R) (hp : 6 < p) (hT : t₀ ≤ T) (hJ : Icc t₀ T ⊆ J) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {y : ℝ → ℝ → ℝ} (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    (h0 : weightedEnt R y f t₀ < ⊤) :
    let D := fun q : ℝ × ℝ => R.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal
    let S := fun q : ℝ × ℝ => pointT R χ₁ χ₄ δ₂ c.b ε q.1 (y q.1 q.2) (fun v => f q.1 (q.2, v))
    IntegrableOn D (Icc t₀ T ×ˢ univ) ∧ IntegrableOn S (Icc t₀ T ×ˢ univ) ∧
      ∀ t ∈ Icc t₀ T, (weightedEnt R y f t).toReal - corrInt R χ₁ χ₄ δ₂ c.b ε y f t ≤
        (weightedEnt R y f t₀).toReal - corrInt R χ₁ χ₄ δ₂ c.b ε y f t₀ + ∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), (S q - D q) :=
  TwoBal.balance_adm hc h₁ h₄ hδ hR hp hT hJ hf hy h0

/-- The part of the weighted entropy that belongs to the points `x` whose mass coordinate lies in `Y`. For `Y = univ` it is
`weightedEnt`. Section 12 uses it for `Y = {y | 1/ε ≤ y}` and `Y = {y | y ≤ -1/ε}`. -/
noncomputable def entOn (R : Ref) (Y : Set ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in {z : Phase | y t z.1 ∈ Y}, ENNReal.ofReal (R.θ t (y t z.1) * relDensity (f t z) (refGas R y t z))

theorem entOn_univ (R : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : entOn R univ y f t = weightedEnt R y f t := by
  simp [entOn, weightedEnt]

/-- The bound for the correction on a part of the line. The integral of the absolute value of `∫ f φ dv` over the points with
`y(t, x) ∈ Y` is bounded by the entropy of this part. -/
theorem corrInt_le_on {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (δ₁ ε p t₀ t x₀ E : ℝ) (Y : Set ℝ) (J I : Set ℝ) (R : Ref) (f : ℝ → Phase → ℝ)
      (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), MeasurableSet Y → IsAdmRef c δ₁ ε J R → ε ≤ ε₁ → 6 < p → I ⊆ J → t ∈ I →
      IsSolution 1 p t₀ I f f₀ → t₀ ≤ t → IsMassCoord t₀ x₀ I f y → 1 ≤ E → entOn R Y y f t ≤ ENNReal.ofReal E →
        (∫⁻ x in {x : ℝ | y t x ∈ Y}, ENNReal.ofReal |∫ v, f t (x, v) * phiII R χ₁ χ₄ δ₂ c.b ε t (y t x) v|) ≤
          ENNReal.ofReal (C * ε ^ (1 / 4 : ℝ) * E) := by
  obtain ⟨ε₁, hε₁, C, hC, h⟩ := TwoBal.corr_space hc h₁ h₄ hδ
  refine ⟨ε₁, hε₁, C, hC, fun δ₁ ε p t₀ t x₀ E Y J I R f f₀ y hY hR hε hp hI ht hf ht₀ hy hE hEn => ?_⟩
  obtain ⟨W, hW⟩ := TwoBal.ts_of_sol hc hR hp hI ht ht₀ hf hy
  exact h hW hε _ E hE (hW.e_space hY (by linarith) hEn)

/-- The bound for the correction: `|𝒞(t)| ≤ C ε^{1/4} E`, if `𝓔(t) ≤ E` and `E ≥ 1`. -/
theorem corrInt_le {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (δ₁ ε p t₀ t x₀ E : ℝ) (J I : Set ℝ) (R : Ref) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
      (y : ℝ → ℝ → ℝ), IsAdmRef c δ₁ ε J R → ε ≤ ε₁ → 6 < p → I ⊆ J → t ∈ I → IsSolution 1 p t₀ I f f₀ → t₀ ≤ t →
      IsMassCoord t₀ x₀ I f y → 1 ≤ E → weightedEnt R y f t ≤ ENNReal.ofReal E →
        |corrInt R χ₁ χ₄ δ₂ c.b ε y f t| ≤ C * ε ^ (1 / 4 : ℝ) * E := by
  obtain ⟨ε₁, hε₁, C, hC, h⟩ := corrInt_le_on hc h₁ h₄ hδ
  refine ⟨ε₁, hε₁, C, hC, fun δ₁ ε p t₀ t x₀ E J I R f f₀ y hR hε hp hI ht hf ht₀ hy hE hEn => ?_⟩
  have h1 := h δ₁ ε p t₀ t x₀ E univ J I R f f₀ y MeasurableSet.univ hR hε hp hI ht hf ht₀ hy hE (by rw [entOn_univ]; exact hEn)
  have hε0 := hR.ε_pos
  have hnn : 0 ≤ C * ε ^ (1 / 4 : ℝ) * E := by positivity
  simp only [mem_univ, setOf_true, Measure.restrict_univ] at h1
  by_cases hi : Integrable fun z : Phase => f t z * phiII R χ₁ χ₄ δ₂ c.b ε t (y t z.1) z.2
  · have h2 : corrInt R χ₁ χ₄ δ₂ c.b ε y f t = ∫ x : ℝ, ∫ v, f t (x, v) * phiII R χ₁ χ₄ δ₂ c.b ε t (y t x) v := by
      unfold corrInt
      rw [Measure.volume_eq_prod] at hi ⊢
      exact integral_prod _ hi
    have h3 := enorm_integral_le_lintegral_enorm (μ := (volume : Measure ℝ))
      (fun x : ℝ => ∫ v, f t (x, v) * phiII R χ₁ χ₄ δ₂ c.b ε t (y t x) v)
    rw [← h2] at h3
    simp only [Real.enorm_eq_ofReal_abs] at h3
    exact (ENNReal.ofReal_le_ofReal_iff hnn).1 (h3.trans h1)
  · unfold corrInt
    rw [integral_undef hi, abs_zero]
    exact hnn

/-! ### The integrals of the errors -/

/-- (10.4), and the integral of `𝖤₁`: for every `ε` there are measurable bounds of `𝗋_*` and `𝗋² / 𝖺`, and the integrals over the time are
small. The exponent `a₀ > 0` and `C` depend only on the list. -/
theorem time_integrals {c : RefList} (hc : c.Good) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ a₀ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (δ₁ ε : ℝ) (J : Set ℝ) (R : Ref), 0 ≤ δ₁ → IsAdmRef c δ₁ ε J R →
      ε ≤ ε₁ → ∃ rs zs bs : ℝ → ℝ, Measurable rs ∧ Measurable zs ∧ Measurable bs ∧
        (∀ t ∈ J, ∀ y, ErrBounds R ε t y (rs t) (zs t) (bs t)) ∧
        (∫⁻ t in J, ENNReal.ofReal (slopeA ε t ^ (5 / 4 : ℝ) + radR c.b ε t ^ 6 * rs t)) ≤ ENNReal.ofReal (C * ε ^ a₀) ∧
        (∫⁻ t in J, ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t)) ≤ ENNReal.ofReal (C * ε ^ a₀) ∧
        (∫⁻ t in J, ENNReal.ofReal (zs t)) ≤ ENNReal.ofReal δ₁ ∧
        ((∀ t ∈ J, radR c.b ε t ^ 8 * bs t ≤ C * ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) ∨
          ((∀ t ∈ J, radR c.b ε t ^ 8 * bs t ≤ C * ε ^ (3 - 16 * c.b : ℝ)) ∧ ∀ t ∈ J, ε ^ 2 ≤ slopeA ε t)) := by
  obtain ⟨C, hC, h⟩ := TwoBal.time_int hc
  have h1 := hc.ϖ_pos
  have h2 := hc.ϖ_le
  exact ⟨1, ⟨one_pos, le_rfl⟩, c.ϖ / 5, ⟨by positivity, by linarith⟩, C, hC, fun δ₁ ε J R _ hR _ => h δ₁ ε J R hR⟩

/-- The integral of `𝖤₃` over a part of the line at one time, by the Cauchy-Schwarz inequality. -/
theorem errThree_int_on {c : RefList} (hc : c.Good) :
    ∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∀ κ₀ ∈ Ioc 0 κ₁, ∃ C ≥ (1 : ℝ), ∀ (δ₁ ε p t₀ t x₀ E rs : ℝ) (Y : Set ℝ) (J I : Set ℝ) (R : Ref)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), MeasurableSet Y → IsAdmRef c δ₁ ε J R → 6 < p → I ⊆ J → t ∈ I → t₀ ≤ t →
      IsSolution 1 p t₀ I f f₀ → IsMassCoord t₀ x₀ I f y → 1 ≤ E → entOn R Y y f t ≤ ENNReal.ofReal E →
      (∀ y', R.rs ε t y' ≤ rs) →
        (∫⁻ x in {x : ℝ | y t x ∈ Y}, ENNReal.ofReal (errThree κ₀ R c.b ε t (y t x) (fun v => f t (x, v)))) ≤
          ENNReal.ofReal C * ((ENNReal.ofReal (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) + normY (R.rs ε t) + normY (R.r₀ t)) *
              ENNReal.ofReal (Real.sqrt E) +
            ENNReal.ofReal (radR c.b ε t ^ 12 * slopeA ε t ^ 2) + ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ^ 2 +
            ENNReal.ofReal (radR c.b ε t ^ 3 * rs)) := by
  obtain ⟨κ₁, hκ₁, h⟩ := TwoBal.three_space hc
  refine ⟨κ₁, hκ₁, fun κ₀ hκ => ?_⟩
  obtain ⟨C, hC, h'⟩ := h κ₀ hκ
  refine ⟨C, hC, fun δ₁ ε p t₀ t x₀ E rs Y J I R f f₀ y hY hR hp hI ht ht₀ hf hy hE hEn hrs => ?_⟩
  obtain ⟨W, hW⟩ := TwoBal.ts_of_sol hc hR hp hI ht ht₀ hf hy
  exact h' hW _ E rs hE (hW.e_space hY (by linarith) hEn) hrs

/-- The integral of `𝖤₃` over `x` at one time, by the Cauchy-Schwarz inequality. -/
theorem errThree_int {c : RefList} (hc : c.Good) :
    ∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∀ κ₀ ∈ Ioc 0 κ₁, ∃ C ≥ (1 : ℝ), ∀ (δ₁ ε p t₀ t x₀ E rs : ℝ) (J I : Set ℝ) (R : Ref)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), IsAdmRef c δ₁ ε J R → 6 < p → I ⊆ J → t ∈ I → t₀ ≤ t →
      IsSolution 1 p t₀ I f f₀ → IsMassCoord t₀ x₀ I f y → 1 ≤ E → weightedEnt R y f t ≤ ENNReal.ofReal E →
      (∀ y', R.rs ε t y' ≤ rs) →
        (∫⁻ x, ENNReal.ofReal (errThree κ₀ R c.b ε t (y t x) (fun v => f t (x, v)))) ≤
          ENNReal.ofReal C * ((ENNReal.ofReal (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) + normY (R.rs ε t) + normY (R.r₀ t)) *
              ENNReal.ofReal (Real.sqrt E) +
            ENNReal.ofReal (radR c.b ε t ^ 12 * slopeA ε t ^ 2) + ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ^ 2 +
            ENNReal.ofReal (radR c.b ε t ^ 3 * rs)) := by
  obtain ⟨κ₁, hκ₁, h⟩ := errThree_int_on hc
  refine ⟨κ₁, hκ₁, fun κ₀ hκ => ?_⟩
  obtain ⟨C, hC, h'⟩ := h κ₀ hκ
  refine ⟨C, hC, fun δ₁ ε p t₀ t x₀ E rs J I R f f₀ y hR hp hI ht ht₀ hf hy hE hEn hrs => ?_⟩
  have h1 := h' δ₁ ε p t₀ t x₀ E rs univ J I R f f₀ y MeasurableSet.univ hR hp hI ht ht₀ hf hy hE (by rw [entOn_univ]; exact hEn) hrs
  simpa only [mem_univ, setOf_true, Measure.restrict_univ] using h1

/-- The entropy relative to the reference without the weight. -/
private lemma rel_le_weighted {c : RefList} (hc : c.Good) {δ₁ ε : ℝ} {J : Set ℝ} {R : Ref} (hR : IsAdmRef c δ₁ ε J R) {t : ℝ} (ht : t ∈ J)
    {f : ℝ → Phase → ℝ} (h0 : ∀ z, 0 ≤ f t z) (y : ℝ → ℝ → ℝ) :
    relEnt (f t) (fun z => (R.state t (y t z.1)).gas z.2) ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt R y f t := by
  have hm := hc.m_pos
  unfold relEnt weightedEnt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h3 : 0 ≤ relDensity (f t z) ((R.state t (y t z.1)).gas z.2) := EntAux.relDensity_nonneg' (h0 z)
    (EntAux.gas_pos (TwoBal.box_pos hc).1 (TwoBal.adm_inBox hc (hR.admAt hc ht (y t z.1))) z.2)
  have h4 := (hR.box_θ t ht (y t z.1)).1
  calc _ = c.m⁻¹ * (c.m * relDensity (f t z) ((R.state t (y t z.1)).gas z.2)) := by field_simp
    _ ≤ c.m⁻¹ * (R.θ t (y t z.1) * relDensity (f t z) ((R.state t (y t z.1)).gas z.2)) := by gcongr

/-- The integral of `𝖤₂` over `[t₀, T]`, if `ε E ≤ K₁`: the sum over the dyadic time intervals. The factor in front of the integral of
`𝖽` is small, since `log (1/ε)` is large. -/
theorem errTwo_int {c : RefList} (hc : c.Good) {κ₀ : ℝ} (hκ : κ₀ ∈ Ioc (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ CK ≥ (1 : ℝ), ∀ (δ₁ ε p t₀ T x₀ E Cd : ℝ) (J : Set ℝ) (R : Ref)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ) (bs : ℝ → ℝ) (d : ℝ → ℝ≥0∞), 0 ≤ δ₁ → IsAdmRef c δ₁ ε J R → ε ≤ ε₁ →
      6 < p → t₀ ≤ T → Icc t₀ T ⊆ J → IsSolution 1 p t₀ (Icc t₀ T) f f₀ → IsMassCoord t₀ x₀ (Icc t₀ T) f y → 1 ≤ E → 1 ≤ Cd →
      ε * E ≤ K₁ → (∀ q ∈ Icc t₀ T, weightedEnt R y f q ≤ ENNReal.ofReal E) → Measurable d →
      (∀ᵐ q, q ∈ Icc t₀ T → (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) ≤ 2 * d q + ENNReal.ofReal (Cd * slopeA ε q)) →
      ((∀ t ∈ J, radR c.b ε t ^ 8 * bs t ≤ Cd * ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) ∨
        ((∀ t ∈ J, radR c.b ε t ^ 8 * bs t ≤ Cd * ε ^ (3 - 16 * c.b : ℝ)) ∧ ∀ t ∈ J, ε ^ 2 ≤ slopeA ε t)) →
        (∫⁻ q in Icc t₀ T, ∫⁻ x : ℝ, ENNReal.ofReal (errTwo κ₀ R c.b ε q (y q x) (bs q) (fun v => f q (x, v)))) ≤
          ENNReal.ofReal (CK * Cd ^ 2 * (Real.log (1 / ε) ^ 2)⁻¹) * (1 + ∫⁻ q in Icc t₀ T, d q) +
            ENNReal.ofReal (C * Cd * ε ^ (1 / 2 : ℝ) * E) := by
  classical
  obtain ⟨hb, hb4, -⟩ := TwoBal.b_bounds hc
  obtain ⟨hm', -⟩ := TwoBal.box_pos hc
  have hm := hc.m_pos
  have hmi : 1 ≤ c.m⁻¹ := (one_le_inv₀ hm).2 hc.m_le
  have hmi0 : 0 < c.m⁻¹ := inv_pos.2 hm
  obtain ⟨C, hC, h⟩ := TwoBal.dense_sum (B := max c.B c.m⁻¹) hb hb4 hκ hm'
  refine ⟨C * c.m⁻¹, one_le_mul_of_one_le_of_one_le hC hmi, fun K₁ hK₁ => ?_⟩
  obtain ⟨ε₁, hε₁, CK, hCK, h'⟩ := h (c.m⁻¹ * K₁) (one_le_mul_of_one_le_of_one_le hmi hK₁)
  refine ⟨ε₁, hε₁, CK, hCK, ?_⟩
  intro δ₁ ε p t₀ T x₀ E Cd J R f f₀ y bs d _ hR hε hp hT hJ hf hy hE hCd hEK hent hd hprod hcase
  have ht₀ : 0 ≤ t₀ := hR.nonneg t₀ (hJ ⟨le_rfl, hT⟩)
  have hsp : ∀ q ∈ Icc t₀ T, (∫⁻ x : ℝ, ENNReal.ofReal (errTwo κ₀ R c.b ε q (y q x) (bs q) (fun v => f q (x, v)))) ≤
      ENNReal.ofReal (slopeA ε q ^ 2 + radR c.b ε q ^ 8 * bs q) * ∫⁻ x : ℝ, TwoBal.farG κ₀ (fun q x => R.state q (y q x)) f q x := by
    intro q hq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hgn : 0 ≤ dens (fun v => f q (x, v)) ^ 2 * bulkRadius (fun v => f q (x, v)) := mul_nonneg (sq_nonneg _) (bulkRadius_nonneg _)
    unfold errTwo TwoBal.farG NearWave
    change ENNReal.ofReal (if velEnt (fun v => f q (x, v)) (R.state q (y q x)).gas ≤ κ₀ then _ else _) ≤ _
    skip
    split_ifs with h1
    · simp
    · rw [ENNReal.ofReal_mul' hgn]
  refine (setLIntegral_mono' measurableSet_Icc hsp).trans ?_
  refine (h' ε p t₀ T (c.m⁻¹ * E) Cd (fun q x => R.state q (y q x)) f f₀ (fun q => radR c.b ε q ^ 8 * bs q) d hR.ε_pos hε hp ht₀ hT hf
    (one_le_mul_of_one_le_of_one_le hmi hE) hCd ?_ ?_ ?_ ?_ hd hprod
    (hcase.imp (fun h1 t ht => h1 t (hJ ht)) fun h1 => ⟨fun t ht => h1.1 t (hJ ht), fun t ht => h1.2 t (hJ ht)⟩)).trans (le_of_eq ?_)
  · calc ε * (c.m⁻¹ * E) = c.m⁻¹ * (ε * E) := by ring
      _ ≤ c.m⁻¹ * K₁ := mul_le_mul_of_nonneg_left hEK hmi0.le
  · intro q hq
    obtain ⟨W, hW⟩ := TwoBal.ts_of_sol hc hR hp hJ hq hq.1 hf hy
    exact hW.gas_meas
  · exact fun q hq x => TwoBal.adm_inBox hc (hR.admAt hc (hJ hq) (y q x))
  · intro q hq
    refine (rel_le_weighted hc hR (hJ hq) (hf.nonneg q hq) y).trans ?_
    rw [ENNReal.ofReal_mul hmi0.le]
    exact mul_le_mul' le_rfl (hent q hq)
  · congr 2; ring

/-! ### One time -/

private lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} (hg : Integrable g μ) :
    ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le

/-- The pointwise bound, integrated over `x` at one time. The entropy production on the left side is lowered by `C A`, so that no
measurability of `𝔇^♯` is needed. -/
private lemma space_step {c : RefList} (hc : c.Good) {κ₀ Cp c₃ K δ₂ : ℝ} {χ₁ χ₄ : Vec3 → ℝ} (hc₃ : 0 < c₃) (hCp : 1 ≤ Cp) (hK : 1 ≤ K)
    {δ₁ ε p W t : ℝ} {J : Set ℝ} {R : Ref} {g : Phase → ℝ} {Yc : ℝ → ℝ} (h : TwoBal.TS c δ₁ ε J R p W t g Yc) {rs zs bs Cd : ℝ}
    (hpt : ∀ x, VelFin (fun v => g (x, v)) → PointBound c₃ Cp κ₀ R χ₁ χ₄ δ₂ c.b ε t (Yc x) rs zs bs (fun v => g (x, v)) ∧
      entProd (fun v => g (x, v)) ≤ 2 * sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v)) +
        (open scoped Classical in if NearWave κ₀ R t (Yc x) (fun v => g (x, v)) then ENNReal.ofReal (Cp * R.a t (Yc x) ^ 2) else 0))
    (hnear : ∀ x, VelFin (fun v => g (x, v)) → NearWave κ₀ R t (Yc x) (fun v => g (x, v)) → K⁻¹ ≤ dens (fun v => g (x, v)))
    (hCd : K * Cp * c.Cl 2 ≤ Cd) (hPm : Measurable fun x => entProd (fun v => g (x, v)))
    (hP : (∫⁻ x, entProd (fun v => g (x, v))) ≠ ⊤)
    (hG : Integrable fun x => pointT R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v)) -
      R.θ t (Yc x) * (entProd (fun v => g (x, v))).toReal) :
    ENNReal.ofReal ((∫ x, (pointT R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v)) -
      R.θ t (Yc x) * (entProd (fun v => g (x, v))).toReal)) +
        c₃ / 2 * ((∫⁻ x, entProd (fun v => g (x, v))) - ENNReal.ofReal (Cd * slopeA ε t)).toReal) ≤
      ENNReal.ofReal Cp * ((∫⁻ x, ENNReal.ofReal (errOne c.b ε t rs zs (TwoBal.eX R t g Yc x))) +
        (∫⁻ x, ENNReal.ofReal (errTwo κ₀ R c.b ε t (Yc x) bs (fun v => g (x, v)))) +
        ∫⁻ x, ENNReal.ofReal (errThree κ₀ R c.b ε t (Yc x) (fun v => g (x, v)))) := by
  classical
  have hK0 : 0 < K := by linarith
  have hCp0 : 0 < Cp := by linarith
  have hA := slopeA_pos h.adm.ε_pos t
  have hCl := hc.Cl_nonneg 2
  have hCd0 : 0 ≤ Cd := le_trans (by positivity) hCd
  have hem := h.e_meas
  have hns : MeasurableSet {x : ℝ | NearWave κ₀ R t (Yc x) (fun v => g (x, v))} := measurableSet_le hem measurable_const
  set G : ℝ → ℝ := fun x => pointT R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v)) -
      R.θ t (Yc x) * (entProd (fun v => g (x, v))).toReal with hGdef
  set P : ℝ → ℝ≥0∞ := fun x => entProd (fun v => g (x, v)) with hPdef
  set E1 : ℝ → ℝ := fun x => errOne c.b ε t rs zs (TwoBal.eX R t g Yc x) with hE1
  set E2 : ℝ → ℝ := fun x => errTwo κ₀ R c.b ε t (Yc x) bs (fun v => g (x, v)) with hE2
  set E3 : ℝ → ℝ := fun x => errThree κ₀ R c.b ε t (Yc x) (fun v => g (x, v)) with hE3
  set N : ℝ → ℝ := fun x => if NearWave κ₀ R t (Yc x) (fun v => g (x, v)) then Cp * R.a t (Yc x) ^ 2 else 0 with hN
  have hN0 : ∀ x, 0 ≤ N x := fun x => by simp only [hN]; split_ifs <;> positivity
  have hE1m : Measurable fun x => ENNReal.ofReal (E1 x) := by
    simp only [hE1, errOne]
    exact (measurable_const.mul hem).ennreal_ofReal
  have hE2m : Measurable fun x => ENNReal.ofReal (E2 x) := by
    simp only [hE2, errTwo]
    refine (Measurable.ite hns measurable_const (measurable_const.mul (((h.rho_meas).pow_const 2).mul ?_))).ennreal_ofReal
    exact measurable_bulkRadius (F := fun x v => g (x, v)) h.meas fun x v => h.nonneg _
  have hNm : Measurable fun x => ENNReal.ofReal (c₃ / 2 * N x) := by
    have h1 : Measurable (R.a t) := TwoBal.slice_meas_a h.adm h.mem
    exact (measurable_const.mul (Measurable.ite hns (measurable_const.mul ((h1.comp h.y_meas).pow_const 2)) measurable_const)).ennreal_ofReal
  -- the errors
  have hX : (∫⁻ x, ENNReal.ofReal (Cp * (E1 x + E2 x + E3 x))) ≤
      ENNReal.ofReal Cp * ((∫⁻ x, ENNReal.ofReal (E1 x)) + (∫⁻ x, ENNReal.ofReal (E2 x)) + ∫⁻ x, ENNReal.ofReal (E3 x)) := by
    have hE12 : Measurable fun x => ENNReal.ofReal (E1 x) + ENNReal.ofReal (E2 x) := hE1m.add hE2m
    rw [← lintegral_add_left hE1m, ← lintegral_add_left hE12, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.ofReal_mul hCp0.le]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
  -- the points near the wave
  have hNint : (∫⁻ x, ENNReal.ofReal (c₃ / 2 * N x)) ≤ ENNReal.ofReal (c₃ / 2 * (Cd * slopeA ε t)) := by
    have h1 : (∫⁻ x, ENNReal.ofReal (N x)) ≤ ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (Cp * R.a t y ^ 2) := by
      refine le_trans ?_ (h.near_int hK0.le (fun y => ENNReal.ofReal (Cp * R.a t y ^ 2)) univ)
      rw [Measure.restrict_univ]
      refine lintegral_mono_ae ?_
      filter_upwards [h.fin] with x hx
      simp only [hN]
      split_ifs with hn
      · refine le_mul_of_one_le_left zero_le ?_
        rw [ENNReal.one_le_ofReal]
        have h2 := hnear x hx hn
        calc (1 : ℝ) = K * K⁻¹ := (mul_inv_cancel₀ hK0.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK0.le
      · simp
    have h2 : (∫⁻ y, ENNReal.ofReal (Cp * R.a t y ^ 2)) ≤ ENNReal.ofReal (Cp * (c.Cl 2 * slopeA ε t)) := by
      have h3 := h.adm.a_int t h.mem 2 (by norm_num)
      have h4 : ∀ y, ENNReal.ofReal (Cp * R.a t y ^ 2) = ENNReal.ofReal Cp * ENNReal.ofReal (R.a t y ^ (2 : ℝ)) := fun y => by
        rw [ENNReal.ofReal_mul hCp0.le, Real.rpow_two]
      simp only [h4]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hCp0.le]
      refine mul_le_mul' le_rfl (h3.trans (le_of_eq ?_))
      norm_num
    have h5 : ∀ x, ENNReal.ofReal (c₃ / 2 * N x) = ENNReal.ofReal (c₃ / 2) * ENNReal.ofReal (N x) := fun x =>
      ENNReal.ofReal_mul (by positivity)
    simp only [h5]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity : 0 ≤ c₃ / 2)]
    refine mul_le_mul' le_rfl (h1.trans ((mul_le_mul' le_rfl h2).trans ?_))
    rw [← ENNReal.ofReal_mul hK0.le]
    apply ENNReal.ofReal_le_ofReal
    calc K * (Cp * (c.Cl 2 * slopeA ε t)) = K * Cp * c.Cl 2 * slopeA ε t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCd hA.le
  -- the pointwise bounds
  have hae : ∀ᵐ x, G x ≤ Cp * (E1 x + E2 x + E3 x) ∧ G x + c₃ / 2 * (P x).toReal ≤ Cp * (E1 x + E2 x + E3 x) + c₃ / 2 * N x := by
    filter_upwards [h.fin, ae_lt_top hPm hP] with x hx hPx
    obtain ⟨p1, p2⟩ := hpt x hx
    obtain ⟨s1, s2⟩ := p1 hPx.ne
    have s3 : 0 ≤ (sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v))).toReal := ENNReal.toReal_nonneg
    have s4 : (P x).toReal ≤ 2 * (sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v))).toReal + N x := by
      have e1 : (if NearWave κ₀ R t (Yc x) (fun v => g (x, v)) then ENNReal.ofReal (Cp * R.a t (Yc x) ^ 2) else 0) =
          ENNReal.ofReal (N x) := by
        simp only [hN]; split_ifs <;> simp
      have e2 : P x ≤ 2 * sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v)) + ENNReal.ofReal (N x) := by
        rw [← e1]; exact p2
      have e3 := ENNReal.toReal_mono (by finiteness) e2
      rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (hN0 x),
        ENNReal.toReal_ofNat] at e3
    have s5 : G x ≤ -(c₃ * (sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t (Yc x) (fun v => g (x, v))).toReal) + Cp * (E1 x + E2 x + E3 x) := s2
    constructor
    · nlinarith
    · nlinarith
  by_cases hle : (∫⁻ x, P x) ≤ ENNReal.ofReal (Cd * slopeA ε t)
  · rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero, mul_zero, add_zero]
    refine (ofReal_integral_le hG).trans (le_trans (lintegral_mono_ae ?_) hX)
    filter_upwards [hae] with x hx using ENNReal.ofReal_le_ofReal hx.1
  · have hPi : Integrable fun x => (P x).toReal := integrable_toReal_of_lintegral_ne_top hPm.aemeasurable hP
    have h1 : (∫ x, (G x + c₃ / 2 * (P x).toReal)) = (∫ x, G x) + c₃ / 2 * (∫⁻ x, P x).toReal := by
      rw [integral_add hG (hPi.const_mul _), integral_const_mul, integral_toReal hPm.aemeasurable (ae_lt_top hPm hP)]
    have h2 : ENNReal.ofReal (∫ x, (G x + c₃ / 2 * (P x).toReal)) ≤ ENNReal.ofReal Cp * ((∫⁻ x, ENNReal.ofReal (E1 x)) +
        (∫⁻ x, ENNReal.ofReal (E2 x)) + ∫⁻ x, ENNReal.ofReal (E3 x)) + ENNReal.ofReal (c₃ / 2 * (Cd * slopeA ε t)) := by
      refine (ofReal_integral_le (hG.add (hPi.const_mul _))).trans ?_
      refine le_trans ?_ (add_le_add hX hNint)
      rw [← lintegral_add_right _ hNm]
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with x hx using (ENNReal.ofReal_le_ofReal hx.2).trans ENNReal.ofReal_add_le
    have hz : 0 ≤ Cd * slopeA ε t := mul_nonneg hCd0 hA.le
    rw [ENNReal.toReal_sub_of_le (not_le.1 hle).le hP, ENNReal.toReal_ofReal hz]
    have h3 : (∫ x, G x) + c₃ / 2 * ((∫⁻ x, P x).toReal - Cd * slopeA ε t) =
        (∫ x, (G x + c₃ / 2 * (P x).toReal)) - c₃ / 2 * (Cd * slopeA ε t) := by rw [h1]; ring
    rw [h3, ENNReal.ofReal_sub _ (by positivity)]
    exact tsub_le_iff_right.2 h2

/-! ### All times -/

private lemma small_rpow (K : ℝ) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) : ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc 0 ε₁, K * ε ^ a ≤ η := by
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨min 1 ((η / (|K| + 1)) ^ (1 / a)), ⟨lt_min one_pos (by positivity), min_le_left _ _⟩, fun ε hε => ?_⟩
  have h1 : ε ^ a ≤ η / (|K| + 1) := by
    calc ε ^ a ≤ ((η / (|K| + 1)) ^ (1 / a)) ^ a := Real.rpow_le_rpow hε.1.le (hε.2.trans (min_le_right _ _)) ha.le
      _ = η / (|K| + 1) := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]
  have h2 : 0 ≤ ε ^ a := Real.rpow_nonneg hε.1.le _
  calc K * ε ^ a ≤ (|K| + 1) * ε ^ a := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) h2
    _ ≤ (|K| + 1) * (η / (|K| + 1)) := mul_le_mul_of_nonneg_left h1 hK.le
    _ = η := by field_simp

private lemma small_log (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc 0 ε₁, K * (Real.log (1 / ε) ^ 2)⁻¹ ≤ η := by
  have h0 : 0 ≤ |K| / η := by positivity
  refine ⟨Real.exp (-(1 + |K| / η)), ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩, fun ε hε => ?_⟩
  have h1 : 1 + |K| / η ≤ Real.log (1 / ε) := by
    have h2 := Real.log_le_log hε.1 hε.2
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]; linarith
  set L := Real.log (1 / ε) with hL
  have hL0 : 0 < L := by linarith
  have h3 : |K| / η ≤ L ^ 2 := by nlinarith
  have h4 : |K| ≤ L ^ 2 * η := (div_le_iff₀ hη).1 h3
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [le_abs_self K]

/-- The right side of `errThree_int` at one time in terms of the two functions of the time whose integrals are small. -/
private lemma three_time {c : RefList} (hc : c.Good) {δ₁ ε : ℝ} {J : Set ℝ} {R : Ref} (hR : IsAdmRef c δ₁ ε J R) {t : ℝ} (ht : t ∈ J)
    {E rs : ℝ} (hE : 1 ≤ E) (hrs : ∀ y, R.rs ε t y ≤ rs) :
    (ENNReal.ofReal (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) + normY (R.rs ε t) + normY (R.r₀ t)) * ENNReal.ofReal (Real.sqrt E) +
        ENNReal.ofReal (radR c.b ε t ^ 12 * slopeA ε t ^ 2) + ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ^ 2 +
        ENNReal.ofReal (radR c.b ε t ^ 3 * rs) ≤
      ENNReal.ofReal ((4161 + Real.sqrt (2 * c.C * (c.C + c.Cl 1))) * Real.sqrt E) *
          (ENNReal.ofReal (slopeA ε t ^ (5 / 4 : ℝ) + radR c.b ε t ^ 6 * rs) + ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t)) +
        ENNReal.ofReal (Real.sqrt E) * normY (R.r₀ t) := by
  obtain ⟨hb, hb4, -⟩ := TwoBal.b_bounds hc
  have hb1 : c.b ≤ 1 := by linarith
  have hε := TwoBal.adm_ε hR
  have ht0 := hR.nonneg t ht
  have hA := slopeA_pos hε.1 t
  have hA1 : slopeA ε t ≤ 1 := (slopeA_le hε.1 t).trans hε.2
  have hR1 := one_le_radR hb hε ht0
  have hC := hc.one_le_C
  have hCl := hc.Cl_nonneg 1
  have hrs0 : 0 ≤ rs := (TwoBal.rs_nonneg hR ht 0).trans (hrs 0)
  have hA54 : 0 < slopeA ε t ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hA _
  set r := radR c.b ε t with hr
  set A := slopeA ε t with hAd
  set Kn : ℝ := Real.sqrt (2 * c.C * (c.C + c.Cl 1)) with hKn
  have hr0 : 0 < r := by linarith
  set s := ENNReal.ofReal (Real.sqrt E) with hs
  set U := ENNReal.ofReal (A ^ (5 / 4 : ℝ) + r ^ 6 * rs) with hU
  set Nr := normY (R.rs ε t) with hNr
  set V := ENNReal.ofReal (r ^ 6) * Nr with hV
  set N0 := normY (R.r₀ t) with hN0
  have hs1 : 1 ≤ s := by rw [hs, ENNReal.one_le_ofReal]; exact Real.one_le_sqrt.2 hE
  have hU' : ∀ k : ℝ, 0 ≤ k → ∀ x ≤ k * A ^ (5 / 4 : ℝ), ENNReal.ofReal x ≤ ENNReal.ofReal k * U := fun k hk x hx => by
    rw [hU, ← ENNReal.ofReal_mul hk]
    refine ENNReal.ofReal_le_ofReal (hx.trans (mul_le_mul_of_nonneg_left ?_ hk))
    have : 0 ≤ r ^ 6 * rs := by positivity
    linarith
  have a1 : ENNReal.ofReal (r ^ 6 * A ^ (3 / 2 : ℝ)) ≤ 64 * U := by
    have h1 : r ^ 6 * A ^ (3 / 2 : ℝ) ≤ 2 ^ 6 * A ^ (5 / 4 : ℝ) :=
      TwoBal.radR_mul hb hb1 hε ht0 6 (γ := 3 / 2) (γ' := 5 / 4) (by push_cast; linarith)
    have h2 := hU' 64 (by norm_num) _ (h1.trans (le_of_eq (by norm_num)))
    rwa [ENNReal.ofReal_ofNat] at h2
  have a4 : ENNReal.ofReal (r ^ 12 * A ^ 2) ≤ 4096 * U := by
    have h1 : r ^ 12 * A ^ (2 : ℝ) ≤ 2 ^ 12 * A ^ (5 / 4 : ℝ) :=
      TwoBal.radR_mul hb hb1 hε ht0 12 (γ := 2) (γ' := 5 / 4) (by push_cast; linarith)
    rw [Real.rpow_two] at h1
    have h2 := hU' 4096 (by norm_num) _ (h1.trans (le_of_eq (by norm_num)))
    rwa [ENNReal.ofReal_ofNat] at h2
  have a6 : ENNReal.ofReal (r ^ 3 * rs) ≤ U := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : r ^ 3 ≤ r ^ 6 := pow_le_pow_right₀ hR1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 hrs0
    linarith
  have a2 : Nr ≤ V := by
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal]; exact one_le_pow₀ hR1
  have a5 : Nr ≤ ENNReal.ofReal Kn := by
    have h1 : (∫⁻ y, ENNReal.ofReal (R.rs ε t y ^ 2)) ≤ ENNReal.ofReal (2 * c.C * (c.C + c.Cl 1)) := by
      have h2 : ∀ y, ENNReal.ofReal (R.rs ε t y ^ 2) ≤ ENNReal.ofReal (2 * c.C) * (ENNReal.ofReal (R.rr t y) + ENNReal.ofReal (R.a t y)) := by
        intro y
        have b1 := hR.a_nonneg t ht y
        have b2 := R.rr_nonneg t y
        have b3 := hR.rr_le t ht y
        have b4 : R.a t y * A ≤ c.C := by
          have := hR.a_le t ht y
          calc R.a t y * A ≤ c.C * A * A := mul_le_mul_of_nonneg_right this hA.le
            _ ≤ c.C := by nlinarith [mul_le_mul hA1 hA1 hA.le zero_le_one]
        have b5 : R.a t y * A ≤ R.a t y := mul_le_of_le_one_right b1 hA1
        have b6 : 0 ≤ R.a t y * A := mul_nonneg b1 hA.le
        rw [← ENNReal.ofReal_add b2 b1, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        change (R.rr t y + R.a t y * A) ^ 2 ≤ _
        calc (R.rr t y + R.a t y * A) ^ 2 = (R.rr t y + R.a t y * A) * (R.rr t y + R.a t y * A) := by ring
          _ ≤ (2 * c.C) * (R.rr t y + R.a t y) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have hrm : Measurable fun y => ENNReal.ofReal (R.rr t y) := (TwoBal.slice_cont hR.continuousOn_rr ht).measurable.ennreal_ofReal
      refine (lintegral_mono h2).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hrm, ENNReal.ofReal_mul (p := 2 * c.C) (by positivity),
        ENNReal.ofReal_add (by linarith) hCl]
      refine mul_le_mul' le_rfl (add_le_add (hR.rr_int t ht) ?_)
      have h3 := hR.a_int t ht 1 le_rfl
      simpa using h3
    rw [hNr, hKn]
    unfold normY
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  have a7 : ENNReal.ofReal (r ^ 6) * Nr ^ 2 ≤ ENNReal.ofReal Kn * V := by
    calc ENNReal.ofReal (r ^ 6) * Nr ^ 2 = Nr * V := by rw [hV]; ring
      _ ≤ _ := mul_le_mul' a5 le_rfl
  have e1 : ENNReal.ofReal ((4161 + Kn) * Real.sqrt E) = (4161 + ENNReal.ofReal Kn) * s := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) (Real.sqrt_nonneg _), ENNReal.ofReal_ofNat]
  rw [e1]
  have up : ∀ x : ℝ≥0∞, x ≤ x * s := fun x => le_mul_of_one_le_right zero_le hs1
  calc _ ≤ (64 * U + V + N0) * s + 4096 * U * s + ENNReal.ofReal Kn * V * s + U * s :=
        add_le_add (add_le_add (add_le_add (mul_le_mul' (add_le_add (add_le_add a1 a2) le_rfl) le_rfl) (a4.trans (up _))) (a7.trans (up _)))
          (a6.trans (up _))
    _ ≤ (64 * U + V + N0) * s + 4096 * U * s + ENNReal.ofReal Kn * V * s + U * s + (ENNReal.ofReal Kn * U * s + 4160 * V * s) := le_self_add
    _ = _ := by ring

/-- A lower bound for `𝖽` that is a measurable function of the time. -/
private noncomputable def prodLow (Cd ε : ℝ) (f : ℝ → Phase → ℝ) (q : ℝ) : ℝ≥0∞ :=
  1 / 2 * ((∫⁻ x : ℝ, entProd (fun v => f q (x, v))) - ENNReal.ofReal (Cd * slopeA ε q))

private lemma prodLow_meas (Cd ε : ℝ) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable (prodLow Cd ε f) := by
  unfold prodLow
  refine measurable_const.mul (Measurable.sub ?_ ?_)
  · exact (EntAux.entProd_meas hf).lintegral_prod_right'
  · exact (measurable_const.mul (slopeA_continuous ε).measurable).ennreal_ofReal

private lemma prodLow_spec (Cd ε : ℝ) (f : ℝ → Phase → ℝ) (q : ℝ) :
    (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) ≤ 2 * prodLow Cd ε f q + ENNReal.ofReal (Cd * slopeA ε q) := by
  unfold prodLow
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  exact le_tsub_add

/-- The arithmetic at the end of the step below. -/
private lemma improve_real {et e₀ ct c₀ h₀ E n₀ Dr I m Cp Cc C₂ C₃ C₇ Cd CK Ct c₃ c₅ x xa xh Λ : ℝ} (hm : 0 < m) (hCp : 0 < Cp)
    (hE : 1 ≤ E) (hD : 0 ≤ Dr) (h5 : c₅ ≤ 1) (h5' : c₅ ≤ c₃ / 2) (s1 : 2 * Cc * x ≤ 1 / 32) (s2 : Cp * m⁻¹ * Ct * xa ≤ 1 / 32)
    (s3 : Cp * C₂ * Cd * xh ≤ 1 / 32) (s4 : Cp * C₃ * C₇ * 2 * Ct * xa ≤ 1 / 32) (s5 : Cp * CK * Cd ^ 2 * Λ ≤ c₅)
    (hI : I + c₃ * Dr ≤ Cp * (m⁻¹ * E * (Ct * xa + m / (8 * Cp)) + (CK * Cd ^ 2 * Λ * (1 + Dr) + C₂ * Cd * xh * E) +
      C₃ * (C₇ * Real.sqrt E * (Ct * xa + Ct * xa) + Real.sqrt E * n₀)))
    (hb : et - ct ≤ e₀ - c₀ + I) (hct : |ct| ≤ Cc * x * E) (hc₀ : |c₀| ≤ Cc * x * E) (he : e₀ ≤ h₀) :
    et + c₅ * Dr ≤ h₀ + 1 + E / 2 + (Cp * C₃) ^ 2 * n₀ ^ 2 := by
  have hE0 : 0 < E := by linarith
  have hsq0 : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
  have hsqE : Real.sqrt E ≤ E := by
    have h1 := Real.sq_sqrt hE0.le
    have h2 : 1 ≤ Real.sqrt E := Real.one_le_sqrt.2 hE
    nlinarith
  have q1 : 2 * (Cc * x * E) ≤ 1 / 32 * E := by
    calc _ = 2 * Cc * x * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right s1 hE0.le
  have q2 : Cp * (m⁻¹ * E * (Ct * xa + m / (8 * Cp))) ≤ 1 / 32 * E + 1 / 8 * E := by
    calc _ = Cp * m⁻¹ * Ct * xa * E + 1 / 8 * E := by field_simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right s2 hE0.le) le_rfl
  have q3 : Cp * (CK * Cd ^ 2 * Λ * (1 + Dr) + C₂ * Cd * xh * E) ≤ 1 + c₅ * Dr + 1 / 32 * E := by
    have z1 : Cp * CK * Cd ^ 2 * Λ * (1 + Dr) ≤ c₅ * (1 + Dr) := mul_le_mul_of_nonneg_right s5 (by linarith)
    have z2 : Cp * C₂ * Cd * xh * E ≤ 1 / 32 * E := mul_le_mul_of_nonneg_right s3 hE0.le
    calc _ = Cp * CK * Cd ^ 2 * Λ * (1 + Dr) + Cp * C₂ * Cd * xh * E := by ring
      _ ≤ c₅ * (1 + Dr) + 1 / 32 * E := add_le_add z1 z2
      _ ≤ _ := by linarith
  have q4 : Cp * (C₃ * (C₇ * Real.sqrt E * (Ct * xa + Ct * xa) + Real.sqrt E * n₀)) ≤
      1 / 32 * E + (E / 4 + (Cp * C₃) ^ 2 * n₀ ^ 2) := by
    have z1 : Cp * C₃ * C₇ * 2 * Ct * xa * Real.sqrt E ≤ 1 / 32 * E :=
      (mul_le_mul_of_nonneg_right s4 hsq0).trans (mul_le_mul_of_nonneg_left hsqE (by norm_num))
    have z2 : Real.sqrt E * (Cp * C₃ * n₀) ≤ E / 4 + (Cp * C₃) ^ 2 * n₀ ^ 2 := by
      have w1 := sq_nonneg (Real.sqrt E / 2 - Cp * C₃ * n₀)
      have w2 := Real.sq_sqrt hE0.le
      have w3 : (Real.sqrt E / 2 - Cp * C₃ * n₀) ^ 2 = Real.sqrt E ^ 2 / 4 - Real.sqrt E * (Cp * C₃ * n₀) + (Cp * C₃) ^ 2 * n₀ ^ 2 := by ring
      rw [w3, w2] at w1
      linarith
    calc _ = Cp * C₃ * C₇ * 2 * Ct * xa * Real.sqrt E + Real.sqrt E * (Cp * C₃ * n₀) := by ring
      _ ≤ _ := add_le_add z1 z2
  have q5 : Cp * (m⁻¹ * E * (Ct * xa + m / (8 * Cp)) + (CK * Cd ^ 2 * Λ * (1 + Dr) + C₂ * Cd * xh * E) +
      C₃ * (C₇ * Real.sqrt E * (Ct * xa + Ct * xa) + Real.sqrt E * n₀)) ≤
      1 / 32 * E + 1 / 8 * E + (1 + c₅ * Dr + 1 / 32 * E) + (1 / 32 * E + (E / 4 + (Cp * C₃) ^ 2 * n₀ ^ 2)) := by
    calc _ = Cp * (m⁻¹ * E * (Ct * xa + m / (8 * Cp))) + Cp * (CK * Cd ^ 2 * Λ * (1 + Dr) + C₂ * Cd * xh * E) +
          Cp * (C₃ * (C₇ * Real.sqrt E * (Ct * xa + Ct * xa) + Real.sqrt E * n₀)) := by ring
      _ ≤ _ := add_le_add (add_le_add q2 q3) q4
  have q6 : c₅ * Dr ≤ c₃ / 2 * Dr := mul_le_mul_of_nonneg_right h5' hD
  have q7 := (abs_le.1 hct).2
  have q8 := (abs_le.1 hc₀).1
  linarith

/-- **One step of the bootstrap.** If the entropy is at most `E` up to the time `t`, and `ε E ≤ K₁`, then a better bound holds at the time `t`. -/
private lemma improve (H : CitedInputs) {c : RefList} (hc : c.Good) :
    ∃ δ₁ > (0 : ℝ), ∃ c₅ ∈ Ioc (0 : ℝ) 1, ∃ C₆ ≥ (1 : ℝ), ∃ Cd ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∃ ε₁ ∈ Ioc (0 : ℝ) 1,
      ∀ (ε h₀ p t₀ t x₀ E n₀ : ℝ) (J : Set ℝ) (R : Ref) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
        IsAdmRef c δ₁ ε J R → ε ≤ ε₁ → 0 ≤ h₀ → 6 < p → t₀ ≤ t → Icc t₀ t ⊆ J → IsSolution 1 p t₀ (Icc t₀ t) f f₀ →
        IsMassCoord t₀ x₀ (Icc t₀ t) f y → weightedEnt R y f t₀ ≤ ENNReal.ofReal h₀ → 1 ≤ E → ε * E ≤ K₁ → 0 ≤ n₀ →
        (∫⁻ s in J, normY (R.r₀ s)) ≤ ENNReal.ofReal n₀ → (∀ s ∈ Icc t₀ t, weightedEnt R y f s ≤ ENNReal.ofReal E) →
          weightedEnt R y f t + ENNReal.ofReal c₅ * (∫⁻ s in Icc t₀ t, prodLow Cd ε f s) ≤
            ENNReal.ofReal (h₀ + 1 + E / 2 + C₆ * n₀ ^ 2) := by
  classical
  obtain ⟨χ₁, χ₄, h₁, h₄⟩ := exists_linSolutions₂ H (m := 3) (by norm_num)
  obtain ⟨κp, hκp, hPB⟩ := pointwise_bound_small H hc h₁ h₄
  obtain ⟨κe, hκe, h3⟩ := errThree_int hc
  obtain ⟨κn, hκn, K, hK, hbox⟩ := near_box hc
  set κ₀ : ℝ := min κp (min κe κn) with hκ₀
  have hκ : 0 < κ₀ := lt_min hκp.1 (lt_min hκe.1 hκn.1)
  have hκn' : κ₀ ≤ κn := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₂, hδ₂, εa, hεa, c₃, hc₃, Cp, hCp, hpt⟩ := hPB κ₀ ⟨hκ, min_le_left _ _⟩
  obtain ⟨C₃, hC₃, h3'⟩ := h3 κ₀ ⟨hκ, (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨εc, hεc, Cc, hCc, hcor⟩ := corrInt_le hc h₁ h₄ hδ₂
  obtain ⟨εt, hεt, a₀, ha₀, Ct, hCt, htime⟩ := time_integrals hc
  obtain ⟨C₂, hC₂, h2⟩ := errTwo_int hc (κ₀ := κ₀) ⟨hκ, (min_le_left _ _).trans hκp.2⟩
  have hm := hc.m_pos
  have hCl := hc.Cl_nonneg 2
  have hCl1 := hc.Cl_nonneg 1
  have hcC := hc.one_le_C
  have hCp0 : 0 < Cp := by linarith
  have hK0 : 0 < K := by linarith
  have hC₃0 : 0 < C₃ := by linarith
  have hC₂0 : 0 < C₂ := by linarith
  set Cd : ℝ := max Ct (K * Cp * c.Cl 2) with hCd
  have hCd1 : 1 ≤ Cd := hCt.trans (le_max_left _ _)
  have hCd0 : 0 < Cd := by linarith
  set C₇ : ℝ := 4161 + Real.sqrt (2 * c.C * (c.C + c.Cl 1)) with hC₇
  have hC₇0 : 0 < C₇ := by positivity
  set c₅ : ℝ := min (c₃ / 2) 1 with hc₅
  have hc₅0 : 0 < c₅ := lt_min (by positivity) one_pos
  have hc₅1 : c₅ ≤ 1 := min_le_right _ _
  have hc₅2 : c₅ ≤ c₃ / 2 := min_le_left _ _
  refine ⟨c.m / (8 * Cp), by positivity, c₅, ⟨hc₅0, hc₅1⟩, (Cp * C₃) ^ 2, one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCp hC₃), Cd, hCd1,
    fun K₁ hK₁ => ?_⟩
  obtain ⟨εd, hεd, CK, hCK, h2'⟩ := h2 K₁ hK₁
  obtain ⟨e1, he1, s1⟩ := small_rpow (2 * Cc) (a := 1 / 4) (η := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨e2, he2, s2⟩ := small_rpow (Cp * c.m⁻¹ * Ct) (a := a₀) (η := 1 / 32) ha₀.1 (by norm_num)
  obtain ⟨e3, he3, s3⟩ := small_rpow (Cp * C₂ * Cd) (a := 1 / 2) (η := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨e4, he4, s4⟩ := small_rpow (Cp * C₃ * C₇ * 2 * Ct) (a := a₀) (η := 1 / 32) ha₀.1 (by norm_num)
  obtain ⟨e5, he5, s5⟩ := small_log (Cp * CK * Cd ^ 2) hc₅0
  set ε₁ : ℝ := min εa (min εc (min εt (min εd (min e1 (min e2 (min e3 (min e4 e5))))))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hεa.1 (lt_min hεc.1 (lt_min hεt.1 (lt_min hεd.1 (lt_min he1.1 (lt_min he2.1 (lt_min he3.1 (lt_min he4.1 he5.1)))))))
  refine ⟨ε₁, ⟨hε₁0, (min_le_left _ _).trans hεa.2⟩, ?_⟩
  intro ε h₀ p t₀ t x₀ E n₀ J R f f₀ y hR hεl hh₀ hp hT hJ hf hy h0 hE hEK hn₀ hr0 hent
  simp only [hε₁, le_min_iff] at hεl
  obtain ⟨le_a, le_c, le_t, le_d, le1, le2, le3, le4, le5⟩ := hεl
  have hε0 := hR.ε_pos
  replace s1 := s1 ε ⟨hε0, le1⟩
  replace s2 := s2 ε ⟨hε0, le2⟩
  replace s3 := s3 ε ⟨hε0, le3⟩
  replace s4 := s4 ε ⟨hε0, le4⟩
  replace s5 := s5 ε ⟨hε0, le5⟩
  have hE0 : 0 < E := by linarith
  have hδ₁0 : 0 ≤ c.m / (8 * Cp) := by positivity
  have hmem₀ : t₀ ∈ Icc t₀ t := ⟨le_rfl, hT⟩
  have hmemt : t ∈ Icc t₀ t := ⟨hT, le_rfl⟩
  have h0' : weightedEnt R y f t₀ < ⊤ := lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
  obtain ⟨Kc, -, -, hprodfin, -⟩ := adm_crude hc hR hp hT hJ hf hy h0'
  obtain ⟨hDi, hSi, hbal⟩ := adm_balance H hc h₁ h₄ hδ₂ hR hp hT hJ hf hy h0'
  obtain ⟨rs, zs, bs, hrsm, hzsm, hbsm, herr, hi1, hi2, hi3, hicase⟩ := htime _ ε J R hδ₁0 hR le_t
  set G : ℝ × ℝ → ℝ := fun q => pointT R χ₁ χ₄ δ₂ c.b ε q.1 (y q.1 q.2) (fun v => f q.1 (q.2, v)) -
    R.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal with hG
  set μ : Measure ℝ := volume.restrict (Icc t₀ t) with hμ
  have hGi : Integrable G (μ.prod (volume : Measure ℝ)) := by
    rw [hμ, TwoBal.prod_univ_eq]
    exact hSi.sub hDi
  have hPjm : Measurable fun q : ℝ × ℝ => entProd fun v => f q.1 (q.2, v) := EntAux.entProd_meas hf.meas
  have hPt : Measurable fun q : ℝ => ∫⁻ x : ℝ, entProd (fun v => f q (x, v)) := hPjm.lintegral_prod_right'
  have hPfin : ∀ᵐ q ∂μ, (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) < ⊤ :=
    ae_lt_top hPt (lt_of_le_of_lt hprodfin ENNReal.ofReal_lt_top).ne
  have hdm : Measurable (prodLow Cd ε f) := prodLow_meas Cd ε hf.meas
  set D : ℝ≥0∞ := ∫⁻ s in Icc t₀ t, prodLow Cd ε f s with hD
  have hDfin : D ≠ ⊤ := by
    refine (lt_of_le_of_lt ?_ (lt_of_le_of_lt hprodfin ENNReal.ofReal_lt_top)).ne
    refine lintegral_mono fun q => ?_
    unfold prodLow
    calc _ ≤ 1 * ((∫⁻ x : ℝ, entProd (fun v => f q (x, v))) - ENNReal.ofReal (Cd * slopeA ε q)) := by
          refine mul_le_mul' ?_ le_rfl
          rw [one_div, ENNReal.inv_le_one]; exact one_le_two
      _ ≤ _ := by rw [one_mul]; exact tsub_le_self
  -- the functions of the time
  set U : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (slopeA ε q ^ (5 / 4 : ℝ) + radR c.b ε q ^ 6 * rs q) with hU
  set V : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (radR c.b ε q ^ 6) * normY (R.rs ε q) with hV
  set Z : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (zs q) with hZ
  set N : ℝ → ℝ≥0∞ := fun q => normY (R.r₀ q) with hN
  set Φ₂ : ℝ → ℝ≥0∞ := fun q => ∫⁻ x : ℝ, ENNReal.ofReal (errTwo κ₀ R c.b ε q (y q x) (bs q) (fun v => f q (x, v))) with hΦ₂
  have hradm : Measurable fun q => radR c.b ε q := by unfold radR; fun_prop
  have hAm : Measurable (slopeA ε) := (slopeA_continuous ε).measurable
  have hUm : Measurable U := ((hAm.pow_const _).add ((hradm.pow_const 6).mul hrsm)).ennreal_ofReal
  have hZm : Measurable Z := hzsm.ennreal_ofReal
  have hJm : MeasurableSet J := hR.conn.measurableSet
  have hind : ∀ k : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry k) (J ×ˢ univ) → AEMeasurable (fun q => normY (k q)) μ := fun k hk => by
    refine (IsAdmRef.measurable_normY hJm hk).aemeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun q hq => ?_)
    exact indicator_of_mem (hJ hq) _
  have hVm : AEMeasurable V μ := ((hradm.pow_const 6).ennreal_ofReal.aemeasurable).mul (hind _ (TwoBal.continuousOn_rs hR))
  have hNm : AEMeasurable N μ := hind _ (hR.continuousOn_r₀ hc)
  have iU : (∫⁻ q, U q ∂μ) ≤ ENNReal.ofReal (Ct * ε ^ a₀) := (lintegral_mono_set hJ).trans hi1
  have iV : (∫⁻ q, V q ∂μ) ≤ ENNReal.ofReal (Ct * ε ^ a₀) := (lintegral_mono_set hJ).trans hi2
  have iZ : (∫⁻ q, Z q ∂μ) ≤ ENNReal.ofReal (c.m / (8 * Cp)) := (lintegral_mono_set hJ).trans hi3
  have iN : (∫⁻ q, N q ∂μ) ≤ ENNReal.ofReal n₀ := (lintegral_mono_set hJ).trans hr0
  have i2 : (∫⁻ q, Φ₂ q ∂μ) ≤ ENNReal.ofReal (CK * Cd ^ 2 * (Real.log (1 / ε) ^ 2)⁻¹) * (1 + D) +
      ENNReal.ofReal (C₂ * Cd * ε ^ (1 / 2 : ℝ) * E) := by
    refine h2' _ ε p t₀ t x₀ E Cd J R f f₀ y bs (prodLow Cd ε f) hδ₁0 hR le_d hp hT hJ hf hy hE hCd1 hEK hent hdm
      (Eventually.of_forall fun q _ => prodLow_spec Cd ε f q) (hicase.imp (fun h t ht => (h t ht).trans ?_) fun h => ⟨fun t ht => (h.1 t ht).trans ?_, h.2⟩)
    · have hA := slopeA_pos hε0 t
      have : 0 ≤ ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ) := by positivity
      calc Ct * ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ) = Ct * (ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) := by ring
        _ ≤ Cd * (ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) this
        _ = _ := by ring
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  set W : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal Cp * (ENNReal.ofReal (c.m⁻¹ * E) * (U q + Z q) + Φ₂ q +
    ENNReal.ofReal C₃ * (ENNReal.ofReal (C₇ * Real.sqrt E) * (U q + V q) + ENNReal.ofReal (Real.sqrt E) * N q)) with hW
  -- the bound at almost every time
  have hstep : ∀ᵐ q ∂μ, ENNReal.ofReal ((∫ x, G (q, x)) + c₃ * (prodLow Cd ε f q).toReal) ≤ W q := by
    filter_upwards [hGi.prod_right_ae, hPfin, ae_restrict_mem measurableSet_Icc] with q hq1 hq2 hq
    have hqJ := hJ hq
    have hsub : Icc t₀ q ⊆ Icc t₀ t := Icc_subset_Icc le_rfl hq.2
    obtain ⟨Wq, hTS⟩ := TwoBal.ts_of_sol hc hR hp hJ hq hq.1 hf hy
    have hsp := space_step hc (κ₀ := κ₀) (Cp := Cp) (δ₂ := δ₂) (χ₁ := χ₁) (χ₄ := χ₄) hc₃ hCp hK hTS (rs := rs q) (zs := zs q) (bs := bs q) (Cd := Cd)
      (fun x hx => hpt ε R q (y q x) (hR.admAt hc hqJ (y q x)) le_a (rs q) (zs q) (bs q) (herr q hqJ (y q x)) _ hx)
      (fun x hx hn => (hbox ε R q (y q x) (hR.admAt hc hqJ (y q x)) _ hx (le_trans hn hκn')).1)
      (le_max_right _ _) (hPjm.comp measurable_prodMk_left) hq2.ne hq1
    have e1 : c₃ * (prodLow Cd ε f q).toReal = c₃ / 2 * ((∫⁻ x, entProd (fun v => f q (x, v))) - ENNReal.ofReal (Cd * slopeA ε q)).toReal := by
      unfold prodLow
      rw [ENNReal.toReal_mul]
      norm_num
      ring
    rw [e1]
    refine hsp.trans ?_
    simp only [hW]
    refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ le_rfl) ?_)
    · have hA := slopeA_pos hε0 q
      have hA1 : slopeA ε q ≤ 1 := (slopeA_le hε0 q).trans hR.ε_le
      have hsum : (∫⁻ x, ENNReal.ofReal (TwoBal.eX R q (f q) (y q) x)) ≤ ENNReal.ofReal (c.m⁻¹ * E) := by
        have h1 := hTS.e_space MeasurableSet.univ hE0.le (by
          have h2 := hent q hq
          simpa only [mem_univ, setOf_true, Measure.restrict_univ, weightedEnt, refGas] using h2)
        simpa only [mem_univ, setOf_true, Measure.restrict_univ] using h1
      have hrs0 : 0 ≤ rs q := (TwoBal.rs_nonneg hR hqJ 0).trans (herr q hqJ 0).rs
      have hzs0 : 0 ≤ zs q := (abs_nonneg _).trans (herr q hqJ 0).zs
      have hrad0 : 0 ≤ radR c.b ε q := (TwoBal.radR_pos (TwoBal.b_bounds hc).1 (TwoBal.adm_ε hR) (hR.nonneg q hqJ)).le
      have hco : 0 ≤ slopeA ε q ^ (3 / 2 : ℝ) + radR c.b ε q ^ 6 * rs q + zs q := by positivity
      have h5 : ∀ x, ENNReal.ofReal (errOne c.b ε q (rs q) (zs q) (TwoBal.eX R q (f q) (y q) x)) =
          ENNReal.ofReal (slopeA ε q ^ (3 / 2 : ℝ) + radR c.b ε q ^ 6 * rs q + zs q) * ENNReal.ofReal (TwoBal.eX R q (f q) (y q) x) :=
        fun x => ENNReal.ofReal_mul hco
      simp only [h5]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
      refine mul_le_mul' hsum ?_
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have : slopeA ε q ^ (3 / 2 : ℝ) ≤ slopeA ε q ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hA hA1 (by norm_num)
      linarith
    · have h6 := h3' _ ε p t₀ q x₀ E (rs q) J (Icc t₀ t) R f f₀ y hR hp hJ hq hq.1 hf hy hE (hent q hq) (fun y' => (herr q hqJ y').rs)
      exact h6.trans (mul_le_mul' le_rfl (three_time hc hR hqJ hE fun y' => (herr q hqJ y').rs))
  -- the integral over the time
  set Dr : ℝ := D.toReal with hDr
  have hDr0 : 0 ≤ Dr := ENNReal.toReal_nonneg
  have hDD : D = ENNReal.ofReal Dr := (ENNReal.ofReal_toReal hDfin).symm
  have hsq0 : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
  have hεa0 : 0 < ε ^ a₀ := Real.rpow_pos_of_pos hε0 _
  have hεh : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε0 _
  set Λ : ℝ := (Real.log (1 / ε) ^ 2)⁻¹ with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set Wt : ℝ := Cp * (c.m⁻¹ * E * (Ct * ε ^ a₀ + c.m / (8 * Cp)) + (CK * Cd ^ 2 * Λ * (1 + Dr) + C₂ * Cd * ε ^ (1 / 2 : ℝ) * E) +
    C₃ * (C₇ * Real.sqrt E * (Ct * ε ^ a₀ + Ct * ε ^ a₀) + Real.sqrt E * n₀)) with hWt
  have hWt0 : 0 ≤ Wt := by rw [hWt]; positivity
  have hWi : (∫⁻ q, W q ∂μ) ≤ ENNReal.ofReal Wt := by
    simp only [hW]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right', lintegral_add_left]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hUm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ (hNm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hUm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have b1 : ENNReal.ofReal (c.m⁻¹ * E) * ((∫⁻ q, U q ∂μ) + ∫⁻ q, Z q ∂μ) ≤
          ENNReal.ofReal (c.m⁻¹ * E * (Ct * ε ^ a₀ + c.m / (8 * Cp))) := by
        rw [ENNReal.ofReal_mul (p := c.m⁻¹ * E) (by positivity), ENNReal.ofReal_add (by positivity) hδ₁0]
        exact mul_le_mul' le_rfl (add_le_add iU iZ)
      have b2 : (∫⁻ q, Φ₂ q ∂μ) ≤ ENNReal.ofReal (CK * Cd ^ 2 * Λ * (1 + Dr) + C₂ * Cd * ε ^ (1 / 2 : ℝ) * E) := by
        refine i2.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := CK * Cd ^ 2 * Λ) (by positivity),
          ENNReal.ofReal_add zero_le_one hDr0,
          ENNReal.ofReal_one, ← hDD]
      have b3 : ENNReal.ofReal C₃ * (ENNReal.ofReal (C₇ * Real.sqrt E) * ((∫⁻ q, U q ∂μ) + ∫⁻ q, V q ∂μ) +
          ENNReal.ofReal (Real.sqrt E) * ∫⁻ q, N q ∂μ) ≤
          ENNReal.ofReal (C₃ * (C₇ * Real.sqrt E * (Ct * ε ^ a₀ + Ct * ε ^ a₀) + Real.sqrt E * n₀)) := by
        rw [ENNReal.ofReal_mul hC₃0.le, ENNReal.ofReal_add (p := C₇ * Real.sqrt E * (Ct * ε ^ a₀ + Ct * ε ^ a₀)) (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := C₇ * Real.sqrt E) (by positivity),
          ENNReal.ofReal_add (p := Ct * ε ^ a₀) (by positivity) (by positivity), ENNReal.ofReal_mul (p := Real.sqrt E) hsq0]
        exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (add_le_add iU iV)) (mul_le_mul' le_rfl iN))
      rw [hWt, ENNReal.ofReal_mul hCp0.le, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      exact mul_le_mul' le_rfl (add_le_add (add_le_add b1 b2) b3)
    · exact measurable_const.mul (hUm.add hZm)
    · exact (((hUm.aemeasurable.add hVm).const_mul _).add (hNm.const_mul _)).const_mul _
  have hui : Integrable (fun q => ∫ x, G (q, x)) μ := hGi.integral_prod_left
  have hdi : Integrable (fun q => (prodLow Cd ε f q).toReal) μ := integrable_toReal_of_lintegral_ne_top hdm.aemeasurable hDfin
  have hreal : (∫ q, ∫ x, G (q, x) ∂volume ∂μ) + c₃ * Dr ≤ Wt := by
    have h1 : (∫ q, ((∫ x, G (q, x)) + c₃ * (prodLow Cd ε f q).toReal) ∂μ) = (∫ q, ∫ x, G (q, x) ∂volume ∂μ) + c₃ * Dr := by
      rw [integral_add hui (hdi.const_mul _), integral_const_mul, integral_toReal hdm.aemeasurable (ae_lt_top hdm hDfin)]
    rw [← h1]
    refine (ENNReal.ofReal_le_ofReal_iff hWt0).1 ?_
    exact (ofReal_integral_le (hui.add (hdi.const_mul _))).trans ((lintegral_mono_ae hstep).trans hWi)
  have hbt := hbal t hmemt
  have hGint : (∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), G q) = ∫ q, ∫ x, G (q, x) ∂volume ∂μ := by
    rw [← TwoBal.prod_univ_eq]; exact integral_prod _ hGi
  change _ ≤ _ + ∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), G q at hbt
  rw [hGint] at hbt
  have hct := hcor _ ε p t₀ t x₀ E J (Icc t₀ t) R f f₀ y hR le_c hp hJ hmemt hf hT hy hE (hent t hmemt)
  have hc0 := hcor _ ε p t₀ t₀ x₀ E J (Icc t₀ t) R f f₀ y hR le_c hp hJ hmem₀ hf le_rfl hy hE (hent t₀ hmem₀)
  have he0 : (weightedEnt R y f t₀).toReal ≤ h₀ := ENNReal.toReal_le_of_le_ofReal hh₀ h0
  have hetfin : weightedEnt R y f t ≠ ⊤ := (lt_of_le_of_lt (hent t hmemt) ENNReal.ofReal_lt_top).ne
  set et : ℝ := (weightedEnt R y f t).toReal with het
  have het0 : 0 ≤ et := ENNReal.toReal_nonneg
  have hfin : et + c₅ * Dr ≤ h₀ + 1 + E / 2 + (Cp * C₃) ^ 2 * n₀ ^ 2 :=
    improve_real hm hCp0 hE hDr0 hc₅1 hc₅2 s1 s2 s3 s4 s5 hreal hbt hct hc0 he0
  rw [← ENNReal.ofReal_toReal hetfin, hDD, ← ENNReal.ofReal_mul hc₅0.le, ← ENNReal.ofReal_add het0 (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

/-! ### The proposition -/

/-- **Proposition 9.5.** There is `δ₁ > 0`, depending only on the list, and for every `C₀` there are `ε₁` and `C`, depending only on `C₀` and on
the list, such that for every admissible reference with this `δ₁` and with `ε ≤ ε₁`, and for every solution that is bounded in
`‖·‖_p` on compact subintervals for some `p > 6`, with `𝓔(t₀) ≤ h₀` and `ε h₀ ≤ C₀`, the two inequalities (9.7) hold. The number `x₀` is
arbitrary, and so is the additive constant of the mass coordinate. If `𝗋₀ = 0`, then `h₀ + 1` takes the place of `h₀ + ε⁻¹`. -/
theorem entropy_balance_uniform (H : CitedInputs) {c : RefList} (hc : c.Good) :
    ∃ δ₁ > (0 : ℝ), ∀ C₀ ≥ (1 : ℝ), ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ),
      ∀ (ε h₀ p t₀ x₀ : ℝ) (J I : Set ℝ) (R : Ref) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
        IsAdmRef c δ₁ ε J R → ε ≤ ε₁ → 0 ≤ h₀ → ε * h₀ ≤ C₀ → 6 < p → I.OrdConnected → t₀ ∈ I → I ⊆ J → (∀ t ∈ I, t₀ ≤ t) →
        IsSolution 1 p t₀ I f f₀ → IsMassCoord t₀ x₀ I f y → weightedEnt R y f t₀ ≤ ENNReal.ofReal h₀ →
          ∃ d : ℝ → ℝ≥0∞, Measurable d ∧
            (∀ t ∈ I, weightedEnt R y f t + (∫⁻ s in Icc t₀ t, d s) ≤ ENNReal.ofReal (C * (h₀ + ε⁻¹))) ∧
            (∀ᵐ t, t ∈ I → (∫⁻ x : ℝ, entProd (fun v => f t (x, v))) ≤ 2 * d t + ENNReal.ofReal (C * slopeA ε t)) ∧
            ((∀ t ∈ J, ∀ y', R.r₀ t y' = 0) →
              ∀ t ∈ I, weightedEnt R y f t + (∫⁻ s in Icc t₀ t, d s) ≤ ENNReal.ofReal (C * (h₀ + 1))) := by
  obtain ⟨δ₁, hδ₁, c₅, hc₅, C₆, hC₆, Cd, hCd, himp⟩ := improve H hc
  have hcC := hc.one_le_C
  have hcC0 : 0 < c.C := by linarith
  have hC₆0 : 0 < C₆ := by linarith
  have hci : 1 ≤ c₅⁻¹ := (one_le_inv₀ hc₅.1).2 hc₅.2
  have hci0 : 0 < c₅⁻¹ := by linarith
  refine ⟨δ₁, hδ₁, fun C₀ hC₀ => ?_⟩
  obtain ⟨ε₁, hε₁, himp'⟩ := himp (2 * C₀ + 4 + 2 * C₆ * c.C ^ 2) (by nlinarith [mul_pos hC₆0 (pow_pos hcC0 2)])
  set Cf : ℝ := c₅⁻¹ * (3 + 2 * C₆) * (1 + c.C ^ 2) with hCf
  have hCf1 : 1 ≤ Cf := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hci (by linarith)) (by nlinarith [sq_nonneg c.C])
  refine ⟨ε₁, hε₁, max Cd Cf, hCd.trans (le_max_left _ _), ?_⟩
  intro ε h₀ p t₀ x₀ J I R f f₀ y hR hε hh₀ hεh hp hI ht₀ hIJ hIt hf hy h0
  have hε0 := hR.ε_pos
  have hε1 := hR.ε_le
  -- the bound with any number `n₀`
  have core : ∀ n₀ ≥ (0 : ℝ), (∫⁻ s in J, normY (R.r₀ s)) ≤ ENNReal.ofReal n₀ → ε * n₀ ^ 2 ≤ c.C ^ 2 → ∀ t ∈ I,
      weightedEnt R y f t + (∫⁻ s in Icc t₀ t, prodLow Cd ε f s) ≤ ENNReal.ofReal (c₅⁻¹ * (2 * h₀ + 3 + 2 * C₆ * n₀ ^ 2)) := by
    intro n₀ hn₀ hnr hεn t ht
    have hT := hIt t ht
    have hsubI : Icc t₀ t ⊆ I := hI.out ht₀ ht
    have hsubJ : Icc t₀ t ⊆ J := hsubI.trans hIJ
    have hfT : ∀ s ∈ Icc t₀ t, IsSolution 1 p t₀ (Icc t₀ s) f f₀ := fun s hs => by
      have hh : Icc t₀ s ⊆ I := (Icc_subset_Icc le_rfl hs.2).trans hsubI
      exact ⟨hf.meas, fun r hr => hf.nonneg r (hh hr), fun r hr => hf.bounded r (hh hr), hf.init,
        hf.mild.mono fun _ hz r hr => hz r (hh hr)⟩
    have hyT : ∀ s ∈ Icc t₀ t, IsMassCoord t₀ x₀ (Icc t₀ s) f y := fun s hs => by
      have hh : Icc t₀ s ⊆ I := (Icc_subset_Icc le_rfl hs.2).trans hsubI
      exact ⟨hy.base, fun r hr => hy.space r (hh hr), hy.time.mono fun _ hz r hr => hz r (hh hr),
        hy.cont.mono (prod_mono hh Subset.rfl)⟩
    have hmt : t ∈ Icc t₀ t := ⟨hT, le_rfl⟩
    obtain ⟨K, hK, -, -, hcr⟩ := adm_crude hc hR hp hT hsubJ (hfT t hmt) (hyT t hmt) (lt_of_le_of_lt h0 ENNReal.ofReal_lt_top)
    have hK0 : 0 < K := by linarith
    have hCn : 0 ≤ C₆ * n₀ ^ 2 := by positivity
    set B₀ : ℝ := 2 * h₀ + 3 + 2 * C₆ * n₀ ^ 2 with hB₀
    have hB0 : 0 ≤ B₀ := by rw [hB₀]; nlinarith
    have hE1 : 1 ≤ B₀ + 1 := by linarith
    have hεE : ε * (B₀ + 1) ≤ 2 * C₀ + 4 + 2 * C₆ * c.C ^ 2 := by
      have z1 : C₆ * (ε * n₀ ^ 2) ≤ C₆ * c.C ^ 2 := mul_le_mul_of_nonneg_left hεn hC₆0.le
      calc ε * (B₀ + 1) = 2 * (ε * h₀) + 4 * ε + 2 * (C₆ * (ε * n₀ ^ 2)) := by rw [hB₀]; ring
        _ ≤ _ := by linarith
    have hstep : ∀ s ∈ Icc t₀ t, (∀ r ∈ Icc t₀ s, weightedEnt R y f r ≤ ENNReal.ofReal (B₀ + 1)) →
        weightedEnt R y f s + ENNReal.ofReal c₅ * (∫⁻ r in Icc t₀ s, prodLow Cd ε f r) ≤ ENNReal.ofReal B₀ := by
      intro s hs hr
      have h1 := himp' ε h₀ p t₀ s x₀ (B₀ + 1) n₀ J R f f₀ y hR hε hh₀ hp hs.1 ((Icc_subset_Icc le_rfl hs.2).trans hsubJ) (hfT s hs)
        (hyT s hs) h0 hE1 hεE hn₀ hnr hr
      refine h1.trans (le_of_eq ?_)
      congr 1
      rw [hB₀]; ring
    have hind : ∀ n : ℕ, ∀ s ∈ Icc t₀ t, s ≤ t₀ + n / K → weightedEnt R y f s ≤ ENNReal.ofReal B₀ := by
      intro n
      induction n with
      | zero =>
        intro s hs hsn
        have : s = t₀ := le_antisymm (by simpa using hsn) hs.1
        rw [this]
        exact h0.trans (ENNReal.ofReal_le_ofReal (by rw [hB₀]; linarith))
      | succ n ih =>
        intro s hs hsn
        refine le_trans le_self_add (hstep s hs fun r hr => ?_)
        have hrt : r ∈ Icc t₀ t := ⟨hr.1, hr.2.trans hs.2⟩
        rcases le_total r (t₀ + n / K) with h2 | h2
        · exact (ih r hrt h2).trans (ENNReal.ofReal_le_ofReal (by linarith))
        · have h3 : t₀ ≤ t₀ + n / K := by
            have : 0 ≤ (n : ℝ) / K := by positivity
            linarith
          have h4 := hcr (t₀ + n / K) r h3 h2 hrt.2
          refine h4.trans ((add_le_add (ih _ ⟨h3, h2.trans hrt.2⟩ le_rfl) (ENNReal.ofReal_le_ofReal ?_)).trans
            (le_of_eq (ENNReal.ofReal_add hB0 zero_le_one).symm))
          have h5 : r - (t₀ + n / K) ≤ 1 / K := by
            have h6 := hr.2.trans hsn
            push_cast at h6
            rw [add_div] at h6
            linarith
          calc K * (r - (t₀ + n / K)) ≤ K * (1 / K) := mul_le_mul_of_nonneg_left h5 hK0.le
            _ = 1 := by field_simp
    obtain ⟨n, hn⟩ := exists_nat_ge ((t - t₀) * K)
    have hall : ∀ r ∈ Icc t₀ t, weightedEnt R y f r ≤ ENNReal.ofReal (B₀ + 1) := fun r hr => by
      refine (hind n r hr ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
      have h1 : t - t₀ ≤ n / K := (le_div_iff₀ hK0).2 hn
      linarith [hr.2]
    have hlast := hstep t hmt hall
    rw [ENNReal.ofReal_mul hci0.le]
    refine le_trans ?_ (mul_le_mul' le_rfl hlast)
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hci0.le, inv_mul_cancel₀ hc₅.1.ne', ENNReal.ofReal_one, one_mul]
    refine add_le_add (le_mul_of_one_le_left zero_le ?_) le_rfl
    rw [ENNReal.one_le_ofReal]; exact hci
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
  refine ⟨prodLow Cd ε f, prodLow_meas Cd ε hf.meas, fun t ht => ?_, Eventually.of_forall fun t _ => ?_, fun hr0 t ht => ?_⟩
  · have e1 : (c.C * ε ^ (-(1 / 2) : ℝ)) ^ 2 = c.C ^ 2 * ε⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (ε ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul hε0.le, ← Real.rpow_neg_one]
      norm_num
    refine (core (c.C * ε ^ (-(1 / 2) : ℝ)) (by positivity) hR.r₀_norm (by rw [e1]; field_simp; exact le_rfl) t ht).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [e1]
    have hx : 0 ≤ h₀ + ε⁻¹ := by linarith
    calc c₅⁻¹ * (2 * h₀ + 3 + 2 * C₆ * (c.C ^ 2 * ε⁻¹)) ≤ c₅⁻¹ * ((3 + 2 * C₆) * (1 + c.C ^ 2) * (h₀ + ε⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ hci0.le
          have w1 : 0 ≤ c.C ^ 2 := sq_nonneg _
          have w2 : 0 ≤ C₆ * (c.C ^ 2 * h₀) := by positivity
          have w3 : 0 ≤ C₆ * h₀ := by positivity
          have w4 : 0 ≤ c.C ^ 2 * h₀ := by positivity
          have w5 : 0 ≤ c.C ^ 2 * ε⁻¹ := by positivity
          have w6 : 0 ≤ C₆ * ε⁻¹ := by positivity
          nlinarith
      _ = Cf * (h₀ + ε⁻¹) := by rw [hCf]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx
  · refine (prodLow_spec Cd ε f t).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (slopeA_pos hε0 t).le
  · have hz : (∫⁻ s in J, normY (R.r₀ s)) ≤ ENNReal.ofReal 0 := by
      rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
      refine setLIntegral_eq_zero hR.conn.measurableSet fun s hs => ?_
      simp [normY, hr0 s hs]
    refine (core 0 le_rfl hz (by nlinarith [sq_nonneg c.C]) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hx : 0 ≤ h₀ + 1 := by linarith
    calc c₅⁻¹ * (2 * h₀ + 3 + 2 * C₆ * 0 ^ 2) ≤ c₅⁻¹ * ((3 + 2 * C₆) * (1 + c.C ^ 2) * (h₀ + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hci0.le
          have w1 : 0 ≤ c.C ^ 2 := sq_nonneg _
          have w2 : 0 ≤ C₆ * (c.C ^ 2 * h₀) := by positivity
          have w3 : 0 ≤ C₆ * h₀ := by positivity
          have w4 : 0 ≤ c.C ^ 2 * h₀ := by positivity
          have w5 : 0 ≤ C₆ * c.C ^ 2 := by positivity
          nlinarith
      _ = Cf * (h₀ + 1) := by rw [hCf]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx

end GasFollowsEuler
