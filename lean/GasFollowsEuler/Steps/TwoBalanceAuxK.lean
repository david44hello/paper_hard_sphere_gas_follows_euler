-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBalanceAuxI

public import GasFollowsEuler.Steps.TwoBalanceAuxJ

import Mathlib.Tactic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the dense gas over all dyadic time intervals
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

open scoped Classical in
/-- `ρ² r_b` where the gas is not near the state `S`, and `0` else. -/
noncomputable def farG (κ₀ : ℝ) (S : ℝ → ℝ → State) (f : ℝ → Phase → ℝ) (q x : ℝ) : ℝ≥0∞ :=
  if velEnt (fun v => f q (x, v)) (S q x).gas ≤ κ₀ then 0 else
    ENNReal.ofReal (dens (fun v => f q (x, v)) ^ 2 * bulkRadius (fun v => f q (x, v)))

/-- The entropy production on a part of the `j`-th interval. -/
lemma dy_prod {ε Cd : ℝ} (hε : 0 < ε) (hCd : 1 ≤ Cd) {t₀ T s t : ℝ} {j : ℕ} (hs : t₀ ≤ s) (ht : t ≤ T) (hs' : dyL ε j ≤ s)
    (ht' : t ≤ (dyA ε j)⁻¹) (h0 : 0 ≤ s) {f : ℝ → Phase → ℝ} {d : ℝ → ℝ≥0∞} (hd : Measurable d)
    (hprod : ∀ᵐ q, q ∈ Icc t₀ T → (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) ≤ 2 * d q + ENNReal.ofReal (Cd * slopeA ε q)) :
    totalProd f s t ≤ 2 * (∫⁻ q in Icc t₀ T, d q) + ENNReal.ofReal (2 * Cd) := by
  have hA := dyA_pos hε j
  unfold totalProd
  have h1 : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, entProd (fun v => f q (x, v))) ≤
      ∫⁻ q in Icc s t, (2 * d q + ENNReal.ofReal (Cd * (2 * dyA ε j))) := by
    refine setLIntegral_mono_ae' measurableSet_Icc ?_
    filter_upwards [hprod] with q hq hqs
    refine (hq ⟨hs.trans hqs.1, hqs.2.trans ht⟩).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (dy_slope hε ⟨hs'.trans hqs.1, hqs.2.trans ht'⟩) (by linarith)
  refine h1.trans ?_
  rw [lintegral_add_left (hd.const_mul 2), lintegral_const_mul _ hd, setLIntegral_const, Real.volume_Icc]
  refine add_le_add (mul_le_mul' le_rfl (lintegral_mono_set (Icc_subset_Icc hs ht))) ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : t - s ≤ (dyA ε j)⁻¹ := by linarith
  calc Cd * (2 * dyA ε j) * (t - s) ≤ Cd * (2 * dyA ε j) * (dyA ε j)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * Cd := by field_simp

/-- **Dense gas over all times.** The factor `A² + 𝖱𝖻` is `slopeA ε q ^ 2 + Rb q`. -/
lemma dense_sum {b : ℝ} (hb : 0 < b) (hb4 : b ≤ 1 / 400) {κ₀ : ℝ} (hκ : κ₀ ∈ Ioc (0 : ℝ) 1) {m B : ℝ} (hm : 0 < m) :
    ∃ C ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ CK ≥ (1 : ℝ), ∀ (ε p t₀ T E Cd : ℝ) (S : ℝ → ℝ → State)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (Rb : ℝ → ℝ) (d : ℝ → ℝ≥0∞), 0 < ε → ε ≤ ε₁ → 6 < p → 0 ≤ t₀ → t₀ ≤ T →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → 1 ≤ E → 1 ≤ Cd → ε * E ≤ K₁ →
      (∀ q ∈ Icc t₀ T, Measurable fun z : Phase => (S q z.1).gas z.2) → (∀ q ∈ Icc t₀ T, ∀ x, (S q x).InBox m B) →
      (∀ q ∈ Icc t₀ T, relEnt (f q) (fun z => (S q z.1).gas z.2) ≤ ENNReal.ofReal E) → Measurable d →
      (∀ᵐ q, q ∈ Icc t₀ T → (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) ≤ 2 * d q + ENNReal.ofReal (Cd * slopeA ε q)) →
      ((∀ t ∈ Icc t₀ T, Rb t ≤ Cd * ε * slopeA ε t ^ (3 / 2 - 8 * b : ℝ)) ∨
        ((∀ t ∈ Icc t₀ T, Rb t ≤ Cd * ε ^ (3 - 16 * b : ℝ)) ∧ ∀ t ∈ Icc t₀ T, ε ^ 2 ≤ slopeA ε t)) →
        (∫⁻ q in Icc t₀ T, ENNReal.ofReal (slopeA ε q ^ 2 + Rb q) * ∫⁻ x : ℝ, farG κ₀ S f q x) ≤
          ENNReal.ofReal (CK * Cd ^ 2 * (Real.log (1 / ε) ^ 2)⁻¹) * (1 + ∫⁻ q in Icc t₀ T, d q) +
            ENNReal.ofReal (C * Cd * ε ^ (1 / 2 : ℝ) * E) := by
  obtain ⟨Λ₀, hΛ₀, C₁, hC₁, hfar⟩ := far_general (B := B) hm hκ
  obtain ⟨hr0, hr1⟩ := dyR_bounds
  have hC₁0 : 0 < C₁ := by linarith
  have hΛ0 : 0 < Λ₀ := by linarith
  set S₀ : ℝ := (1 - dyR)⁻¹ with hS₀
  have hS1 : 1 ≤ S₀ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hS0 : 0 < S₀ := by linarith
  refine ⟨16 * C₁ * S₀, by nlinarith, fun K₁ hK₁ => ?_⟩
  have hK0 : 0 < K₁ := by linarith
  refine ⟨(Λ₀ ^ 8)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))⟩, 3888 * S₀ * C₁ * K₁ ^ 2,
    by nlinarith [one_le_pow₀ (n := 2) hK₁, mul_le_mul hS1 hC₁ zero_le_one hS0.le], ?_⟩
  intro ε p t₀ T E Cd S f f₀ Rb d hε0 hε₁ hp ht₀ hT hf hE hCd hEK hSm hbox hent hd hprod hcase
  have hε1 : ε < 1 := lt_of_le_of_lt hε₁ (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hεI : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε0, hε1.le⟩
  have hE0 : 0 < E := by linarith
  have hCd0 : 0 < Cd := by linarith
  set L : ℝ := Real.log (1 / ε) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hεL : ε * L ≤ 1 := by
    have h1 : L ≤ 1 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
    calc ε * L ≤ ε * (1 / ε - 1) := mul_le_mul_of_nonneg_left h1 hε0.le
      _ = 1 - ε := by field_simp
      _ ≤ 1 := by linarith
  set D : ℝ≥0∞ := ∫⁻ q in Icc t₀ T, d q with hD
  set Φ : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (slopeA ε q ^ 2 + Rb q) * ∫⁻ x : ℝ, farG κ₀ S f q x with hΦ
  set X : ℝ := C₁ * (1 + 8 * (E / L)) ^ 2 with hX
  have hX0 : 0 < X := by positivity
  set Z : ℝ≥0∞ := ENNReal.ofReal (16 * Cd * ε ^ 2) * (ENNReal.ofReal X * (ENNReal.ofReal (3 * Cd) * (1 + D))) +
    ENNReal.ofReal (16 * Cd * ε ^ (1 / 2 : ℝ) * (C₁ * E)) with hZ
  -- one interval
  have hone : ∀ j : ℕ, (∫⁻ q in Icc t₀ T ∩ Icc (dyL ε j) (dyA ε j)⁻¹, Φ q) ≤ ENNReal.ofReal (dyR ^ j) * Z := by
    intro j
    rcases (Icc t₀ T ∩ Icc (dyL ε j) (dyA ε j)⁻¹).eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    have hA := dyA_pos hε0 j
    have hrj : 0 < dyR ^ j := pow_pos hr0 j
    obtain ⟨M, hM0, hM1, hM2, hM3⟩ := dy_factor hb hb4 hεI hCd hcase j inter_subset_left inter_subset_right hne
    rw [Icc_inter_Icc] at hne hM1 ⊢
    set s : ℝ := t₀ ⊔ dyL ε j with hs
    set t : ℝ := T ⊓ (dyA ε j)⁻¹ with ht
    have hst : s ≤ t := nonempty_Icc.1 hne
    have hs1 : t₀ ≤ s := le_sup_left
    have hs2 : dyL ε j ≤ s := le_sup_right
    have ht1 : t ≤ T := inf_le_left
    have ht2 : t ≤ (dyA ε j)⁻¹ := inf_le_right
    have hsub : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs1 ht1
    set Λ : ℝ := dyA ε j ^ (-(1 / 8) : ℝ) with hΛ
    have hΛpos : 0 < Λ := Real.rpow_pos_of_pos hA _
    have hΛge : Λ₀ ≤ Λ := by
      have h1 : dyA ε j ≤ (Λ₀ ^ 8)⁻¹ := (dyA_le hε0 j).trans hε₁
      calc Λ₀ = ((Λ₀ ^ 8)⁻¹) ^ (-(1 / 8) : ℝ) := by
            rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hA h1 (by norm_num)
    have hlog : L / 8 ≤ Real.log Λ := by
      rw [hΛ, Real.log_rpow hA, hL, one_div, Real.log_inv]
      have := Real.log_le_log hA (dyA_le hε0 j)
      linarith
    have hlog0 : 0 < Real.log Λ := lt_of_lt_of_le (by positivity) hlog
    have hEl : E / Real.log Λ ≤ 8 * (E / L) := by
      calc E / Real.log Λ ≤ E / (L / 8) := by gcongr
        _ = _ := by field_simp
    have hEl0 : 0 ≤ E / Real.log Λ := by positivity
    have h1 := hfar p t₀ s t E Λ (Icc t₀ T) S f f₀ hp ordConnected_Icc ⟨le_rfl, hT⟩ ⟨hs1.trans hst, ht1⟩ hs1 hst hf hE
      (fun q hq => hSm q (hsub hq)) (fun q hq => hbox q (hsub hq)) (fun q hq => hent q (hsub hq)) hΛge
    have h2 := dy_prod hε0 hCd hs1 ht1 hs2 ht2 (ht₀.trans hs1) hd hprod
    have h3 : (∫⁻ q in Icc s t, Φ q) ≤ ENNReal.ofReal M * ∫⁻ q in Icc s t, ∫⁻ x : ℝ, farG κ₀ S f q x := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hM1 q hq)) le_rfl
    have h4 : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, farG κ₀ S f q x) ≤
        ENNReal.ofReal X * (ENNReal.ofReal (3 * Cd) * (1 + D)) + ENNReal.ofReal (C₁ * E * dyA ε j ^ (-(9 / 8) : ℝ)) := by
      refine h1.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
      · have e1 : ENNReal.ofReal (C₁ * (E / Real.log Λ) ^ 2) ≤ ENNReal.ofReal X * 1 := by
          rw [mul_one]
          apply ENNReal.ofReal_le_ofReal
          rw [hX]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEl0 (by linarith) 2) hC₁0.le
        have e2 : ENNReal.ofReal (C₁ * (1 + E / Real.log Λ) ^ 2) ≤ ENNReal.ofReal X := by
          apply ENNReal.ofReal_le_ofReal
          rw [hX]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC₁0.le
        refine (add_le_add e1 (mul_le_mul' e2 h2)).trans ?_
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        have e3 : (1 : ℝ≥0∞) + ENNReal.ofReal (2 * Cd) ≤ ENNReal.ofReal (3 * Cd) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have e4 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (3 * Cd) := by
          rw [← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        calc 1 + (2 * D + ENNReal.ofReal (2 * Cd)) = (1 + ENNReal.ofReal (2 * Cd)) + 2 * D := by ring
          _ ≤ ENNReal.ofReal (3 * Cd) + ENNReal.ofReal (3 * Cd) * D := add_le_add e3 (mul_le_mul' e4 le_rfl)
          _ = _ := by ring
      · have e5 : t - s ≤ (dyA ε j)⁻¹ := by
          have : 0 ≤ s := ht₀.trans hs1
          linarith
        have e6 : Λ * (dyA ε j)⁻¹ = dyA ε j ^ (-(9 / 8) : ℝ) := by
          rw [hΛ, ← Real.rpow_neg_one (dyA ε j), ← Real.rpow_add hA]; norm_num
        calc C₁ * Λ * (t - s) * E = C₁ * E * (Λ * (t - s)) := by ring
          _ ≤ C₁ * E * (Λ * (dyA ε j)⁻¹) := by gcongr
          _ = _ := by rw [e6]
    refine h3.trans ((mul_le_mul' le_rfl h4).trans ?_)
    rw [mul_add (ENNReal.ofReal M), hZ, mul_add (ENNReal.ofReal (dyR ^ j))]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc (ENNReal.ofReal (dyR ^ j)), ← ENNReal.ofReal_mul hrj.le]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc M ≤ 16 * Cd * (ε ^ 2 * dyR ^ j) := hM2
        _ = _ := by ring
    · rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul hrj.le]
      apply ENNReal.ofReal_le_ofReal
      calc M * (C₁ * E * dyA ε j ^ (-(9 / 8) : ℝ)) = C₁ * E * (M * dyA ε j ^ (-(9 / 8) : ℝ)) := by ring
        _ ≤ C₁ * E * (16 * Cd * (ε ^ (1 / 2 : ℝ) * dyR ^ j)) := mul_le_mul_of_nonneg_left hM3 (by positivity)
        _ = _ := by ring
  -- the sum
  have hcov : Icc t₀ T ⊆ ⋃ j : ℕ, Icc t₀ T ∩ Icc (dyL ε j) (dyA ε j)⁻¹ := fun q hq => by
    obtain ⟨j, hj⟩ := dy_cover hε0 (ht₀.trans hq.1)
    exact mem_iUnion.2 ⟨j, hq, hj⟩
  have hgeo : (∑' j : ℕ, ENNReal.ofReal (dyR ^ j)) = ENNReal.ofReal S₀ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hr0.le j) (summable_geometric_of_lt_one hr0.le hr1),
      tsum_geometric_of_lt_one hr0.le hr1]
  calc (∫⁻ q in Icc t₀ T, Φ q) ≤ ∫⁻ q in ⋃ j : ℕ, Icc t₀ T ∩ Icc (dyL ε j) (dyA ε j)⁻¹, Φ q := lintegral_mono_set hcov
    _ ≤ ∑' j : ℕ, ∫⁻ q in Icc t₀ T ∩ Icc (dyL ε j) (dyA ε j)⁻¹, Φ q := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (dyR ^ j) * Z := ENNReal.tsum_le_tsum hone
    _ = ENNReal.ofReal S₀ * Z := by rw [ENNReal.tsum_mul_right, hgeo]
    _ ≤ _ := by
      rw [hZ, mul_add (ENNReal.ofReal S₀)]
      refine add_le_add ?_ (le_of_eq ?_)
      · rw [← mul_assoc (ENNReal.ofReal X), ← ENNReal.ofReal_mul hX0.le, ← mul_assoc (ENNReal.ofReal (16 * Cd * ε ^ 2)),
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hS0.le]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have e1 : ε * (1 + 8 * (E / L)) ≤ 9 * K₁ / L := by
          rw [le_div_iff₀ hL0]
          calc ε * (1 + 8 * (E / L)) * L = ε * L + 8 * (ε * E) := by field_simp
            _ ≤ 1 + 8 * K₁ := by linarith
            _ ≤ 9 * K₁ := by linarith
        have e2 : (ε * (1 + 8 * (E / L))) ^ 2 ≤ (9 * K₁ / L) ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
        calc S₀ * (16 * Cd * ε ^ 2 * (X * (3 * Cd))) = 48 * S₀ * C₁ * Cd ^ 2 * (ε * (1 + 8 * (E / L))) ^ 2 := by rw [hX]; ring
          _ ≤ 48 * S₀ * C₁ * Cd ^ 2 * (9 * K₁ / L) ^ 2 := mul_le_mul_of_nonneg_left e2 (by positivity)
          _ = _ := by rw [div_pow]; ring
      · rw [← ENNReal.ofReal_mul hS0.le]
        congr 1; ring

end TwoBal

end GasFollowsEuler
