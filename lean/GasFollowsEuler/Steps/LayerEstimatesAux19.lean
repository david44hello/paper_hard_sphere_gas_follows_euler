-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux18

@[expose] public section

/-! # Tools for the initial layer, 19: the entropy after the layer -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The integral over the phase space of a product bound. -/
lemma ent_integral {p a b c X : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hX : 0 ≤ X) {R : Phase → ℝ}
    (h : ∀ᵐ z : Phase, R z ≤ a * Real.exp (-c * |z.1|) * ang z.2 ^ (-(p - 2)) +
      (Icc (-X) X).indicator (fun _ => b) z.1 * ang z.2 ^ (-(p - 2))) :
    ∫⁻ z : Phase, ENNReal.ofReal (R z) ≤
      ENNReal.ofReal ((a * ((1 + 2 / c ^ 2) * Real.pi) + b * (2 * X)) * ∫ v : Vec3, ang v ^ (-(p - 2))) := by
  set w : Vec3 → ℝ := fun v => ang v ^ (-(p - 2)) with hw
  have hwn : ∀ v, 0 ≤ w v := fun v => (tp_pos _ v).le
  have hwi : Integrable w volume := integrable_ang_rpow_neg (by linarith)
  set A : ℝ → ℝ := fun x => a * ((1 + 2 / c ^ 2) * (1 + x ^ 2)⁻¹) with hA
  set I : ℝ → ℝ≥0∞ := (Icc (-X) X).indicator (fun _ => ENNReal.ofReal b) with hI
  have hAm : Measurable A := by rw [hA]; fun_prop
  have hIm : Measurable I := measurable_const.indicator measurableSet_Icc
  have hAi : Integrable A volume := (integrable_inv_one_add_sq.const_mul _).const_mul _
  have hA0 : ∀ x, 0 ≤ A x := fun x => by rw [hA]; positivity
  have h1 : ∀ᵐ z : Phase, ENNReal.ofReal (R z) ≤ (ENNReal.ofReal (A z.1) + I z.1) * ENNReal.ofReal (w z.2) := by
    filter_upwards [h] with z hz
    have k1 := exp_abs_le hc z.1
    have k2 : R z ≤ A z.1 * w z.2 + (Icc (-X) X).indicator (fun _ => b) z.1 * w z.2 := by
      refine hz.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (hwn _)) _)
      rw [hA]; exact mul_le_mul_of_nonneg_left k1 ha
    refine (ENNReal.ofReal_le_ofReal k2).trans (le_of_eq ?_)
    have k3 : 0 ≤ (Icc (-X) X).indicator (fun _ => b) z.1 := indicator_nonneg (fun _ _ => hb) _
    rw [ENNReal.ofReal_add (mul_nonneg (hA0 _) (hwn _)) (mul_nonneg k3 (hwn _)), ENNReal.ofReal_mul (hA0 _), ENNReal.ofReal_mul k3, add_mul]
    congr 2
    rw [hI]
    by_cases hx : z.1 ∈ Icc (-X) X
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  refine (lintegral_mono_ae h1).trans ?_
  have hm1 : AEMeasurable (fun x : ℝ => ENNReal.ofReal (A x) + I x) volume := (hAm.ennreal_ofReal.add hIm).aemeasurable
  have hm2 : AEMeasurable (fun v : Vec3 => ENNReal.ofReal (w v)) volume := (tp_meas _).ennreal_ofReal.aemeasurable
  have e1 : ∫⁻ z : Phase, (ENNReal.ofReal (A z.1) + I z.1) * ENNReal.ofReal (w z.2) =
      (∫⁻ x : ℝ, (ENNReal.ofReal (A x) + I x)) * ∫⁻ v : Vec3, ENNReal.ofReal (w v) := by
    rw [Measure.volume_eq_prod]; exact lintegral_prod_mul hm1 hm2
  have e2 : ∫⁻ x : ℝ, (ENNReal.ofReal (A x) + I x) = ENNReal.ofReal (a * ((1 + 2 / c ^ 2) * Real.pi)) + ENNReal.ofReal (b * (2 * X)) := by
    rw [lintegral_add_left hAm.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hAi (Eventually.of_forall hA0)]
    congr 1
    · congr 1
      rw [hA, integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
    · rw [hI, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hb]
      congr 2; ring
  rw [e1, e2, ← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hwn), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

/-- **Step 6: the entropy after the layer.** -/
lemma ent_layer {p m B W K κ L c₅ C₅ ℓ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hW : 1 ≤ W) (hK : 0 ≤ K) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1 / 16) (hκ2 : 4 * κ ≤ bet B * m) (hL : 1 ≤ L) (hC₅ : 0 ≤ C₅) (hℓ : 1 ≤ ℓ) :
    ∃ Cf ≥ (1 : ℝ), ∃ ts ≥ (2 : ℝ), ∀ t₀ ≥ ts, ∀ (S : ℝ → State) (u : Phase → ℝ), (∀ x, (S x).InBox m B) → (∀ z, 0 ≤ u z) → PB p W u →
      PB p (t₀ ^ (-1 + κ)) (fun z => u z - (S z.1).gas z.2) →
      (∀ᵐ z : Phase, |u z - (S z.1).gas z.2| ≤ K * t₀ ^ (-1 + κ) * (t₀ ^ (-2 : ℝ) * ang z.2 ^ (-p) + Gw (bet B) z.2)) →
      (∀ᵐ z : Phase, 2 * L * t₀ ≤ |z.1| → |u z - (S z.1).gas z.2| ≤ C₅ * t₀ ^ c₅ * Real.exp (-|z.1| / (2 * ℓ)) * ang z.2 ^ (-p)) →
        relEnt u (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal (Cf * t₀ ^ (-κ)) := by
  have hB0 : 0 < B := by linarith
  have hβ := bet_pos hB0
  set β := bet B with hβd
  obtain ⟨Cl, hCl, hlin⟩ := rel_lin hm hB hW
  obtain ⟨Cs, hCs, hsmall⟩ := rel_small hm hB
  obtain ⟨C₆, hC₆, hG⟩ := gau_poly (β := β / 2) (by positivity) (q := p) (by linarith)
  have hℓ0 : 0 < ℓ := by linarith
  set c : ℝ := 1 / (4 * ℓ) with hc
  have hc0 : 0 < c := by positivity
  set J₂ : ℝ := ∫ v : Vec3, ang v ^ (-(p - 2)) with hJ₂
  have hJ₂0 : 0 ≤ J₂ := integral_nonneg fun v => (tp_pos _ v).le
  set X₀ : ℝ := (1 + 2 / c ^ 2) * Real.pi with hX₀
  have hX₀0 : 0 < X₀ := by have := Real.pi_pos; positivity
  set cB : ℝ := Cs + Cl * K * (1 + C₆) with hcB
  have hcB0 : 0 ≤ cB := by positivity
  have hev : ∀ᶠ t₀ : ℝ in atTop, t₀ ^ (c₅ + κ) * Real.exp (-(1 / (2 * ℓ)) * t₀) ≤ 1 :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c₅ + κ) (1 / (2 * ℓ)) (by positivity)).eventually (gt_mem_nhds one_pos)).mono
      fun x hx => hx.le
  obtain ⟨ts, hts⟩ := eventually_atTop.mp hev
  have hCf0 : 0 ≤ (Cl * C₅ * X₀ + cB * (4 * L)) * J₂ := by positivity
  refine ⟨(Cl * C₅ * X₀ + cB * (4 * L)) * J₂ + 1, by linarith, max 2 ts, le_max_left _ _, ?_⟩
  intro t₀ ht₀ S u hS hu huW h1 h2 h3
  have ht2 : 2 ≤ t₀ := (le_max_left _ _).trans ht₀
  have ht0 : 0 < t₀ := by linarith
  have ht1 : 1 ≤ t₀ := by linarith
  have hE := hts t₀ ((le_max_right _ _).trans ht₀)
  have hpw : ∀ q : ℝ, 0 < t₀ ^ q := fun q => Real.rpow_pos_of_pos ht0 q
  set lg := Real.log t₀ with hlg
  have hexplg : ∀ c : ℝ, Real.exp (c * lg) = t₀ ^ c := fun c => by rw [Real.rpow_def_of_pos ht0, mul_comm]
  set ε : ℝ := t₀ ^ (-1 + κ) with hε
  have hε0 : 0 < ε := hpw _
  -- the two numbers
  set a : ℝ := Cl * C₅ * t₀ ^ (-κ) with ha
  have ha0 : 0 ≤ a := by have := hpw (-κ); positivity
  set b : ℝ := Cs * t₀ ^ (5 / 8 : ℝ) * ε ^ 2 + Cl * K * ε * (t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) with hb
  have hb0 : 0 ≤ b := by
    have l1 := hpw (5 / 8); have l2 := hpw (-2); have l3 := hpw (-(β * m / 2)); positivity
  have hLt : 0 ≤ 2 * L * t₀ := by positivity
  have hpoint : ∀ᵐ z : Phase, relDensity (u z) ((S z.1).gas z.2) ≤ a * Real.exp (-c * |z.1|) * ang z.2 ^ (-(p - 2)) +
      (Icc (-(2 * L * t₀)) (2 * L * t₀)).indicator (fun _ => b) z.1 * ang z.2 ^ (-(p - 2)) := by
    filter_upwards [huW, h1, h2, h3] with z k0 k1 k2 k3
    have hav := one_le_ang z.2
    have hav0 := ang_pos z.2
    have hT0 := tp_pos p z.2
    have hw0 := tp_pos (p - 2) z.2
    have hwT : ang z.2 ^ 2 * ang z.2 ^ (-p) = ang z.2 ^ (-(p - 2)) := by
      rw [show -(p - 2) = (2 : ℕ) + -p by push_cast; ring, Real.rpow_add hav0, Real.rpow_natCast]
    have huW' : u z ≤ W := by
      have l1 : ang z.2 ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hav (by linarith)
      calc u z ≤ |u z| := le_abs_self _
        _ ≤ W * ang z.2 ^ (-p) := k0
        _ ≤ W * 1 := mul_le_mul_of_nonneg_left l1 (by linarith)
        _ = W := mul_one W
    have hL1 := hlin (S z.1) (hS z.1) z.2 (u z) (hu z) huW'
    set d := |u z - (S z.1).gas z.2| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    have hexp0 := Real.exp_pos (-c * |z.1|)
    by_cases hx : 2 * L * t₀ ≤ |z.1|
    · -- far away
      have k4 := k3 hx
      have k5 : Real.exp (-|z.1| / (2 * ℓ)) ≤ Real.exp (-c * |z.1|) * Real.exp (-(1 / (2 * ℓ)) * t₀) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have e1 : -|z.1| / (2 * ℓ) = -c * |z.1| + -c * |z.1| := by rw [hc]; field_simp; ring
        have e2 : c * |z.1| ≥ 1 / (2 * ℓ) * t₀ := by
          have l1 : 2 * t₀ ≤ |z.1| := by nlinarith
          have l2 := mul_le_mul_of_nonneg_left l1 hc0.le
          have l3 : c * (2 * t₀) = 1 / (2 * ℓ) * t₀ := by rw [hc]; field_simp; ring
          linarith
        rw [e1]; linarith
      have k6 : t₀ ^ c₅ * Real.exp (-(1 / (2 * ℓ)) * t₀) ≤ t₀ ^ (-κ) := by
        have e1 : t₀ ^ c₅ = t₀ ^ (c₅ + κ) * t₀ ^ (-κ) := by rw [← Real.rpow_add ht0]; congr 1; ring
        rw [e1]
        calc _ = (t₀ ^ (c₅ + κ) * Real.exp (-(1 / (2 * ℓ)) * t₀)) * t₀ ^ (-κ) := by ring
          _ ≤ 1 * t₀ ^ (-κ) := mul_le_mul_of_nonneg_right hE (hpw _).le
          _ = _ := one_mul _
      have k7 : 0 ≤ (Icc (-(2 * L * t₀)) (2 * L * t₀)).indicator (fun _ => b) z.1 * ang z.2 ^ (-(p - 2)) :=
        mul_nonneg (indicator_nonneg (fun _ _ => hb0) _) hw0.le
      have k8 : Cl * ang z.2 ^ 2 * d ≤ a * Real.exp (-c * |z.1|) * ang z.2 ^ (-(p - 2)) := by
        have l1 := hpw c₅
        calc _ ≤ Cl * ang z.2 ^ 2 * (C₅ * t₀ ^ c₅ * (Real.exp (-c * |z.1|) * Real.exp (-(1 / (2 * ℓ)) * t₀)) * ang z.2 ^ (-p)) := by
              refine mul_le_mul_of_nonneg_left (k4.trans ?_) (by positivity)
              gcongr
          _ = Cl * C₅ * (t₀ ^ c₅ * Real.exp (-(1 / (2 * ℓ)) * t₀)) * Real.exp (-c * |z.1|) * (ang z.2 ^ 2 * ang z.2 ^ (-p)) := by ring
          _ ≤ Cl * C₅ * t₀ ^ (-κ) * Real.exp (-c * |z.1|) * (ang z.2 ^ 2 * ang z.2 ^ (-p)) := by gcongr
          _ = _ := by rw [hwT]
      linarith
    · -- the middle
      have hmem : z.1 ∈ Icc (-(2 * L * t₀)) (2 * L * t₀) := abs_le.mp (not_le.mp hx).le
      rw [indicator_of_mem hmem]
      have k7 : 0 ≤ a * Real.exp (-c * |z.1|) * ang z.2 ^ (-(p - 2)) := by positivity
      have hr1 := hpw (5 / 8)
      have hr2 := hpw (-2)
      have hr3 := hpw (-(β * m / 2))
      suffices hs : relDensity (u z) ((S z.1).gas z.2) ≤ b * ang z.2 ^ (-(p - 2)) by linarith
      by_cases hv : ‖z.2‖ ^ 2 ≤ m * lg
      · refine (hsmall (S z.1) (hS z.1) z.2 (u z) lg (hu z) hv).trans ?_
        rw [hexplg, ← sq_abs]
        have l1 : d ^ 2 ≤ (ε * ang z.2 ^ (-p)) ^ 2 := pow_le_pow_left₀ hd0 k1 2
        have l2 : (ang z.2 ^ (-p)) ^ 2 ≤ ang z.2 ^ (-(p - 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hav0.le]
          exact Real.rpow_le_rpow_of_exponent_le hav (by push_cast; linarith)
        have l3 : 0 ≤ Cl * K * ε * (t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) * ang z.2 ^ (-(p - 2)) := by positivity
        calc _ ≤ Cs * t₀ ^ (5 / 8 : ℝ) * (ε ^ 2 * (ang z.2 ^ (-p)) ^ 2) := by rw [← mul_pow]; gcongr
          _ ≤ Cs * t₀ ^ (5 / 8 : ℝ) * (ε ^ 2 * ang z.2 ^ (-(p - 2))) := by gcongr
          _ = Cs * t₀ ^ (5 / 8 : ℝ) * ε ^ 2 * ang z.2 ^ (-(p - 2)) := by ring
          _ ≤ Cs * t₀ ^ (5 / 8 : ℝ) * ε ^ 2 * ang z.2 ^ (-(p - 2)) +
              Cl * K * ε * (t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) * ang z.2 ^ (-(p - 2)) := by linarith
          _ = _ := by rw [hb]; ring
      · have hv := not_le.mp hv
        have l1 : Gw β z.2 ≤ t₀ ^ (-(β * m / 2)) * (C₆ * ang z.2 ^ (-p)) := by
          have e1 : Gw β z.2 = Real.exp (-(β / 2) * ‖z.2‖ ^ 2) * Real.exp (-(β / 2) * ‖z.2‖ ^ 2) := by
            unfold Gw; rw [← Real.exp_add]; congr 1; ring
          have e2 : Real.exp (-(β / 2) * ‖z.2‖ ^ 2) ≤ t₀ ^ (-(β * m / 2)) := by
            rw [← hexplg]
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_left hv.le (by positivity : 0 ≤ β / 2)
            linarith
          rw [e1]
          exact mul_le_mul e2 (hG z.2) (Real.exp_pos _).le hr3.le
        have l2 : d ≤ K * ε * ((t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) * ang z.2 ^ (-p)) := by
          refine k2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          calc _ ≤ t₀ ^ (-2 : ℝ) * ang z.2 ^ (-p) + t₀ ^ (-(β * m / 2)) * (C₆ * ang z.2 ^ (-p)) := add_le_add le_rfl l1
            _ = _ := by ring
        refine hL1.trans ?_
        have l3 : 0 ≤ Cs * t₀ ^ (5 / 8 : ℝ) * ε ^ 2 * ang z.2 ^ (-(p - 2)) := by positivity
        calc _ ≤ Cl * ang z.2 ^ 2 * (K * ε * ((t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) * ang z.2 ^ (-p))) :=
              mul_le_mul_of_nonneg_left l2 (by positivity)
          _ = Cl * K * ε * (t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) * (ang z.2 ^ 2 * ang z.2 ^ (-p)) := by ring
          _ = Cl * K * ε * (t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) * ang z.2 ^ (-(p - 2)) := by rw [hwT]
          _ ≤ Cs * t₀ ^ (5 / 8 : ℝ) * ε ^ 2 * ang z.2 ^ (-(p - 2)) +
              Cl * K * ε * (t₀ ^ (-2 : ℝ) + C₆ * t₀ ^ (-(β * m / 2))) * ang z.2 ^ (-(p - 2)) := by linarith
          _ = _ := by rw [hb]; ring
  have hint := ent_integral hp ha0 hb0 hc0 hLt hpoint
  unfold relEnt
  refine hint.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the powers
  have hP := hpw (-κ)
  have hbt : b * t₀ ≤ cB * t₀ ^ (-κ) := by
    have e1 : t₀ ^ (5 / 8 : ℝ) * ε ^ 2 * t₀ ≤ t₀ ^ (-κ) := by
      have : t₀ ^ (5 / 8 : ℝ) * ε ^ 2 * t₀ = t₀ ^ (5 / 8 + 2 * (-1 + κ) + 1) := by
        rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]
        congr 3; push_cast; ring
      rw [this]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have e2 : ε * t₀ ^ (-2 : ℝ) * t₀ ≤ t₀ ^ (-κ) := by
      have : ε * t₀ ^ (-2 : ℝ) * t₀ = t₀ ^ (-1 + κ + -2 + 1) := by
        rw [hε, ← Real.rpow_add ht0, ← Real.rpow_add_one ht0.ne']
      rw [this]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have e3 : ε * t₀ ^ (-(β * m / 2)) * t₀ ≤ t₀ ^ (-κ) := by
      have : ε * t₀ ^ (-(β * m / 2)) * t₀ = t₀ ^ (-1 + κ + -(β * m / 2) + 1) := by
        rw [hε, ← Real.rpow_add ht0, ← Real.rpow_add_one ht0.ne']
      rw [this]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    calc b * t₀ = Cs * (t₀ ^ (5 / 8 : ℝ) * ε ^ 2 * t₀) + Cl * K * (ε * t₀ ^ (-2 : ℝ) * t₀) +
          Cl * K * C₆ * (ε * t₀ ^ (-(β * m / 2)) * t₀) := by rw [hb]; ring
      _ ≤ Cs * t₀ ^ (-κ) + Cl * K * t₀ ^ (-κ) + Cl * K * C₆ * t₀ ^ (-κ) := by gcongr
      _ = _ := by rw [hcB]; ring
  calc (a * X₀ + b * (2 * (2 * L * t₀))) * J₂ = (Cl * C₅ * X₀ * t₀ ^ (-κ) + (b * t₀) * (4 * L)) * J₂ := by rw [ha]; ring
    _ ≤ (Cl * C₅ * X₀ * t₀ ^ (-κ) + (cB * t₀ ^ (-κ)) * (4 * L)) * J₂ := by gcongr
    _ = (Cl * C₅ * X₀ + cB * (4 * L)) * J₂ * t₀ ^ (-κ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP.le

end GasFollowsEuler.LayerAux
