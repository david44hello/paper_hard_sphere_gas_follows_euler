-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux2

public import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

/-! # Tools for the initial layer, 3: Maxwellians, moments and homogeneous solutions -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Gaussians -/

lemma mx_meas (ρ : ℝ) (u : Vec3) (θ : ℝ) : Measurable (maxwellian ρ u θ) := by unfold maxwellian; fun_prop

lemma gau_poly {β : ℝ} (hβ : 0 < β) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C > (0 : ℝ), ∀ v : Vec3, Real.exp (-β * ‖v‖ ^ 2) ≤ C * ang v ^ (-q) := by
  obtain ⟨C, hC, h⟩ := gaussian_weighted_bound (p := q) hq one_pos hβ
  refine ⟨C, hC, fun v => ?_⟩
  have h1 := h v
  rw [one_mul] at h1
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) q), mul_comm]
  exact h1

/-- The rate of the Gaussian for the box `[m, B]`. -/
noncomputable def bet (B : ℝ) : ℝ := 1 / (8 * B)

lemma bet_pos {B : ℝ} (hB : 0 < B) : 0 < bet B := by unfold bet; positivity

/-- The parameters lie in the box. -/
def PBox (m B ρ : ℝ) (u : Vec3) (θ : ℝ) : Prop := m ≤ ρ ∧ ρ ≤ B ∧ ‖u‖ ≤ B ∧ m ≤ θ ∧ θ ≤ B

lemma mx_exp_le {B θ : ℝ} (hθ : 0 < θ) (hθB : θ ≤ B) {u : Vec3} (hu : ‖u‖ ≤ B) (v : Vec3) :
    Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) ≤ Real.exp (B / 2) * Real.exp (-(2 * bet B) * ‖v‖ ^ 2) := by
  have hB : 0 < B := by linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * B ^ 2 := by
    have h2 : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by have := norm_add_le (v - u) u; rwa [sub_add_cancel] at this
    have h3 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
    nlinarith [sq_nonneg (‖v - u‖ - ‖u‖), norm_nonneg v, norm_nonneg u, norm_nonneg (v - u)]
  have h4 : -‖v - u‖ ^ 2 / (2 * θ) ≤ -‖v - u‖ ^ 2 / (2 * B) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  refine h4.trans ?_
  have e : -(2 * bet B) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / (4 * B) := by unfold bet; field_simp; ring
  rw [e, div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hB hB]

lemma mx_pref_le {m B ρ θ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) (hρB : ρ ≤ B) (hθ : m ≤ θ) :
    ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) := by
  have h1 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by have := Real.pi_pos; nlinarith) (by norm_num)
  exact mul_le_mul hρB h1 (by have : 0 < θ := by linarith
                              positivity) (by linarith)

/-- A Gaussian bound for the Maxwellians of the box. -/
lemma mx_le {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ (ρ : ℝ) (u : Vec3) (θ : ℝ), PBox m B ρ u θ →
    ∀ v, maxwellian ρ u θ v ≤ C * Real.exp (-(2 * bet B) * ‖v‖ ^ 2) := by
  refine ⟨max 1 (B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2)), le_max_left _ _, ?_⟩
  intro ρ u θ h v
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold maxwellian
  calc _ ≤ (B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2)) * (Real.exp (B / 2) * Real.exp (-(2 * bet B) * ‖v‖ ^ 2)) :=
        mul_le_mul (mx_pref_le hm (by linarith) h2 h4) (mx_exp_le (by linarith) h5 h3 v) (Real.exp_pos _).le
          (by positivity)
    _ = (B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2)) * Real.exp (-(2 * bet B) * ‖v‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

lemma abs_log_sub_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) : |Real.log a - Real.log b| ≤ |a - b| / m := by
  have key : ∀ {a b : ℝ}, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have hb0 : 0 < b := by linarith
    have ha0 : 0 < a := by linarith
    rw [← Real.log_div ha0.ne' hb0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    rw [h2] at h1
    refine h1.trans ((div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans ?_)
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hb
  rw [abs_le]
  constructor
  · have := key hb ha
    rw [abs_sub_comm] at this; linarith
  · exact key ha hb

lemma abs_exp_sub_le (a b : ℝ) : |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have key : ∀ a b : ℝ, Real.exp a - Real.exp b ≤ |a - b| * (Real.exp a + Real.exp b) := by
    intro a b
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp a - Real.exp b ≤ (a - b) * Real.exp a := by rw [h2]; nlinarith [Real.exp_pos a]
    refine h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos a).le).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos b]) (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := key b a
    rw [abs_sub_comm] at this; linarith
  · exact key a b

lemma mx_eq_exp {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u v : Vec3) :
    maxwellian ρ u θ v = Real.exp (Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - u‖ ^ 2 / (2 * θ)) := by
  have hpi := Real.pi_pos
  have e : Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - u‖ ^ 2 / (2 * θ) =
      Real.log ρ + Real.log (2 * Real.pi * θ) * (-(3 : ℝ) / 2) + -‖v - u‖ ^ 2 / (2 * θ) := by ring
  unfold maxwellian
  rw [e, Real.exp_add, Real.exp_add, Real.exp_log hρ, Real.rpow_def_of_pos (by positivity)]

/-- The Maxwellians of the box depend on the parameters like a Lipschitz function, with a Gaussian weight. -/
lemma mx_lip {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ (ρ : ℝ) (u : Vec3) (θ ρ' : ℝ) (u' : Vec3) (θ' : ℝ),
    PBox m B ρ u θ → PBox m B ρ' u' θ' → ∀ v, |maxwellian ρ u θ v - maxwellian ρ' u' θ' v| ≤
      C * (|ρ - ρ'| + ‖u - u'‖ + |θ - θ'|) * Real.exp (-bet B * ‖v‖ ^ 2) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨K, hK, hKb⟩ := mx_le hm hB
  obtain ⟨C₂, hC₂, h2⟩ := gau_poly (bet_pos hB0) (q := 2) (by norm_num)
  set c₁ : ℝ := 1 / m + 3 / (2 * m) + (2 + 2 * B) / (2 * m) + (1 + B) ^ 2 * 2 / (2 * m ^ 2) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨max 1 (c₁ * (2 * K) * C₂), le_max_left _ _, ?_⟩
  intro ρ u θ ρ' u' θ' h h' v
  have hb := hKb ρ u θ h v
  have hb' := hKb ρ' u' θ' h' v
  obtain ⟨h1, h2', h3, h4, h5⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := h'
  have hρ : 0 < ρ := by linarith
  have hθ : 0 < θ := by linarith
  have hρ' : 0 < ρ' := by linarith
  have hθ' : 0 < θ' := by linarith
  have hpi := Real.pi_pos
  set Δ := |ρ - ρ'| + ‖u - u'‖ + |θ - θ'| with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have a1 : |ρ - ρ'| ≤ Δ := by have := norm_nonneg (u - u'); have := abs_nonneg (θ - θ'); linarith
  have a2 : ‖u - u'‖ ≤ Δ := by have := abs_nonneg (ρ - ρ'); have := abs_nonneg (θ - θ'); linarith
  have a3 : |θ - θ'| ≤ Δ := by have := abs_nonneg (ρ - ρ'); have := norm_nonneg (u - u'); linarith
  have hav := one_le_ang v
  have hvn := norm_le_ang v
  have hsq : 1 ≤ ang v ^ 2 := one_le_pow₀ hav
  -- the difference of the exponents
  have hL : |(Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - u‖ ^ 2 / (2 * θ)) -
      (Real.log ρ' - 3 / 2 * Real.log (2 * Real.pi * θ') - ‖v - u'‖ ^ 2 / (2 * θ'))| ≤ c₁ * Δ * ang v ^ 2 := by
    have b1 : |Real.log ρ - Real.log ρ'| ≤ 1 / m * Δ := by
      refine (abs_log_sub_le hm h1 g1).trans ?_
      rw [div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right a1 hm.le
    have b2 : |Real.log (2 * Real.pi * θ) - Real.log (2 * Real.pi * θ')| ≤ 1 / m * Δ := by
      rw [Real.log_mul (by positivity) hθ.ne', Real.log_mul (by positivity) hθ'.ne', add_sub_add_left_eq_sub]
      refine (abs_log_sub_le hm h4 g4).trans ?_
      rw [div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right a3 hm.le
    have b3 : |‖v - u‖ ^ 2 - ‖v - u'‖ ^ 2| ≤ Δ * ((2 + 2 * B) * ang v ^ 2) := by
      have e1 : |‖v - u‖ - ‖v - u'‖| ≤ Δ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [show v - u - (v - u') = u' - u by abel, norm_sub_rev]; exact a2
      have e2 : ‖v - u‖ + ‖v - u'‖ ≤ (2 + 2 * B) * ang v ^ 2 := by
        have := norm_sub_le v u; have := norm_sub_le v u'
        nlinarith
      rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ ‖v - u‖ + ‖v - u'‖)]
      exact mul_le_mul e1 e2 (by positivity) hΔ0
    have b4 : ‖v - u'‖ ^ 2 ≤ (1 + B) ^ 2 * ang v ^ 2 := by
      have := norm_sub_le v u'
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith) 2
    have b5 : |‖v - u‖ ^ 2 / (2 * θ) - ‖v - u'‖ ^ 2 / (2 * θ')| ≤
        ((2 + 2 * B) / (2 * m) + (1 + B) ^ 2 * 2 / (2 * m ^ 2)) * Δ * ang v ^ 2 := by
      have e : ‖v - u‖ ^ 2 / (2 * θ) - ‖v - u'‖ ^ 2 / (2 * θ') =
          (‖v - u‖ ^ 2 - ‖v - u'‖ ^ 2) / (2 * θ) + ‖v - u'‖ ^ 2 * (θ' - θ) / (2 * θ * θ') := by
        field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have e1 : |(‖v - u‖ ^ 2 - ‖v - u'‖ ^ 2) / (2 * θ)| ≤ (2 + 2 * B) / (2 * m) * Δ * ang v ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * θ), div_le_iff₀ (by positivity)]
        refine b3.trans ?_
        rw [show (2 + 2 * B) / (2 * m) * Δ * ang v ^ 2 * (2 * θ) = Δ * ((2 + 2 * B) * ang v ^ 2) * (θ / m) by
          field_simp]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div hm).mpr h4)
      have e2 : |‖v - u'‖ ^ 2 * (θ' - θ) / (2 * θ * θ')| ≤ (1 + B) ^ 2 * 2 / (2 * m ^ 2) * Δ * ang v ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * θ * θ'), abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_sub_comm θ' θ]
        have f1 : ‖v - u'‖ ^ 2 * |θ - θ'| ≤ (1 + B) ^ 2 * ang v ^ 2 * Δ := mul_le_mul b4 a3 (abs_nonneg _) (by positivity)
        have f2 : m ^ 2 ≤ θ * θ' := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        refine f1.trans ?_
        rw [show (1 + B) ^ 2 * 2 / (2 * m ^ 2) * Δ * ang v ^ 2 * (2 * θ * θ') =
          (1 + B) ^ 2 * ang v ^ 2 * Δ * (2 * (θ * θ') / m ^ 2) by field_simp]
        refine le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr (by nlinarith))
      calc _ ≤ _ := add_le_add e1 e2
        _ = _ := by ring
    have e : (Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - u‖ ^ 2 / (2 * θ)) -
        (Real.log ρ' - 3 / 2 * Real.log (2 * Real.pi * θ') - ‖v - u'‖ ^ 2 / (2 * θ')) =
        (Real.log ρ - Real.log ρ') - 3 / 2 * (Real.log (2 * Real.pi * θ) - Real.log (2 * Real.pi * θ')) -
          (‖v - u‖ ^ 2 / (2 * θ) - ‖v - u'‖ ^ 2 / (2 * θ')) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1 (le_refl _))) b5).trans ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have f1 : 1 / m * Δ + 3 / 2 * (1 / m * Δ) ≤ (1 / m * Δ + 3 / 2 * (1 / m * Δ)) * ang v ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsq
    have f2 : 3 / 2 * |Real.log (2 * Real.pi * θ) - Real.log (2 * Real.pi * θ')| ≤ 3 / 2 * (1 / m * Δ) := by linarith
    have f3 : c₁ * Δ * ang v ^ 2 = (1 / m * Δ + 3 / 2 * (1 / m * Δ)) * ang v ^ 2 +
        ((2 + 2 * B) / (2 * m) + (1 + B) ^ 2 * 2 / (2 * m ^ 2)) * Δ * ang v ^ 2 := by rw [hc₁]; field_simp; ring
    linarith
  have hE : |maxwellian ρ u θ v - maxwellian ρ' u' θ' v| ≤
      (c₁ * Δ * ang v ^ 2) * (2 * K * Real.exp (-(2 * bet B) * ‖v‖ ^ 2)) := by
    have e1 := abs_exp_sub_le (Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - u‖ ^ 2 / (2 * θ))
      (Real.log ρ' - 3 / 2 * Real.log (2 * Real.pi * θ') - ‖v - u'‖ ^ 2 / (2 * θ'))
    rw [← mx_eq_exp hρ hθ, ← mx_eq_exp hρ' hθ'] at e1
    refine e1.trans (mul_le_mul hL (by linarith) ?_ (by positivity))
    exact add_nonneg (maxwellian_pos hρ hθ u v).le (maxwellian_pos hρ' hθ' u' v).le
  have hG : ang v ^ 2 * Real.exp (-(2 * bet B) * ‖v‖ ^ 2) ≤ C₂ * Real.exp (-bet B * ‖v‖ ^ 2) := by
    have e1 := h2 v
    have e2 : Real.exp (-(2 * bet B) * ‖v‖ ^ 2) = Real.exp (-bet B * ‖v‖ ^ 2) * Real.exp (-bet B * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : ang v ^ 2 * ang v ^ (-(2 : ℝ)) = 1 := by
      rw [Real.rpow_neg (ang_pos v).le, Real.rpow_two]; exact mul_inv_cancel₀ (by positivity)
    rw [e2]
    have e4 : ang v ^ 2 * Real.exp (-bet B * ‖v‖ ^ 2) ≤ C₂ := by
      calc _ ≤ ang v ^ 2 * (C₂ * ang v ^ (-(2 : ℝ))) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = C₂ * (ang v ^ 2 * ang v ^ (-(2 : ℝ))) := by ring
        _ = C₂ := by rw [e3, mul_one]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e4 (Real.exp_pos _).le
  calc _ ≤ _ := hE
    _ = (c₁ * (2 * K) * Δ) * (ang v ^ 2 * Real.exp (-(2 * bet B) * ‖v‖ ^ 2)) := by ring
    _ ≤ (c₁ * (2 * K) * Δ) * (C₂ * Real.exp (-bet B * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = (c₁ * (2 * K) * C₂) * Δ * Real.exp (-bet B * ‖v‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ0) (Real.exp_pos _).le

/-! ### Moments -/

lemma mom_int {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g) {ψ : Vec3 → ℝ} (hψ : Measurable ψ)
    {c : ℝ} (hψb : ∀ v, |ψ v| ≤ c * ang v ^ 2) :
    Integrable (fun v => ψ v * g v) volume ∧ |∫ v, ψ v * g v| ≤ c * A * ∫ v : Vec3, ang v ^ (-(p - 2)) := by
  have hi : Integrable (fun v : Vec3 => c * A * ang v ^ (-(p - 2))) volume :=
    (integrable_ang_rpow_neg (by linarith)).const_mul _
  have hle : ∀ᵐ v : Vec3, ‖ψ v * g v‖ ≤ c * A * ang v ^ (-(p - 2)) := by
    filter_upwards [hb] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ (c * ang v ^ 2) * (A * ang v ^ (-p)) :=
          mul_le_mul (hψb v) hv (abs_nonneg _) ((abs_nonneg _).trans (hψb v))
      _ = _ := by
          rw [show -(p - 2) = (2 : ℕ) + -p by push_cast; ring, Real.rpow_add (ang_pos v), Real.rpow_natCast]; ring
  refine ⟨hi.mono' (hψ.mul hg).aestronglyMeasurable hle, ?_⟩
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hi hle

lemma meas_coord (i : Fin 3) : Measurable (fun v : Vec3 => v i) := by fun_prop

lemma coord_le (i : Fin 3) (v : Vec3) : |v i| ≤ 1 * ang v ^ 2 := by
  have h1 : |v i| ≤ ‖v‖ := by have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
  have h2 := norm_le_ang v
  have h3 := one_le_ang v
  nlinarith

lemma one_le' (v : Vec3) : |(1 : ℝ)| ≤ 1 * ang v ^ 2 := by
  have h3 := one_le_ang v
  rw [abs_one]; nlinarith

lemma sq_le' (v : Vec3) : |‖v‖ ^ 2| ≤ 1 * ang v ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ang_sq]; linarith

/-- `ρ (U_i) = ∫ v_i g`. -/
lemma meanV_apply {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g) (i : Fin 3) :
    meanV g i = (dens g)⁻¹ * ∫ v, v i * g v := by
  have hi : Integrable (fun v : Vec3 => g v • v) volume := by
    have h1 : Integrable (fun v : Vec3 => A * ang v ^ (-(p - 1))) volume :=
      (integrable_ang_rpow_neg (by linarith)).const_mul _
    refine h1.mono' (hg.smul measurable_id).aestronglyMeasurable ?_
    filter_upwards [hb] with v hv
    rw [norm_smul, Real.norm_eq_abs, ← ang_tail]
    calc _ ≤ (A * ang v ^ (-p)) * ang v := mul_le_mul hv (norm_le_ang v) (norm_nonneg _) ((abs_nonneg _).trans hv)
      _ = _ := by ring
  unfold meanV
  rw [PiLp.smul_apply, smul_eq_mul]
  congr 1
  let P : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have h2 := P.integral_comp_comm hi
  have h3 : P (∫ v, g v • v) = (∫ v, g v • v) i := rfl
  rw [← h3, ← h2]
  congr 1; ext v
  change (g v • v) i = _
  rw [PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- `3 ρ θ + ρ |U|² = ∫ |v|² g`. -/
lemma tempV_eq {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g) (hd : 0 < dens g) :
    tempV g = (3 * dens g)⁻¹ * (∫ v, ‖v‖ ^ 2 * g v) - ‖meanV g‖ ^ 2 / 3 := by
  have h2 := (mom_int hp hg hb (by fun_prop : Measurable fun v : Vec3 => ‖v‖ ^ 2) (c := 1) sq_le').1
  have h1 : ∀ i, Integrable (fun v : Vec3 => v i * g v) volume := fun i => (mom_int hp hg hb (meas_coord i) (coord_le i)).1
  have h0 : Integrable (fun v : Vec3 => g v) volume := by
    have := (mom_int hp hg hb (measurable_const (a := (1 : ℝ))) (c := 1) one_le').1
    simpa using this
  have e : ∀ v, ‖v - meanV g‖ ^ 2 * g v = ‖v‖ ^ 2 * g v - 2 * (meanV g 0 * (v 0 * g v) + meanV g 1 * (v 1 * g v) +
      meanV g 2 * (v 2 * g v)) + ‖meanV g‖ ^ 2 * g v := fun v => by
    rw [norm_sq_vec3, norm_sq_vec3 v, norm_sq_vec3 (meanV g)]
    simp only [PiLp.sub_apply]; ring
  have hI : (∫ v, ‖v - meanV g‖ ^ 2 * g v) = (∫ v, ‖v‖ ^ 2 * g v) - ‖meanV g‖ ^ 2 * dens g := by
    have i1 := ((h1 0).const_mul (meanV g 0)).add ((h1 1).const_mul (meanV g 1))
    have i2 := i1.add ((h1 2).const_mul (meanV g 2))
    have e0 := meanV_apply hp hg hb 0
    have e1 := meanV_apply hp hg hb 1
    have e2 := meanV_apply hp hg hb 2
    have f : ∀ i, meanV g i = (dens g)⁻¹ * (∫ v, v i * g v) → (∫ v, v i * g v) = dens g * meanV g i := fun i hi => by
      rw [hi, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    simp_rw [e]
    have j1 : (∫ v, (‖v‖ ^ 2 * g v - 2 * (meanV g 0 * (v 0 * g v) + meanV g 1 * (v 1 * g v) + meanV g 2 * (v 2 * g v)) +
        ‖meanV g‖ ^ 2 * g v)) = (∫ v, ‖v‖ ^ 2 * g v) - 2 * (meanV g 0 * (∫ v, v 0 * g v) + meanV g 1 * (∫ v, v 1 * g v) +
          meanV g 2 * (∫ v, v 2 * g v)) + ‖meanV g‖ ^ 2 * dens g := by
      have k1 : Integrable (fun v : Vec3 => 2 * (meanV g 0 * (v 0 * g v) + meanV g 1 * (v 1 * g v) +
          meanV g 2 * (v 2 * g v))) volume := i2.const_mul 2
      have k3 : Integrable (fun v : Vec3 => ‖v‖ ^ 2 * g v - 2 * (meanV g 0 * (v 0 * g v) + meanV g 1 * (v 1 * g v) +
          meanV g 2 * (v 2 * g v))) volume := h2.sub k1
      rw [integral_add k3 (h0.const_mul _), integral_sub h2 k1, integral_const_mul, integral_const_mul]
      congr 3
      have k2 : Integrable (fun v : Vec3 => meanV g 0 * (v 0 * g v) + meanV g 1 * (v 1 * g v)) volume := i1
      rw [integral_add k2 ((h1 2).const_mul _), integral_add ((h1 0).const_mul _) ((h1 1).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [j1, f 0 e0, f 1 e1, f 2 e2, norm_sq_vec3 (meanV g)]; ring
  unfold tempV
  rw [hI]; field_simp

/-- The parameters of `g` lie in the box. -/
def GBox (m B : ℝ) (g : Vec3 → ℝ) : Prop := PBox m B (dens g) (meanV g) (tempV g)

lemma vec3_norm_le {c : ℝ} (v : Vec3) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_vec3]
  have h0 := sq_le_sq' (neg_le_of_abs_le (h 0)) (le_of_abs_le (h 0))
  have h1 := sq_le_sq' (neg_le_of_abs_le (h 1)) (le_of_abs_le (h 1))
  have h2 := sq_le_sq' (neg_le_of_abs_le (h 2)) (le_of_abs_le (h 2))
  nlinarith

/-- The parameters are Lipschitz functions of `g` near the box. -/
lemma par_lip {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) : ∃ r > (0 : ℝ), ∃ C ≥ (1 : ℝ),
    ∀ (g g' : Vec3 → ℝ) (A d : ℝ), Measurable g → Measurable g' → VB p A g → VB p A g' → GBox m B g' →
      VB p d (fun v => g v - g' v) → d ≤ r → GBox (m / 2) (2 * B) g ∧
        |dens g - dens g'| + ‖meanV g - meanV g'‖ + |tempV g - tempV g'| ≤ C * d := by
  set J : ℝ := ∫ v : Vec3, ang v ^ (-(p - 2)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => (Real.rpow_pos_of_pos (ang_pos v) _).le
  set a : ℝ := 1 + J with ha
  have ha1 : 1 ≤ a := by linarith
  set C₁ : ℝ := 4 * (1 + B) * a / m with hC₁
  set C₂ : ℝ := 2 * a / m + 4 * B ^ 3 * a * (2 / m ^ 2) + 3 * B * C₁ with hC₂
  have hB0 : 0 < B := by linarith
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  set C : ℝ := a + C₁ + C₂ with hC
  have hC0 : 1 ≤ C := by linarith
  refine ⟨m / (2 * C), by positivity, C, hC0, ?_⟩
  intro g g' A d hg hg' hgb hgb' hbox hd hdr
  have hd0 := hd.nonneg
  have hCd : C * d ≤ m / 2 := by rw [le_div_iff₀ (by positivity)] at hdr; linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbox
  have hsubm : Measurable (fun v => g v - g' v) := hg.sub hg'
  -- differences of the moments
  have key : ∀ (ψ : Vec3 → ℝ), Measurable ψ → (∀ v, |ψ v| ≤ 1 * ang v ^ 2) →
      |(∫ v, ψ v * g v) - ∫ v, ψ v * g' v| ≤ a * d := by
    intro ψ hψ hψb
    rw [← integral_sub (mom_int hp hg hgb hψ hψb).1 (mom_int hp hg' hgb' hψ hψb).1]
    have h := (mom_int hp hsubm hd hψ hψb).2
    simp only [mul_sub] at h
    refine h.trans ?_
    rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hd0
  have k0 : |dens g - dens g'| ≤ a * d := by
    have := key (fun _ => 1) measurable_const one_le'
    simpa [dens] using this
  have hρ : m / 2 ≤ dens g := by
    have := abs_le.mp k0
    have h1 : a * d ≤ C * d := mul_le_mul_of_nonneg_right (by linarith) hd0
    linarith
  have hρ0 : 0 < dens g := by linarith
  have hρ'0 : 0 < dens g' := by linarith
  have kU : ∀ i, |(meanV g - meanV g') i| ≤ C₁ / 2 * d := by
    intro i
    have k1 := key (fun v => v i) (meas_coord i) (coord_le i)
    have e1 := meanV_apply hp hg hgb i
    have e2 := meanV_apply hp hg' hgb' i
    have hUi : |meanV g' i| ≤ B := by
      have := PiLp.norm_apply_le (meanV g') i
      rw [Real.norm_eq_abs] at this; exact this.trans b3
    have e3 : (∫ v, v i * g' v) = dens g' * meanV g' i := by
      rw [e2, ← mul_assoc, mul_inv_cancel₀ hρ'0.ne', one_mul]
    have e4 : (meanV g - meanV g') i = (dens g)⁻¹ * (((∫ v, v i * g v) - ∫ v, v i * g' v) + (dens g' - dens g) * meanV g' i) := by
      rw [PiLp.sub_apply, e1, e3]; field_simp; ring
    rw [e4, abs_mul, abs_of_pos (inv_pos.mpr hρ0)]
    have e5 : |((∫ v, v i * g v) - ∫ v, v i * g' v) + (dens g' - dens g) * meanV g' i| ≤ a * d + a * d * B := by
      refine (abs_add_le _ _).trans (add_le_add k1 ?_)
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul k0 hUi (abs_nonneg _) (by positivity)
    have e6 : (dens g)⁻¹ ≤ 2 / m := by
      rw [show 2 / m = (m / 2)⁻¹ by rw [inv_div]]; exact inv_anti₀ (by positivity) hρ
    calc _ ≤ 2 / m * (a * d + a * d * B) := mul_le_mul e6 e5 (abs_nonneg _) (by positivity)
      _ = C₁ / 2 * d := by rw [hC₁]; field_simp; ring
  have kU' : ‖meanV g - meanV g'‖ ≤ C₁ * d := by
    have := vec3_norm_le _ kU; linarith
  have hUg : ‖meanV g‖ ≤ 2 * B := by
    have h1 : ‖meanV g‖ ≤ ‖meanV g'‖ + ‖meanV g - meanV g'‖ := by
      have := norm_add_le (meanV g') (meanV g - meanV g'); rwa [add_sub_cancel] at this
    have h2 : C₁ * d ≤ C * d := mul_le_mul_of_nonneg_right (by linarith) hd0
    linarith
  have kθ : |tempV g - tempV g'| ≤ C₂ * d := by
    have k2 := key (fun v => ‖v‖ ^ 2) (by fun_prop) sq_le'
    have e1 := tempV_eq hp hg hgb hρ0
    have e2 := tempV_eq hp hg' hgb' hρ'0
    set I := ∫ v, ‖v‖ ^ 2 * g v with hI
    set I' := ∫ v, ‖v‖ ^ 2 * g' v with hI'
    have e3 : I' = dens g' * (3 * tempV g' + ‖meanV g'‖ ^ 2) := by rw [e2]; field_simp; ring
    have hI'b : |I'| ≤ 4 * B ^ 3 := by
      have hθ' : 0 ≤ tempV g' := by linarith
      have h3 : ‖meanV g'‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b3 2
      rw [e3, abs_of_nonneg (by positivity)]
      calc _ ≤ B * (3 * B + B ^ 2) := mul_le_mul b2 (by linarith) (by positivity) (by linarith)
        _ ≤ _ := by nlinarith [mul_pos hB0 hB0, mul_nonneg (mul_pos hB0 hB0).le (by linarith : 0 ≤ B - 1)]
    have e4 : tempV g - tempV g' = (3 * dens g)⁻¹ * (I - I') + I' * ((dens g' - dens g) * (3 * dens g * dens g')⁻¹) -
        (‖meanV g‖ - ‖meanV g'‖) * (‖meanV g‖ + ‖meanV g'‖) / 3 := by rw [e1, e2]; field_simp; ring
    have f1 : |(3 * dens g)⁻¹ * (I - I')| ≤ 2 / m * (a * d) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul ?_ k2 (abs_nonneg _) (by positivity)
      rw [show 2 / m = (m / 2)⁻¹ by rw [inv_div]]; exact inv_anti₀ (by positivity) (by linarith)
    have f2 : |I' * ((dens g' - dens g) * (3 * dens g * dens g')⁻¹)| ≤ 4 * B ^ 3 * (a * d * (2 / m ^ 2)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (3 * dens g * dens g')⁻¹), abs_sub_comm]
      refine mul_le_mul hI'b (mul_le_mul k0 ?_ (by positivity) (by positivity)) (by positivity) (by positivity)
      rw [show 2 / m ^ 2 = (m / 2 * m)⁻¹ by field_simp]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [mul_le_mul hρ b1 hm.le hρ0.le]
    have f3 : |(‖meanV g‖ - ‖meanV g'‖) * (‖meanV g‖ + ‖meanV g'‖) / 3| ≤ C₁ * d * (3 * B) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (by positivity : 0 ≤ ‖meanV g‖ + ‖meanV g'‖)]
      have g1 := (abs_norm_sub_norm_le (meanV g) (meanV g')).trans kU'
      have g2 : ‖meanV g‖ + ‖meanV g'‖ ≤ 3 * B := by linarith
      have g3 := mul_le_mul g1 g2 (by positivity) (by positivity)
      have g4 : 0 ≤ |‖meanV g‖ - ‖meanV g'‖| * (‖meanV g‖ + ‖meanV g'‖) := by positivity
      linarith
    rw [e4]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add f1 f2)) f3).trans (le_of_eq ?_))
    rw [hC₂]; ring
  have hsum : |dens g - dens g'| + ‖meanV g - meanV g'‖ + |tempV g - tempV g'| ≤ C * d := by
    calc _ ≤ a * d + C₁ * d + C₂ * d := add_le_add (add_le_add k0 kU') kθ
      _ = _ := by rw [hC]; ring
  refine ⟨⟨hρ, ?_, hUg, ?_, ?_⟩, hsum⟩
  · have := abs_le.mp k0; have := norm_nonneg (meanV g - meanV g'); have := abs_nonneg (tempV g - tempV g')
    have h9 : |dens g - dens g'| ≤ m / 2 := by linarith
    have := abs_le.mp h9
    linarith
  · have h9 : |tempV g - tempV g'| ≤ m / 2 := by
      have := norm_nonneg (meanV g - meanV g'); have := abs_nonneg (dens g - dens g'); linarith
    have := abs_le.mp h9
    linarith
  · have h9 : |tempV g - tempV g'| ≤ m / 2 := by
      have := norm_nonneg (meanV g - meanV g'); have := abs_nonneg (dens g - dens g'); linarith
    have := abs_le.mp h9
    linarith

/-- The Maxwellian of `g` near the box. -/
lemma lm_lip {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) : ∃ r > (0 : ℝ), ∃ C ≥ (1 : ℝ),
    ∀ (g g' : Vec3 → ℝ) (A d : ℝ), Measurable g → Measurable g' → VB p A g → VB p A g' → GBox m B g' →
      VB p d (fun v => g v - g' v) → d ≤ r → GBox (m / 2) (2 * B) g ∧
        ∀ v, |locMax g v - locMax g' v| ≤ C * d * Real.exp (-bet (2 * B) * ‖v‖ ^ 2) := by
  obtain ⟨r, hr, C, hC, h⟩ := par_lip hp hm hm1 hB
  obtain ⟨C', hC', h'⟩ := mx_lip (m := m / 2) (B := 2 * B) (by linarith) (by linarith)
  refine ⟨r, hr, C' * C, by nlinarith, ?_⟩
  intro g g' A d hg hg' hgb hgb' hbox hd hdr
  obtain ⟨h1, h2⟩ := h g g' A d hg hg' hgb hgb' hbox hd hdr
  refine ⟨h1, fun v => ?_⟩
  have hbox' : GBox (m / 2) (2 * B) g' := by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbox
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h3 := h' _ _ _ _ _ _ h1 hbox' v
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by linarith)

end GasFollowsEuler.LayerAux
