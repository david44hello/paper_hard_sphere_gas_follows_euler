-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Main

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.ChangeRef

public import BoltzmannRelaxation.Proofs.PartG

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The strength of a wave: the largest distance between two of its constant states. -/
noncomputable def waveStrength (L R : State) : ℝ :=
  max (stateDist L R) (max (stateDist L (midState L R)) (stateDist (midState L R) R))

/-- `M₋` for `x < 0` and `M₊` for `x > 0`. -/
noncomputable def jumpGas (L R : State) (z : Phase) : ℝ := if z.1 < 0 then L.gas z.2 else R.gas z.2

/-! ### Translation of the time -/

/-- A solution, translated in time, is a solution. -/
private lemma weak_shift {p t₀ t₁ a : ℝ} (h : t₁ + a = t₀) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) : IsSolution 1 p t₁ (Ici t₁) (fun t => f (t + a)) f₀ := by
  subst h
  have hmem : ∀ {t : ℝ}, t ∈ Ici t₁ → t + a ∈ Ici (t₁ + a) := fun ht => by
    simp only [mem_Ici] at ht ⊢; linarith
  refine ⟨?_, fun t ht => hf.nonneg _ (hmem ht), fun T hT => ?_, hf.init, ?_⟩
  · have h1 : Measurable (fun q : ℝ × Phase => (q.1 + a, q.2)) := by fun_prop
    exact hf.meas.comp h1
  · obtain ⟨W, hW⟩ := hf.bounded (T + a) (hmem hT)
    exact ⟨W, fun t ht => hW (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · filter_upwards [hf.mild] with z hz t ht
    obtain ⟨h1, h2⟩ := hz (t + a) (hmem ht)
    have hx : ∀ s : ℝ, s + a - (t₁ + a) = s - t₁ := fun s => by ring
    have h3 := h1.comp_add_right a
    simp only [hx, add_sub_cancel_right] at h3
    have h4 := intervalIntegral.integral_comp_add_right (a := t₁) (b := t)
      (fun s => Q (fun w => f s (z.1 + (s - (t₁ + a)) * z.2 0, w)) z.2) a
    simp only [hx] at h4 h2
    exact ⟨h3, by rw [h4]; exact h2⟩

/-! ### Two Maxwellians -/

private lemma weak_e1_norm : ‖e1‖ = 1 := stdBasis_norm 0

private lemma weak_exp_sub (x y : ℝ) : |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
  have key : ∀ a b : ℝ, Real.exp a - Real.exp b ≤ |a - b| * (Real.exp a + Real.exp b) := by
    intro a b
    have h1 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (b - a)
    have h3 := (Real.exp_pos a)
    have h4 := (Real.exp_pos b)
    calc Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by rw [h1]; ring
      _ ≤ Real.exp a * |a - b| := by
          refine mul_le_mul_of_nonneg_left ?_ h3.le
          linarith [le_abs_self (a - b)]
      _ ≤ |a - b| * (Real.exp a + Real.exp b) := by nlinarith [abs_nonneg (a - b)]
  refine abs_le.mpr ⟨?_, key x y⟩
  have h := key y x
  rw [abs_sub_comm y x] at h
  linarith

private lemma weak_log_sub {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have key : ∀ a b : ℝ, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have ha0 : 0 < a := hm.trans_le ha
    have hb0 : 0 < b := hm.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    have h1 : a / b - 1 = (a - b) / b := by field_simp
    rw [h1]
    calc (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  refine abs_le.mpr ⟨?_, key a b ha hb⟩
  have h := key b a hb ha
  rw [abs_sub_comm b a] at h
  linarith

/-- The logarithm of the Maxwellian of a state. -/
private noncomputable def wExp (S : State) (v : Vec3) : ℝ :=
  Real.log S.ρ - 3 / 2 * Real.log (2 * Real.pi * S.θ) - ‖v - S.u • e1‖ ^ 2 / (2 * S.θ)

private lemma weak_gas_eq {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = Real.exp (wExp S v) := by
  have hpi := Real.pi_pos
  unfold State.gas maxwellian wExp
  have h1 : Real.log S.ρ - 3 / 2 * Real.log (2 * Real.pi * S.θ) - ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) =
      Real.log S.ρ + Real.log (2 * Real.pi * S.θ) * (-(3 : ℝ) / 2) + -‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by ring
  rw [h1, Real.exp_add, Real.exp_add, Real.exp_log hρ, ← Real.rpow_def_of_pos (by positivity)]

private lemma weak_quad_Weak {m B θ θ' u u' n n' a : ℝ} (hm : 0 < m) (hB : 0 < B) (hθ : m ≤ θ) (hθ' : m ≤ θ')
    (ha : 1 ≤ a) (hn0 : 0 ≤ n) (hn0' : 0 ≤ n') (hn1 : n ≤ (1 + B) * a) (hn1' : n' ≤ (1 + B) * a)
    (hnn : |n - n'| ≤ |u - u'|) :
    |n ^ 2 / (2 * θ) - n' ^ 2 / (2 * θ')| ≤
      (1 + B) / m * (a ^ 2 * |u - u'|) + (1 + B) ^ 2 / (2 * m ^ 2) * (a ^ 2 * |θ - θ'|) := by
  have hθ0 : 0 < θ := hm.trans_le hθ
  have hθ0' : 0 < θ' := hm.trans_le hθ'
  have hq : n ^ 2 / (2 * θ) - n' ^ 2 / (2 * θ') =
      (n - n') * (n + n') / (2 * θ) + n' ^ 2 * (θ' - θ) / (2 * θ * θ') := by
    field_simp; ring
  have haa : a ≤ a ^ 2 := by nlinarith
  have hsum : n + n' ≤ 2 * ((1 + B) * a ^ 2) := by
    have : (1 + B) * a ≤ (1 + B) * a ^ 2 := mul_le_mul_of_nonneg_left haa (by linarith)
    linarith
  have hq1 : |(n - n') * (n + n') / (2 * θ)| ≤ (1 + B) / m * (a ^ 2 * |u - u'|) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * θ), abs_of_nonneg (by linarith : 0 ≤ n + n')]
    calc |n - n'| * (n + n') / (2 * θ) ≤ |u - u'| * (2 * ((1 + B) * a ^ 2)) / (2 * m) := by gcongr
      _ = (1 + B) / m * (a ^ 2 * |u - u'|) := by field_simp
  have hq2 : |n' ^ 2 * (θ' - θ) / (2 * θ * θ')| ≤ (1 + B) ^ 2 / (2 * m ^ 2) * (a ^ 2 * |θ - θ'|) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * θ * θ'), abs_of_nonneg (sq_nonneg n'),
      abs_sub_comm θ' θ]
    calc n' ^ 2 * |θ - θ'| / (2 * θ * θ') ≤ ((1 + B) * a) ^ 2 * |θ - θ'| / (2 * m * m) := by gcongr
      _ = (1 + B) ^ 2 / (2 * m ^ 2) * (a ^ 2 * |θ - θ'|) := by field_simp
  rw [hq]
  exact (abs_add_le _ _).trans (add_le_add hq1 hq2)

private lemma weak_alg {k1 k2 k3 x y z a l1 l2 q d : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 1 ≤ a) (hl1 : l1 ≤ k1 * x) (hl2 : l2 ≤ k1 * z)
    (hq : q ≤ k2 * (a * y) + k3 * (a * z)) (hd : d ≤ l1 + 3 / 2 * l2 + q) :
    d ≤ (3 * k1 + k2 + k3) * (a * (x + y + z)) := by
  have h1 : x ≤ a * x := le_mul_of_one_le_left hx ha
  have h2 : z ≤ a * z := le_mul_of_one_le_left hz ha
  have h3 : k1 * x ≤ k1 * (a * x) := mul_le_mul_of_nonneg_left h1 hk1
  have h4 : k1 * z ≤ k1 * (a * z) := mul_le_mul_of_nonneg_left h2 hk1
  have ha0 : 0 ≤ a := by linarith
  have e1 : 0 ≤ k1 * (a * x) := by positivity
  have e2 : 0 ≤ k1 * (a * y) := by positivity
  have e3 : 0 ≤ k1 * (a * z) := by positivity
  have e4 : 0 ≤ k2 * (a * x) := by positivity
  have e5 : 0 ≤ k2 * (a * z) := by positivity
  have e6 : 0 ≤ k3 * (a * x) := by positivity
  have e7 : 0 ≤ k3 * (a * y) := by positivity
  have h5 : (3 * k1 + k2 + k3) * (a * (x + y + z)) = 3 * (k1 * (a * x)) + 3 * (k1 * (a * y)) + 3 * (k1 * (a * z)) +
      k2 * (a * x) + k2 * (a * y) + k2 * (a * z) + k3 * (a * x) + k3 * (a * y) + k3 * (a * z) := by ring
  rw [h5]
  linarith

private lemma weak_norm_shift {B u : ℝ} (hB : 0 < B) (hu : |u| ≤ B) (v : Vec3) : ‖v - u • e1‖ ≤ (1 + B) * ang v := by
  have ha := one_le_ang v
  have hva := norm_le_ang v
  calc ‖v - u • e1‖ ≤ ‖v‖ + ‖u • e1‖ := norm_sub_le _ _
    _ = ‖v‖ + |u| := by rw [norm_smul, weak_e1_norm, mul_one, Real.norm_eq_abs]
    _ ≤ (1 + B) * ang v := by nlinarith

private lemma weak_wExp_sub {m B : ℝ} (hm : 0 < m) {S S' : State} (hS : S.InBox m B) (hS' : S'.InBox m B) (v : Vec3) :
    |wExp S v - wExp S' v| ≤
      (3 * (1 / m) + (1 + B) / m + (1 + B) ^ 2 / (2 * m ^ 2)) * (ang v ^ 2 * stateDist S S') := by
  obtain ⟨hρ1, hρ2, hu, hθ1, hθ2⟩ := hS
  obtain ⟨hρ1', hρ2', hu', hθ1', hθ2'⟩ := hS'
  have hB : 0 < B := hm.trans_le (hρ1.trans hρ2)
  have hθ0 : 0 < S.θ := hm.trans_le hθ1
  have hθ0' : 0 < S'.θ := hm.trans_le hθ1'
  have hpi := Real.pi_pos
  have hnn : |‖v - S.u • e1‖ - ‖v - S'.u • e1‖| ≤ |S.u - S'.u| := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have h1 : v - S.u • e1 - (v - S'.u • e1) = (S'.u - S.u) • e1 := by rw [sub_smul]; abel
    rw [h1, norm_smul, weak_e1_norm, mul_one, Real.norm_eq_abs, abs_sub_comm]
  have hl1 := weak_log_sub hm hρ1 hρ1'
  have hl2 := weak_log_sub hm hθ1 hθ1'
  have hl3 : Real.log (2 * Real.pi * S.θ) - Real.log (2 * Real.pi * S'.θ) = Real.log S.θ - Real.log S'.θ := by
    rw [Real.log_mul (by positivity) hθ0.ne', Real.log_mul (by positivity) hθ0'.ne']; ring
  have hq := weak_quad_Weak hm hB hθ1 hθ1' (one_le_ang v) (norm_nonneg (v - S.u • e1)) (norm_nonneg (v - S'.u • e1))
    (weak_norm_shift hB hu v) (weak_norm_shift hB hu' v) hnn
  have hsplit : wExp S v - wExp S' v = (Real.log S.ρ - Real.log S'.ρ) - 3 / 2 * (Real.log S.θ - Real.log S'.θ) -
      (‖v - S.u • e1‖ ^ 2 / (2 * S.θ) - ‖v - S'.u • e1‖ ^ 2 / (2 * S'.θ)) := by
    rw [← hl3]; unfold wExp; ring
  have h1 : |wExp S v - wExp S' v| ≤ |Real.log S.ρ - Real.log S'.ρ| + 3 / 2 * |Real.log S.θ - Real.log S'.θ| +
      |‖v - S.u • e1‖ ^ 2 / (2 * S.θ) - ‖v - S'.u • e1‖ ^ 2 / (2 * S'.θ)| := by
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  unfold stateDist
  rw [div_eq_mul_one_div, mul_comm] at hl1 hl2
  exact weak_alg (by positivity) (by positivity) (by positivity) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (one_le_pow₀ (one_le_ang v)) hl1 hl2 hq h1

/-- All Maxwellians of a box are bounded by a multiple of one Maxwellian. -/
private lemma weak_gas_dom {m B : ℝ} (hm : 0 < m) (hB : 0 < B) :
    ∃ D ≥ (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, S.gas v ≤ D * maxwellian 1 0 (2 * B) v := by
  have hpi := Real.pi_pos
  have hN : 0 < (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2) / (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2),
    by positivity, ?_⟩
  rintro S ⟨hρ1, hρ2, hu, hθ1, hθ2⟩ v
  have hθ0 : 0 < S.θ := hm.trans_le hθ1
  have hρ0 : 0 < S.ρ := hm.trans_le hρ1
  have hexp : -‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ B / 2 + -‖v - 0‖ ^ 2 / (2 * (2 * B)) := by
    have h1 : ‖v‖ ≤ ‖v - S.u • e1‖ + |S.u| := by
      have h2 := norm_add_le (v - S.u • e1) (S.u • e1)
      rw [sub_add_cancel, norm_smul, weak_e1_norm, mul_one, Real.norm_eq_abs] at h2
      exact h2
    have h2 : ‖v‖ ^ 2 ≤ 2 * ‖v - S.u • e1‖ ^ 2 + 2 * B ^ 2 := by
      have h3 : ‖v‖ ^ 2 ≤ (‖v - S.u • e1‖ + |S.u|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 : |S.u| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      nlinarith [sq_nonneg (‖v - S.u • e1‖ - |S.u|)]
    have h5 : ‖v - S.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by gcongr
    have h6 : ‖v‖ ^ 2 / (2 * (2 * B)) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B) + B / 2 := by
      have h7 : ‖v - S.u • e1‖ ^ 2 / (2 * B) + B / 2 = (2 * ‖v - S.u • e1‖ ^ 2 + 2 * B ^ 2) / (2 * (2 * B)) := by
        field_simp
      rw [h7]; gcongr
    rw [sub_zero, neg_div, neg_div]
    linarith
  have hrp : (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  unfold State.gas maxwellian
  calc S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ))
      ≤ B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2 + -‖v - 0‖ ^ 2 / (2 * (2 * B))) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; field_simp

/-- The Maxwellian depends on its parameters in a Lipschitz continuous way. -/
private lemma weak_gas_lip {p m B : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hB : 0 < B) :
    ∃ C ≥ (0 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v,
      ang v ^ p * |S.gas v - S'.gas v| ≤ C * stateDist S S' := by
  obtain ⟨D, hD, hdom⟩ := weak_gas_dom hm hB
  obtain ⟨K, hK, hKb⟩ := maxwellian_weighted_bound (p + 2) 1 (2 * B) 0 (by linarith) one_pos (by linarith)
  set C₀ := 3 * (1 / m) + (1 + B) / m + (1 + B) ^ 2 / (2 * m ^ 2) with hC₀
  have hC₀' : 0 ≤ C₀ := by positivity
  refine ⟨C₀ * (2 * D * K), by positivity, fun S S' hS hS' v => ?_⟩
  have hd : 0 ≤ stateDist S S' := by unfold stateDist; positivity
  have hav := ang_pos v
  have h1 : |S.gas v - S'.gas v| ≤ C₀ * (ang v ^ 2 * stateDist S S') * (2 * D * maxwellian 1 0 (2 * B) v) := by
    have h2 := hdom S hS v
    have h3 := hdom S' hS' v
    rw [weak_gas_eq (hm.trans_le hS.1) (hm.trans_le hS.2.2.2.1)] at h2 ⊢
    rw [weak_gas_eq (hm.trans_le hS'.1) (hm.trans_le hS'.2.2.2.1)] at h3 ⊢
    refine (weak_exp_sub _ _).trans ?_
    refine mul_le_mul (weak_wExp_sub hm hS hS' v) (by linarith) (by positivity) (by positivity)
  have hpow : ang v ^ p * ang v ^ 2 = ang v ^ (p + 2) := by
    rw [Real.rpow_add hav, Real.rpow_two]
  calc ang v ^ p * |S.gas v - S'.gas v|
      ≤ ang v ^ p * (C₀ * (ang v ^ 2 * stateDist S S') * (2 * D * maxwellian 1 0 (2 * B) v)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hav.le _)
    _ = C₀ * (2 * D * (ang v ^ (p + 2) * maxwellian 1 0 (2 * B) v)) * stateDist S S' := by rw [← hpow]; ring
    _ ≤ C₀ * (2 * D * K) * stateDist S S' := by gcongr; exact hKb v

/-! ### The states of a weak wave -/

private lemma weak_dist_comm (S S' : State) : stateDist S S' = stateDist S' S := by
  unfold stateDist
  rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]

private lemma weak_dist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

private lemma weak_dist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  have h1 := abs_sub_le S.ρ S'.ρ S''.ρ
  have h2 := abs_sub_le S.u S'.u S''.u
  have h3 := abs_sub_le S.θ S'.θ S''.θ
  linarith

/-- A state near a state of the box lies in a larger box. -/
private lemma weak_box {m B B' δ : ℝ} {S S' : State} (hS : S.InBox m B) (hd : stateDist S S' ≤ δ) (hδ : δ ≤ m / 2)
    (hB' : B + δ ≤ B') : S'.InBox (m / 2) B' := by
  obtain ⟨hρ1, hρ2, hu, hθ1, hθ2⟩ := hS
  unfold stateDist at hd
  have h1 := abs_nonneg (S.ρ - S'.ρ)
  have h2 := abs_nonneg (S.u - S'.u)
  have h3 := abs_nonneg (S.θ - S'.θ)
  have h4 := abs_le.mp (by linarith : |S.ρ - S'.ρ| ≤ δ)
  have h5 := abs_le.mp (by linarith : |S.u - S'.u| ≤ δ)
  have h6 := abs_le.mp (by linarith : |S.θ - S'.θ| ≤ δ)
  have h7 := abs_le.mp hu
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma weak_fan_real {s Sb D ρ B cL cR c0 c1 c3 : ℝ} (hs : 0 < s) (hsL : s ≤ cL) (hLS : cL ≤ Sb) (hRS : cR ≤ Sb)
    (h0 : 0 < c0) (h1 : c0 ≤ c1) (h1' : c1 ≤ cL) (h3 : c0 ≤ c3) (h3' : c3 ≤ cR) (hDL : cL - c0 ≤ D) (hDR : cR - c0 ≤ D)
    (hρ : 0 ≤ ρ) (hρB : ρ ≤ B) :
    |ρ - ρ * ((c1 + c3 - c0) / cL) ^ 3| ≤ B * (D / s * ((2 * Sb / s) ^ 2 + 2 * Sb / s + 1)) ∧
    |3 * (cL - c1) + 3 * (c3 - c0)| ≤ 6 * D ∧
    |3 / 5 * cL ^ 2 - 3 / 5 * (c1 + c3 - c0) ^ 2| ≤ 3 / 5 * (D * (3 * Sb)) := by
  have hcL : 0 < cL := hs.trans_le hsL
  have hSb : 0 < Sb := hcL.trans_le hLS
  have hD : 0 ≤ D := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = c1 + c3 - c0 := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 < c := by linarith
  have hc2 : c ≤ 2 * Sb := by linarith
  have hcd : |c - cL| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · have hk0 : 0 ≤ c / cL := by positivity
    have hk1 : c / cL ≤ 2 * Sb / s := by gcongr
    have hk2 : |c / cL - 1| ≤ D / s := by
      have h4 : c / cL - 1 = (c - cL) / cL := by field_simp
      rw [h4, abs_div, abs_of_pos hcL]; gcongr
    have h5 : ρ - ρ * (c / cL) ^ 3 = -(ρ * ((c / cL - 1) * ((c / cL) ^ 2 + c / cL + 1))) := by ring
    rw [h5, abs_neg, abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg (by positivity : 0 ≤ (c / cL) ^ 2 + c / cL + 1)]
    have hB : 0 ≤ B := hρ.trans hρB
    gcongr
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h6 : 3 / 5 * cL ^ 2 - 3 / 5 * c ^ 2 = -(3 / 5 * ((c - cL) * (c + cL))) := by ring
    rw [h6, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5), abs_of_pos (by linarith : 0 < c + cL)]
    have h7 : c + cL ≤ 3 * Sb := by linarith
    gcongr

private lemma weak_sound_sub {s c c0 θ θ0 β : ℝ} (hs : 0 < s) (hsc : s ≤ c) (hc : c ^ 2 = 5 / 3 * θ) (h0 : 0 < c0)
    (hθ0 : θ0 = 3 / 5 * c0 ^ 2) (hβ : |θ - θ0| ≤ β) (hc0 : c0 ≤ c) : c - c0 ≤ 5 / 3 / s * β := by
  have h1 : (c - c0) * s ≤ 5 / 3 * β := by
    have h2 : (c - c0) * (c + c0) = 5 / 3 * (θ - θ0) := by rw [hθ0]; linear_combination hc
    have h3 : (c - c0) * s ≤ (c - c0) * (c + c0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 := le_abs_self (θ - θ0)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  exact h1

private lemma weak_sound_bounds {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) :
    Real.sqrt (5 / 3 * m) ≤ S.sound ∧ S.sound ≤ Real.sqrt (5 / 3 * B) ∧ S.sound ^ 2 = 5 / 3 * S.θ := by
  obtain ⟨-, -, -, h1, h2⟩ := hS
  refine ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩

/-- All states of a wave are near its end states. -/
private lemma weak_fan_dist {m B : ℝ} (hm : 0 < m) (hB : 0 < B) :
    ∃ C ≥ (0 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → ∀ ξ,
      stateDist L (centeredWave L R ξ) ≤ C * waveStrength L R ∧
      stateDist R (centeredWave L R ξ) ≤ C * waveStrength L R := by
  set s := Real.sqrt (5 / 3 * m) with hs_def
  set Sb := Real.sqrt (5 / 3 * B) with hSb_def
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hSb : 0 < Sb := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨D₁, hD₁, hD₁0⟩ : ∃ D₁ : ℝ, D₁ = 5 / 3 / s ∧ 0 ≤ D₁ := ⟨_, rfl, by positivity⟩
  obtain ⟨C₁, hC₁, hC₁0⟩ : ∃ C₁ : ℝ, C₁ = B * (D₁ / s * ((2 * Sb / s) ^ 2 + 2 * Sb / s + 1)) + 6 * D₁ +
      3 / 5 * (D₁ * (3 * Sb)) ∧ 0 ≤ C₁ := ⟨_, rfl, by positivity⟩
  refine ⟨C₁ + 1, by linarith, fun L R hLR hL hR ξ => ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = waveStrength L R := ⟨_, rfl⟩
  have hβLR : stateDist L R ≤ β := by rw [hβ]; exact le_max_left _ _
  have hβL : stateDist L (midState L R) ≤ β := by
    rw [hβ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hβR : stateDist (midState L R) R ≤ β := by
    rw [hβ]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hθd : ∀ S S' : State, |S.θ - S'.θ| ≤ stateDist S S' := fun S S' => by
    unfold stateDist; linarith [abs_nonneg (S.ρ - S'.ρ), abs_nonneg (S.u - S'.u)]
  obtain ⟨hL1, hL2, hL3⟩ := weak_sound_bounds hm hL
  obtain ⟨hR1, hR2, hR3⟩ := weak_sound_bounds hm hR
  have hmid : (midState L R).θ = 3 / 5 * midSound L R ^ 2 := rfl
  have hDL : L.sound - midSound L R ≤ D₁ * β := by
    rw [hD₁]
    exact weak_sound_sub hs hL1 hL3 hLR.noVacuum hmid ((hθd _ _).trans hβL) hLR.first
  have hDR : R.sound - midSound L R ≤ D₁ * β := by
    rw [hD₁]
    refine weak_sound_sub hs hR1 hR3 hLR.noVacuum hmid ((hθd _ _).trans ?_) hLR.third
    rw [weak_dist_comm]; exact hβR
  have h1 : midSound L R ≤ fanSound₁ L R ξ := le_max_left _ _
  have h1' : fanSound₁ L R ξ ≤ L.sound := max_le hLR.first (min_le_left _ _)
  have h3 : midSound L R ≤ fanSound₃ L R ξ := le_max_left _ _
  have h3' : fanSound₃ L R ξ ≤ R.sound := max_le hLR.third (min_le_left _ _)
  obtain ⟨hr1, hr2, hr3⟩ := weak_fan_real hs hL1 hL2 hR2 hLR.noVacuum h1 h1' h3 h3' hDL hDR hLR.ρL.le hL.2.1
  have hLcw : stateDist L (centeredWave L R ξ) ≤ C₁ * β := by
    have hρe : (centeredWave L R ξ).ρ =
        L.ρ * ((fanSound₁ L R ξ + fanSound₃ L R ξ - midSound L R) / L.sound) ^ 3 := rfl
    have hue : (centeredWave L R ξ).u =
        L.u + 3 * (L.sound - fanSound₁ L R ξ) + 3 * (fanSound₃ L R ξ - midSound L R) := rfl
    have hθe : (centeredWave L R ξ).θ = 3 / 5 * (fanSound₁ L R ξ + fanSound₃ L R ξ - midSound L R) ^ 2 := rfl
    have hLθ : L.θ = 3 / 5 * L.sound ^ 2 := by rw [hL3]; ring
    have hu' : |L.u - (centeredWave L R ξ).u| ≤ 6 * (D₁ * β) := by
      rw [hue, abs_sub_comm]
      have h4 : L.u + 3 * (L.sound - fanSound₁ L R ξ) + 3 * (fanSound₃ L R ξ - midSound L R) - L.u =
          3 * (L.sound - fanSound₁ L R ξ) + 3 * (fanSound₃ L R ξ - midSound L R) := by ring
      rw [h4]; exact hr2
    have hθ' : |L.θ - (centeredWave L R ξ).θ| ≤ 3 / 5 * (D₁ * β * (3 * Sb)) := by
      rw [hθe, hLθ]; exact hr3
    have hρ' : |L.ρ - (centeredWave L R ξ).ρ| ≤ B * (D₁ * β / s * ((2 * Sb / s) ^ 2 + 2 * Sb / s + 1)) := by
      rw [hρe]; exact hr1
    have h5 : C₁ * β = B * (D₁ * β / s * ((2 * Sb / s) ^ 2 + 2 * Sb / s + 1)) + 6 * (D₁ * β) +
        3 / 5 * (D₁ * β * (3 * Sb)) := by rw [hC₁]; ring
    rw [h5]
    unfold stateDist
    linarith
  have hβ0 : 0 ≤ β := (weak_dist_nonneg _ _).trans hβLR
  rw [← hβ]
  refine ⟨by linarith, ?_⟩
  have h6 := weak_dist_triangle R L (centeredWave L R ξ)
  rw [weak_dist_comm R L] at h6
  linarith

/-! ### The entropy at the time `t₀` -/

private lemma weak_wave_measurable (L R : State) (t : ℝ) : Measurable (waveGas L R t) := by
  have h1 : Measurable (fun ξ : ℝ => (centeredWave L R ξ).ρ) := by
    simp only [centeredWave, isentropic, fanSound₁, fanSound₃]; fun_prop
  have h2 : Measurable (fun ξ : ℝ => (centeredWave L R ξ).u) := by
    simp only [centeredWave, isentropic, fanSound₁, fanSound₃]; fun_prop
  have h3 : Measurable (fun ξ : ℝ => (centeredWave L R ξ).θ) := by
    simp only [centeredWave, isentropic, fanSound₁, fanSound₃]; fun_prop
  have hx : Measurable (fun z : Phase => z.1 / t) := measurable_fst.div_const t
  have h1' : Measurable (fun z : Phase => (centeredWave L R (z.1 / t)).ρ) := h1.comp hx
  have h2' : Measurable (fun z : Phase => (centeredWave L R (z.1 / t)).u) := h2.comp hx
  have h3' : Measurable (fun z : Phase => (centeredWave L R (z.1 / t)).θ) := h3.comp hx
  unfold waveGas State.gas maxwellian
  exact (h1'.mul ((h3'.const_mul (2 * Real.pi)).pow_const _)).mul
    (Real.measurable_exp.comp ((((measurable_snd.sub (h2'.smul_const e1)).norm.pow_const 2).neg).div
      (h3'.const_mul 2)))

private lemma weak_jump_measurable (L R : State) : Measurable (jumpGas L R) := by
  have h : ∀ S : State, Measurable (fun z : Phase => S.gas z.2) := fun S => by
    unfold State.gas maxwellian; fun_prop
  unfold jumpGas
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) (h L) (h R)

private lemma weak_entropy {m B C K C' t₀ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hC' : 0 ≤ C') (ht₀ : 0 < t₀) {L R : State}
    (hch : ∀ (S S' : State) (g : Vec3 → ℝ), S.InBox m B → S'.InBox m B → Measurable g → (∀ v, 0 ≤ g v) →
      (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S'.gas v))) ≤
        ENNReal.ofReal C * (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) +
          ENNReal.ofReal (C * stateDist S S' ^ 2))
    (hL : L.InBox m B) (hR : R.InBox m B) (hW : ∀ ξ, (centeredWave L R ξ).InBox m B)
    (hd : ∀ ξ, stateDist L (centeredWave L R ξ) ≤ C' ∧ stateDist R (centeredWave L R ξ) ≤ C')
    (hleft : ∀ ξ ≤ -K, centeredWave L R ξ = L) (hright : ∀ ξ ≥ K, centeredWave L R ξ = R)
    {f₀ : Phase → ℝ} (hf₀ : Measurable f₀) (hf₀' : ∀ z, 0 ≤ f₀ z) :
    relEnt f₀ (waveGas L R t₀) ≤ ENNReal.ofReal C * relEnt f₀ (jumpGas L R) +
      ENNReal.ofReal (C * C' ^ 2 * (2 * K * t₀)) := by
  have hmeas : ∀ g : Phase → ℝ, Measurable g → Measurable (fun z => ENNReal.ofReal (relDensity (f₀ z) (g z))) := by
    intro g hg
    unfold relDensity
    exact (((hf₀.mul (Real.measurable_log.comp (hf₀.div hg))).sub hf₀).add hg).ennreal_ofReal
  have hmW := hmeas _ (weak_wave_measurable L R t₀)
  have hmJ := hmeas _ (weak_jump_measurable L R)
  have hslice : ∀ x : ℝ, (∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f₀ (x, v)) (waveGas L R t₀ (x, v)))) ≤
      ENNReal.ofReal C * (∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f₀ (x, v)) (jumpGas L R (x, v)))) +
        (Icc (-(K * t₀)) (K * t₀)).indicator (fun _ => ENNReal.ofReal (C * C' ^ 2)) x := by
    intro x
    have hfx : Measurable (fun v : Vec3 => f₀ (x, v)) := hf₀.comp (measurable_const.prodMk measurable_id)
    -- the state of the jump at `x`
    obtain ⟨S, hS, hSJ, hSd, hSo⟩ : ∃ S : State, S.InBox m B ∧ (∀ v, jumpGas L R (x, v) = S.gas v) ∧
        stateDist S (centeredWave L R (x / t₀)) ≤ C' ∧
        (x ∉ Icc (-(K * t₀)) (K * t₀) → centeredWave L R (x / t₀) = S) := by
      by_cases hx : x < 0
      · refine ⟨L, hL, fun v => by simp [jumpGas, hx], (hd _).1, fun hxn => hleft _ ?_⟩
        have hKt : 0 ≤ K * t₀ := by positivity
        have h1 : x < -(K * t₀) := by
          by_contra h
          exact hxn ⟨not_lt.mp h, by linarith⟩
        rw [div_le_iff₀ ht₀]; linarith
      · refine ⟨R, hR, fun v => by simp [jumpGas, hx], (hd _).2, fun hxn => hright _ ?_⟩
        have hKt : 0 ≤ K * t₀ := by positivity
        have h1 : K * t₀ < x := by
          by_contra h
          exact hxn ⟨by linarith [not_lt.mp hx], not_lt.mp h⟩
        rw [ge_iff_le, le_div_iff₀ ht₀]; linarith
    simp only [hSJ]
    refine (hch S (centeredWave L R (x / t₀)) (fun v => f₀ (x, v)) hS (hW _) hfx (fun v => hf₀' _)).trans ?_
    gcongr
    by_cases hx : x ∈ Icc (-(K * t₀)) (K * t₀)
    · rw [indicator_of_mem hx]
      have h0 := weak_dist_nonneg S (centeredWave L R (x / t₀))
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    · rw [indicator_of_notMem hx, hSo hx]
      simp [stateDist]
  have hJx : Measurable (fun x : ℝ => ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f₀ (x, v)) (jumpGas L R (x, v)))) :=
    hmJ.lintegral_prod_right'
  unfold relEnt
  rw [Measure.volume_eq_prod, lintegral_prod _ hmW.aemeasurable, lintegral_prod _ hmJ.aemeasurable]
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_add_left (hJx.const_mul _), lintegral_const_mul _ hJx, lintegral_indicator_const measurableSet_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  linarith

/-! ### The wave at two times -/

private lemma weak_wave_shift {K t a : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (ha : 0 ≤ a) {L R : State}
    (hlip : ∀ ξ ξ', stateDist (centeredWave L R ξ) (centeredWave L R ξ') ≤ K * |ξ - ξ'|)
    (hleft : ∀ ξ ≤ -K, centeredWave L R ξ = L) (hright : ∀ ξ ≥ K, centeredWave L R ξ = R) (x : ℝ) :
    stateDist (centeredWave L R (x / (t + a))) (centeredWave L R (x / t)) ≤ K * (K * a / t) := by
  have hta : 0 < t + a := by linarith
  have hrel : x / t = x / (t + a) * ((t + a) / t) := by field_simp
  have hge : 1 ≤ (t + a) / t := by rw [le_div_iff₀ ht]; linarith
  have hrhs : 0 ≤ K * (K * a / t) := by positivity
  have hself : ∀ S : State, stateDist S S = 0 := fun S => by simp [stateDist]
  by_cases h1 : x / (t + a) ≤ -K
  · have h2 : x / t ≤ -K := by rw [hrel]; nlinarith
    rw [hleft _ h1, hleft _ h2, hself]; exact hrhs
  by_cases h2 : K ≤ x / (t + a)
  · have h3 : K ≤ x / t := by rw [hrel]; nlinarith
    rw [hright _ h2, hright _ h3, hself]; exact hrhs
  refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have h3 : |x / (t + a)| ≤ K := abs_le.mpr ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
  have h4 : x / (t + a) - x / t = -(x / (t + a) * (a / t)) := by field_simp; ring
  rw [h4, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / t), mul_div_assoc]
  gcongr

private lemma weak_phase_le {p c : ℝ} {g : Phase → ℝ} (h : ∀ z, ang z.2 ^ p * |g z| ≤ c) :
    phaseNorm p g ≤ ENNReal.ofReal c :=
  essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (h z))

private lemma weak_phase_triangle {p : ℝ} (g₁ g₂ g₃ : Phase → ℝ) :
    phaseNorm p (fun z => g₁ z - g₃ z) ≤ phaseNorm p (fun z => g₁ z - g₂ z) + phaseNorm p (fun z => g₂ z - g₃ z) := by
  unfold phaseNorm
  refine le_trans (essSup_mono_ae (Eventually.of_forall fun z => ?_)) (ENNReal.essSup_add_le _ _)
  have h0 : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) h0)

/-- The centered wave at the times `t + a` and `t`. -/
private lemma weak_wave_tendsto {p m B K a : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hB : 0 < B) (hK : 0 ≤ K) (ha : 0 ≤ a)
    {L R : State} (hW : ∀ ξ, (centeredWave L R ξ).InBox m B)
    (hlip : ∀ ξ ξ', stateDist (centeredWave L R ξ) (centeredWave L R ξ') ≤ K * |ξ - ξ'|)
    (hleft : ∀ ξ ≤ -K, centeredWave L R ξ = L) (hright : ∀ ξ ≥ K, centeredWave L R ξ = R) :
    Tendsto (fun t => phaseNorm p (fun z => waveGas L R (t + a) z - waveGas L R t z)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hlipg⟩ := weak_gas_lip (p := p) hp hm hB
  have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (C * (K * (K * a / t)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => K * a / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 := ENNReal.tendsto_ofReal ((h2.const_mul K).const_mul C)
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun t => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine weak_phase_le fun z => ?_
  exact (hlipg _ _ (hW _) (hW _) z.2).trans
    (mul_le_mul_of_nonneg_left (weak_wave_shift hK ht ha hlip hleft hright z.1) hC)

/-- **Corollary 1.5:** weak waves need not be old. -/
theorem weak_wave_survives (H : CitedInputs) {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P) (hh : 0 < h) :
    ∃ δ₀ > (0 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → waveStrength L R ≤ δ₀ →
      ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P →
        relEnt f₀ (jumpGas L R) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
            (∃ W : ℝ, ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) := by
  -- the boxes and the constants
  obtain ⟨B₁, hB₁d⟩ : ∃ B₁ : ℝ, B₁ = max B 1 + 1 := ⟨_, rfl⟩
  have hBB₁ : B + 1 ≤ B₁ := by rw [hB₁d]; linarith [le_max_left B 1]
  have hB₁ : 1 ≤ B₁ := by rw [hB₁d]; linarith [le_max_right B 1]
  have hm₁ : 0 < m / 2 := by positivity
  obtain ⟨K, hK, hprops⟩ := centered_wave_props hm₁ hB₁
  have hK0 : 0 < K := by linarith
  have hm₂ : 0 < m / 2 / K := by positivity
  have hB₂ : 1 ≤ K * B₁ := by nlinarith
  obtain ⟨C₁, hC₁, hch⟩ := change_reference hm₂ hB₂
  obtain ⟨Cf, hCf, hfan⟩ := weak_fan_dist hm₁ (by linarith : 0 < B₁)
  have hh' : 0 < C₁ * h + C₁ * Cf ^ 2 * (2 * K) := by positivity
  obtain ⟨ts, hts, W, hmain⟩ := rarefaction_survives H (B := B₁) hp hm₁ hP hh'
  have hts0 : 0 < ts := by linarith
  refine ⟨min (min (m / 2) 1) (1 / ts), by positivity, ?_⟩
  intro L R hLR hL hδ f₀ hf₀m hf₀n hf₀P hf₀h
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = waveStrength L R := ⟨_, rfl⟩
  have hβLR : stateDist L R ≤ β := by rw [hβ]; exact le_max_left _ _
  have hβL : stateDist L (midState L R) ≤ β := by
    rw [hβ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hβ0 : 0 ≤ β := (weak_dist_nonneg _ _).trans hβLR
  rw [← hβ] at hδ
  have hβm : β ≤ m / 2 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ1 : β ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hβts : β * ts ≤ 1 := by
    have h1 : β ≤ 1 / ts := hδ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hts0] at h1
  -- all states lie in the larger box
  have hL₁ : L.InBox (m / 2) B₁ := weak_box hL (by simpa [stateDist] using hβ0) hβm (by linarith)
  have hR₁ : R.InBox (m / 2) B₁ := weak_box hL hβLR hβm (by linarith)
  have hM₁ : (midState L R).InBox (m / 2) B₁ := weak_box hL hβL hβm (by linarith)
  obtain ⟨-, -, hcw, -, hlip, -, -, hleft, hright⟩ := hprops L R hLR hL₁ hR₁ hM₁
  have hL₂ : L.InBox (m / 2 / K) (K * B₁) := by
    have h1 := hcw (-K); rwa [hleft (-K) le_rfl] at h1
  have hR₂ : R.InBox (m / 2 / K) (K * B₁) := by
    have h1 := hcw K; rwa [hright K le_rfl] at h1
  -- the entropy at the time `ts`
  have hent : relEnt f₀ (waveGas L R ts) ≤ ENNReal.ofReal (C₁ * h + C₁ * Cf ^ 2 * (2 * K)) := by
    have hfan' : ∀ ξ, stateDist L (centeredWave L R ξ) ≤ Cf * β ∧ stateDist R (centeredWave L R ξ) ≤ Cf * β := by
      rw [hβ]; exact hfan L R hLR hL₁ hR₁
    refine (weak_entropy (by linarith) hK0.le (by positivity) hts0
      (fun S S' g hS hS' hg hg' => (hch S S' g hS hS' hg hg').1) hL₂ hR₂ hcw hfan' hleft hright hf₀m hf₀n).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by linarith : 0 ≤ C₁)]
    refine add_le_add (mul_le_mul_right hf₀h _) (ENNReal.ofReal_le_ofReal ?_)
    have h1 : β ^ 2 * ts ≤ 1 := by nlinarith
    calc C₁ * (Cf * β) ^ 2 * (2 * K * ts) = C₁ * Cf ^ 2 * (2 * K) * (β ^ 2 * ts) := by ring
      _ ≤ C₁ * Cf ^ 2 * (2 * K) * 1 := by gcongr
      _ = C₁ * Cf ^ 2 * (2 * K) := mul_one _
  obtain ⟨F, hF, hFu, hFW, hFt⟩ := hmain L R hLR hL₁ hR₁ hM₁ ts le_rfl f₀ hf₀m hf₀n hf₀P hent
  refine ⟨fun t => F (t + ts), weak_shift (by ring) hF, ?_, ⟨W, fun t ht => hFW _ (by linarith)⟩, ?_⟩
  · intro g hg t ht
    have h1 := hFu (fun t => g (t + -ts)) (weak_shift (by ring) hg) (t + ts) (by linarith)
    simpa using h1
  · have h1 : Tendsto (fun t => phaseNorm p (fun z => F (t + ts) z - waveGas L R (t + ts) z)) atTop (𝓝 0) :=
      hFt.comp (tendsto_atTop_add_const_right atTop ts tendsto_id)
    have h2 := weak_wave_tendsto (p := p) (by linarith) hm₂ (by positivity : 0 < K * B₁) hK0.le hts0.le hcw hlip
      hleft hright
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun t => bot_le)
      (fun t => weak_phase_triangle _ _ _)

end GasFollowsEuler
