-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux11

public import GasFollowsEuler.Steps.LayerEstimatesAux12

@[expose] public section

/-! # Tools for the initial layer, 18: the gas far away, and pointwise bounds for the entropy -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- A Maxwellian is a homogeneous solution. -/
lemma homV_gas {p m B : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hB : 1 ≤ B) {S : State} (hS : S.InBox m B) : HomV p (fun _ => S.gas) S.gas where
  meas := (gas_meas S).comp measurable_snd
  nonneg := fun _ _ v => (gas_pos hm hS v).le
  bdd := fun _ _ => by
    obtain ⟨C, _, h⟩ := box_eb hp hm hB
    exact ⟨C, fun _ _ => (h S hS).vb⟩
  init := Eventually.of_forall fun _ => rfl
  mild := Eventually.of_forall fun v t _ => by
    have h : Q S.gas v = 0 := Q_maxwellian_eq_zero _ _ _ v
    simp [h]

/-- Where the datum is a Maxwellian, it is the one of its state. -/
lemma far_gas {p L₀ : ℝ} {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) {x : ℝ} {S : State} (h : F x = S.gas) :
    (gasState (F x)).gas = F x := by
  have hpos := hF.pos x
  have hθ : 0 < S.θ := by
    by_contra hneg
    have h0 : (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) = 0 := by
      rcases (not_lt.mp hneg).eq_or_lt with h1 | h1
      · rw [h1, mul_zero]; exact Real.zero_rpow (by norm_num)
      · rw [Real.rpow_def_of_neg (by have := Real.pi_pos; nlinarith)]
        have : Real.cos (-(3 : ℝ) / 2 * Real.pi) = 0 := by
          rw [show -(3 : ℝ) / 2 * Real.pi = -(Real.pi + Real.pi / 2) by ring, Real.cos_neg, Real.cos_add]
          simp
        rw [this, mul_zero]
    have h2 : F x = fun _ => 0 := by
      rw [h]; ext v; unfold State.gas maxwellian; rw [h0]; ring
    have h3 : dens (F x) = 0 := by rw [h2]; unfold dens; simp
    linarith [hpos.1]
  have hρ : 0 < S.ρ := by
    have h1 : dens (F x) = S.ρ := by rw [h]; exact integral_maxwellian hθ _
    rw [← h1]; exact hpos.1
  rw [far_state hF x, h]
  exact mx_locMax hρ hθ _

/-- The weight `e^{-|x - y|/ℓ}`. -/
noncomputable def oe (ℓ y x : ℝ) : ℝ := Real.exp (-|x - y| / ℓ)

lemma oe_ok {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (y : ℝ) : OmOK ℓ (oe ℓ y) := by
  have h0 : 0 < ℓ := by linarith
  refine ⟨fun x => ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩, fun x x' => ?_⟩
  · have := abs_nonneg (x - y); exact div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
  · unfold oe
    rw [← Real.exp_add, ← add_div]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ h0.le)
    have := abs_sub_le x' x y
    rw [abs_sub_comm x' x] at this; linarith

/-- **Step 5**: the gas far away. -/
lemma far_away (H : CitedInputs) {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) {W : ℝ} (hW : 1 ≤ W) :
    ∃ ℓ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t₀ ≥ (1 : ℝ), ∀ t₁ ≥ (0 : ℝ), ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Icc 0 t₁) f (scF F t₀) →
      (∀ t ∈ Icc 0 t₁, PB p W (f t)) → ∀ᵐ z : Phase, 2 * max L₀ 1 * t₀ ≤ |z.1| →
        |f t₁ z - (gasState (F (z.1 / t₀))).gas z.2| ≤ C * Real.exp (C * t₁) * Real.exp (-|z.1| / (2 * ℓ)) * ang z.2 ^ (-p) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨m, B, hm, hm1, hB, hbox⟩ := far_box hp hF
  obtain ⟨K, hK, hFb, _, _⟩ := far_diff hF
  obtain ⟨KM, hKM, hKMb⟩ := box_eb hp0 hm hB
  obtain ⟨ν, hν, hνb⟩ := box_nu hp hm hB
  obtain ⟨ℓ, CS, hLS⟩ := exists_LS H (p := p) (W := W + KM) (ν := ν / 2) hp (by linarith) (by linarith)
  have hℓ := hLS.1
  have hCS := hLS.2.1
  have hℓ0 : 0 < ℓ := by linarith
  have hK0 := hK 0
  set A : ℝ := K 0 + KM with hA
  have hA0 : 0 < A := by linarith
  refine ⟨ℓ, hℓ, max 1 (max CS (CS * A * Real.exp 3)), le_max_left _ _, ?_⟩
  intro t₀ ht₀ t₁ ht₁ f hf hfb
  have ht0 : 0 < t₀ := by linarith
  set L : ℝ := max L₀ 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  have hLL : L₀ ≤ L := le_max_left _ _
  have hLt : 1 ≤ L * t₀ := by nlinarith
  refine cover dense_univ fun y _ => ?_
  by_cases hy : |y| < 2 * L * t₀ - 1
  · refine Eventually.of_forall fun z h1 h2 => ?_
    have h3 : |z.1| ≤ |z.1 - y| + |y| := by have := abs_add_le (z.1 - y) y; rwa [sub_add_cancel] at this
    linarith
  have hy' := not_lt.mp hy
  -- the datum near `y`
  have hconst : ∀ x : ℝ, |x - y| < (|y| - 1) / 2 ∨ |x - y| ≤ 1 ∧ 2 * L * t₀ ≤ |x| → F (x / t₀) = F (y / t₀) := by
    intro x hx
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy' hx
      obtain ⟨S, hS⟩ := hF.right
      have h1 : L * t₀ ≤ x := by
        rcases hx with hx | ⟨hx, hx2⟩
        · have := (abs_lt.mp hx).1; linarith
        · have h2 := (abs_le.mp hx).1
          have h3 : 0 ≤ x := by linarith
          rw [abs_of_nonneg h3] at hx2; linarith
      have h2 : L * t₀ ≤ y := by linarith
      rw [hS (x / t₀) (by rw [ge_iff_le, le_div_iff₀ ht0]; nlinarith), hS (y / t₀) (by rw [ge_iff_le, le_div_iff₀ ht0]; nlinarith)]
    · rw [abs_of_nonpos h0] at hy' hx
      obtain ⟨S, hS⟩ := hF.left
      have h1 : x ≤ -(L * t₀) := by
        rcases hx with hx | ⟨hx, hx2⟩
        · have := (abs_lt.mp hx).2; linarith
        · have h2 := (abs_le.mp hx).2
          have h3 : x ≤ 0 := by linarith
          rw [abs_of_nonpos h3] at hx2; linarith
      have h2 : y ≤ -(L * t₀) := by linarith
      rw [hS (x / t₀) (by rw [div_le_iff₀ ht0]; nlinarith), hS (y / t₀) (by rw [div_le_iff₀ ht0]; nlinarith)]
  set S := gasState (F (y / t₀)) with hSd
  have hSb : S.InBox m B := far_inbox hF (hbox _)
  have hFS : F (y / t₀) = S.gas := by
    have h1 : ∃ S' : State, F (y / t₀) = S'.gas := by
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at hy'
        obtain ⟨S', hS'⟩ := hF.right
        exact ⟨S', hS' _ (by rw [ge_iff_le, le_div_iff₀ ht0]; nlinarith)⟩
      · rw [abs_of_nonpos h0] at hy'
        obtain ⟨S', hS'⟩ := hF.left
        exact ⟨S', hS' _ (by rw [div_le_iff₀ ht0]; nlinarith)⟩
    obtain ⟨S', hS'⟩ := h1
    exact (far_gas hF hS').symm
  have hsol := homV_sol (homV_gas hp0 hm hB hSb) (a := 0) (b := t₁)
  have h0m : (0 : ℝ) ∈ Icc 0 t₁ := left_mem_Icc.mpr ht₁
  have h1m : t₁ ∈ Icc 0 t₁ := right_mem_Icc.mpr ht₁
  have hexp3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hini : PB p (A * Real.exp (-(|y| - 1) / 2 / ℓ)) (fun z => oe ℓ y z.1 * (f 0 z - S.gas z.2)) := by
    have h1 : PB p (K 0) (scF F t₀) := PB.of_slice (scF_meas hF.meas t₀) (Eventually.of_forall fun x => hFb (x / t₀))
    have h2 : PB p KM (fun z : Phase => S.gas z.2) := pb_vel.mpr (hKMb S hSb).vb
    filter_upwards [hf.init, h1, h2] with z k1 k2 k3
    have hT0 := tp_pos p z.2
    have he0 := Real.exp_pos (-(|y| - 1) / 2 / ℓ)
    have ho : 0 < oe ℓ y z.1 := Real.exp_pos _
    rw [k1, abs_mul, abs_of_pos ho]
    by_cases hx : |z.1 - y| < (|y| - 1) / 2
    · have e : scF F t₀ z - S.gas z.2 = 0 := by
        change F (z.1 / t₀) z.2 - S.gas z.2 = 0
        rw [hconst z.1 (Or.inl hx), hFS, sub_self]
      rw [e, abs_zero, mul_zero]; positivity
    · have k4 : oe ℓ y z.1 ≤ Real.exp (-(|y| - 1) / 2 / ℓ) := by
        unfold oe
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hℓ0.le)
        linarith [not_lt.mp hx]
      have k5 : |scF F t₀ z - S.gas z.2| ≤ A * ang z.2 ^ (-p) := by
        rw [hA, add_mul]; exact (abs_sub _ _).trans (add_le_add k2 k3)
      calc _ ≤ Real.exp (-(|y| - 1) / 2 / ℓ) * (A * ang z.2 ^ (-p)) := mul_le_mul k4 k5 (abs_nonneg _) he0.le
        _ = _ := by ring
  have hc := cmp hp hν hLS ht₁ hf hsol (fun t ht => (hfb t ht).mono (by linarith))
    (fun t _ => (pb_vel.mpr (hKMb S hSb).vb).mono (by linarith)) (fun t _ => Eventually.of_forall fun _ v => hνb S hSb v)
    (oe_ok hℓ y) hini t₁ h1m
  filter_upwards [hc] with z h1 h2 h3
  have hT0 := tp_pos p z.2
  have hS2 : (gasState (F (z.1 / t₀))).gas z.2 = S.gas z.2 := by rw [hconst z.1 (Or.inr ⟨h2, h3⟩)]
  rw [hS2]
  have ho : 0 < oe ℓ y z.1 := Real.exp_pos _
  rw [abs_mul, abs_of_pos ho, sub_zero] at h1
  have k1 : Real.exp (-1 : ℝ) ≤ oe ℓ y z.1 := by
    unfold oe
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_le_neg_iff, div_le_one hℓ0]; linarith
  have k2 : Real.exp (-1 : ℝ) * |f t₁ z - S.gas z.2| ≤ CS * Real.exp (CS * t₁) * (A * Real.exp (-(|y| - 1) / 2 / ℓ)) * ang z.2 ^ (-p) :=
    (mul_le_mul_of_nonneg_right k1 (abs_nonneg _)).trans h1
  have k3 : Real.exp (-(|y| - 1) / 2 / ℓ) ≤ Real.exp 1 * Real.exp (-|z.1| / (2 * ℓ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have l1 : |z.1| ≤ |y| + 1 := by have := abs_add_le (z.1 - y) y; rw [sub_add_cancel] at this; linarith
    have l2 : -(|y| - 1) / 2 / ℓ = (-|y| + 1) / (2 * ℓ) := by rw [div_div]; ring
    rw [l2, ← sub_le_iff_le_add, ← sub_div, div_le_one (by positivity)]; linarith
  set c := max 1 (max CS (CS * A * Real.exp 3)) with hcd
  have c1 : CS ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have c2 : CS * A * Real.exp 3 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have k4 : Real.exp (CS * t₁) ≤ Real.exp (c * t₁) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right c1 ht₁)
  have e1 : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp 1 * Real.exp 1 ≤ Real.exp 3 := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
  have p1 := Real.exp_pos 1
  have p2 := Real.exp_pos (CS * t₁)
  have p3 := Real.exp_pos (-|z.1| / (2 * ℓ))
  calc |f t₁ z - S.gas z.2| = Real.exp 1 * (Real.exp (-1 : ℝ) * |f t₁ z - S.gas z.2|) := by rw [← mul_assoc, e1, one_mul]
    _ ≤ Real.exp 1 * (CS * Real.exp (CS * t₁) * (A * (Real.exp 1 * Real.exp (-|z.1| / (2 * ℓ)))) * ang z.2 ^ (-p)) := by
      refine mul_le_mul_of_nonneg_left (k2.trans ?_) p1.le
      gcongr
    _ = (CS * A * (Real.exp 1 * Real.exp 1)) * Real.exp (CS * t₁) * Real.exp (-|z.1| / (2 * ℓ)) * ang z.2 ^ (-p) := by ring
    _ ≤ (CS * A * Real.exp 3) * Real.exp (c * t₁) * Real.exp (-|z.1| / (2 * ℓ)) * ang z.2 ^ (-p) := by gcongr
    _ ≤ _ := by gcongr

/-! ### The entropy at a point -/

lemma rel_sq {u M : ℝ} (hu : 0 ≤ u) (hM : 0 < M) : relDensity u M ≤ (u - M) ^ 2 / M := by
  unfold relDensity
  rcases hu.eq_or_lt with h | h
  · rw [← h]; simp; rw [sq, mul_div_assoc, div_self hM.ne', mul_one]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos h hM)
    have h2 := mul_le_mul_of_nonneg_left h1 hu
    have h3 : u * (u / M - 1) - u + M = (u - M) ^ 2 / M := by field_simp; ring
    linarith

lemma gas_log {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : ∃ c ≥ (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v,
    -Real.log (S.gas v) ≤ c + 5 / 8 * (‖v‖ ^ 2 / m) := by
  refine ⟨|Real.log m| + 3 / 2 * |Real.log (2 * Real.pi * B)| + 5 * B ^ 2 / (2 * m), by positivity, fun S hS v => ?_⟩
  have hb := state_box hS
  have hρ : 0 < S.ρ := by linarith [hb.1]
  have hθ : 0 < S.θ := by linarith [hb.2.2.2.1]
  have hpi := Real.pi_pos
  have e : Real.log (S.gas v) = Real.log S.ρ - 3 / 2 * Real.log (2 * Real.pi * S.θ) - ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by
    unfold State.gas; rw [mx_eq_exp hρ hθ, Real.log_exp]
  have h1 : Real.log m ≤ Real.log S.ρ := Real.log_le_log hm hb.1
  have h2 : Real.log (2 * Real.pi * S.θ) ≤ Real.log (2 * Real.pi * B) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hb.2.2.2.2 (by positivity))
  have h3 : ‖v - S.u • e1‖ ^ 2 ≤ 5 / 4 * ‖v‖ ^ 2 + 5 * B ^ 2 := by
    have k1 := norm_sub_le v (S.u • e1)
    have k2 := hb.2.2.1
    have k3 : ‖S.u • e1‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k2 2
    nlinarith [norm_nonneg (v - S.u • e1), norm_nonneg v, norm_nonneg (S.u • e1), sq_nonneg (‖v‖ - 4 * ‖S.u • e1‖)]
  have h4 : ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ (5 / 4 * ‖v‖ ^ 2 + 5 * B ^ 2) / (2 * m) :=
    div_le_div₀ (by positivity) h3 (by positivity) (by linarith [hb.2.2.2.1])
  have h5 : (5 / 4 * ‖v‖ ^ 2 + 5 * B ^ 2) / (2 * m) = 5 / 8 * (‖v‖ ^ 2 / m) + 5 * B ^ 2 / (2 * m) := by field_simp; ring
  rw [e]
  have h6 := neg_abs_le (Real.log m)
  have h7 := le_abs_self (Real.log (2 * Real.pi * B))
  linarith

lemma rel_lin {m B W : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hW : 1 ≤ W) : ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ v u, 0 ≤ u → u ≤ W →
    relDensity u (S.gas v) ≤ C * ang v ^ 2 * |u - S.gas v| := by
  obtain ⟨c, hc, h⟩ := gas_log hm hB
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
  have hm1' : 0 < 1 / m := by positivity
  refine ⟨1 + 2 * (Real.log W + c + 5 / 8 * (1 / m)), by linarith, fun S hS v u hu huW => ?_⟩
  set M := S.gas v with hM
  have hM0 : 0 < M := gas_pos hm hS v
  have hav := one_le_ang v
  have hav2 : 1 ≤ ang v ^ 2 := one_le_pow₀ hav
  have hm1 : 0 < 1 / m := by positivity
  set C := 1 + 2 * (Real.log W + c + 5 / 8 * (1 / m)) with hC
  have hC1 : 1 ≤ C := by linarith
  by_cases h1 : u ≤ 2 * M
  · have h2 : |u - M| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
    refine (rel_sq hu hM0).trans ?_
    rw [div_le_iff₀ hM0, ← sq_abs]
    have h3 : 1 ≤ C * ang v ^ 2 := by nlinarith
    calc |u - M| ^ 2 = |u - M| * |u - M| := sq _
      _ ≤ |u - M| * M := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ (C * ang v ^ 2) * (|u - M| * M) := le_mul_of_one_le_left (by positivity) h3
      _ = _ := by ring
  · have h1 := not_le.mp h1
    have hu0 : 0 < u := by linarith
    have h2 : |u - M| = u - M := abs_of_nonneg (by linarith)
    have h3 : Real.log (u / M) ≤ (Real.log W + c + 5 / 8 * (1 / m)) * ang v ^ 2 := by
      rw [Real.log_div hu0.ne' hM0.ne']
      have k1 := h S hS v
      have k2 : Real.log u ≤ Real.log W := Real.log_le_log hu0 huW
      have k3 : ‖v‖ ^ 2 / m ≤ 1 / m * ang v ^ 2 := by
        rw [ang_sq, div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right (by linarith) hm.le
      have k4 : Real.log W + c ≤ (Real.log W + c) * ang v ^ 2 := le_mul_of_one_le_right (by linarith) hav2
      have k5 : -Real.log M ≤ c + 5 / 8 * (1 / m * ang v ^ 2) := by linarith
      calc _ ≤ Real.log W + (c + 5 / 8 * (1 / m * ang v ^ 2)) := by linarith
        _ ≤ (Real.log W + c) * ang v ^ 2 + 5 / 8 * (1 / m * ang v ^ 2) := by linarith
        _ = _ := by ring
    unfold relDensity
    have h4 := mul_le_mul_of_nonneg_left h3 hu
    have h5 : u ≤ 2 * (u - M) := by linarith
    have h6 : 0 ≤ (Real.log W + c + 5 / 8 * (1 / m)) * ang v ^ 2 := by positivity
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    have h8 : 0 ≤ ang v ^ 2 * (u - M) := mul_nonneg (by positivity) (by linarith)
    rw [h2, hC]
    calc _ ≤ 2 * (u - M) * ((Real.log W + c + 5 / 8 * (1 / m)) * ang v ^ 2) := by linarith
      _ ≤ 2 * (u - M) * ((Real.log W + c + 5 / 8 * (1 / m)) * ang v ^ 2) + ang v ^ 2 * (u - M) := by linarith
      _ = _ := by ring

lemma rel_small {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ v u lg, 0 ≤ u → ‖v‖ ^ 2 ≤ m * lg →
    relDensity u (S.gas v) ≤ C * Real.exp (5 / 8 * lg) * (u - S.gas v) ^ 2 := by
  obtain ⟨c, hc, h⟩ := gas_log hm hB
  refine ⟨Real.exp c, Real.one_le_exp hc, fun S hS v u lg hu hv => ?_⟩
  have hM0 := gas_pos hm hS v
  refine (rel_sq hu hM0).trans ?_
  have h1 : (S.gas v)⁻¹ ≤ Real.exp c * Real.exp (5 / 8 * lg) := by
    rw [← Real.exp_add, ← Real.exp_log (inv_pos.mpr hM0), Real.log_inv]
    refine Real.exp_le_exp.mpr ((h S hS v).trans ?_)
    have : ‖v‖ ^ 2 / m ≤ lg := by rw [div_le_iff₀ hm]; linarith
    linarith
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

lemma exp_abs_le {c : ℝ} (hc : 0 < c) (x : ℝ) : Real.exp (-c * |x|) ≤ (1 + 2 / c ^ 2) * (1 + x ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hy : 0 ≤ c * |x| := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have h2 : Real.exp (-c * |x|) * Real.exp (c * |x|) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-c * |x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : c ^ 2 * x ^ 2 ≤ 2 * Real.exp (c * |x|) := by
    have : (c * |x|) ^ 2 = c ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  have h5 : Real.exp (-c * |x|) * (c ^ 2 * x ^ 2) ≤ 2 := by
    calc _ ≤ Real.exp (-c * |x|) * (2 * Real.exp (c * |x|)) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = 2 * (Real.exp (-c * |x|) * Real.exp (c * |x|)) := by ring
      _ = 2 := by rw [h2, mul_one]
  have h6 : Real.exp (-c * |x|) * x ^ 2 ≤ 2 / c ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

end GasFollowsEuler.LayerAux
