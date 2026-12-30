-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux16

@[expose] public section

/-! # Tools for the initial layer, 17: the solution up to the time `Λ log t₀` -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma lim_log {r : ℝ} (hr : 0 < r) : Tendsto (fun x : ℝ => (1 + Real.log x) * x ^ (-r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-r)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hr
  have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ r) atTop (𝓝 0) := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le]; ring

lemma ev_log {r K c : ℝ} (hr : 0 < r) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, K * ((1 + Real.log x) * x ^ (-r)) ≤ c := by
  have h := (lim_log hr).const_mul K
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hc)).mono fun x hx => hx.le

lemma find_step {T₁ h t : ℝ} {J : ℕ} (hh : 0 < h) (hJ : 1 ≤ J) (h1 : T₁ ≤ t) (h2 : t ≤ T₁ + J * h) :
    ∃ i : ℕ, i < J ∧ t ∈ Icc (T₁ + i * h) (T₁ + (i + 1) * h) := by
  set n := ⌊(t - T₁) / h⌋₊ with hn
  have h0 : 0 ≤ (t - T₁) / h := div_nonneg (by linarith) hh.le
  have h3 : (n : ℝ) ≤ (t - T₁) / h := Nat.floor_le h0
  have h4 : (t - T₁) / h < n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh] at h3
  rw [div_lt_iff₀ hh] at h4
  by_cases hnJ : n < J
  · exact ⟨n, hnJ, by linarith, by linarith⟩
  · have h5 : (J : ℝ) ≤ n := by exact_mod_cast not_lt.mp hnJ
    refine ⟨J - 1, by omega, ?_⟩
    have h6 : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ]; simp
    rw [h6]
    have h7 : (J : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right h5 hh.le
    constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
/-- **Steps 1, 2 and 3**: up to the time `Λ log t₀` the gas follows at each point the homogeneous solution, and in the second half
of this time interval it is near the Maxwellian of the datum. -/
theorem layer1 (H : CitedInputs) (HR : HomogeneousInputs) {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F)
    {φ : ℝ → ℝ → Vec3 → ℝ}
    (hφ : ∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) (Λ₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ Λ ≥ (1 : ℝ), Λ₀ ≤ Λ ∧ ∃ C ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ ts ≥ (2 : ℝ), ∀ t₀ ≥ ts, ∃ f : ℝ → Phase → ℝ,
      IsSolution 1 p 0 (Icc 0 (Λ * Real.log t₀)) f (scF F t₀) ∧
      (∀ t ∈ Icc 0 (Λ * Real.log t₀), PB p C (f t)) ∧
      (PhiM φ → ∀ t ∈ Icc 0 (Λ * Real.log t₀), PB p ε (fun z => f t z - φ t (z.1 / t₀) z.2)) ∧
      ∀ t ∈ Icc (Λ * Real.log t₀ / 2) (Λ * Real.log t₀),
        PB p (t₀ ^ (-1 + κ)) (fun z => f t z - (gasState (F (z.1 / t₀))).gas z.2) := by
  obtain ⟨m, B, hm, hm1, hB, hbox⟩ := far_box hp hF
  obtain ⟨W₀, hW₀, Cr, hCr, lam₁, hlam₁, hdec, hstart⟩ := start H HR hp hF hφ
  obtain ⟨lam, hlam, C₀, hC₀, L₂, hL₂, W, hW, ν, hν, hone⟩ := onestep H HR hp hm hm1 hB
  have hlam0 := hlam.1
  have hlg0 : 0 < Real.log (2 * C₀) := Real.log_pos (by linarith)
  -- the numbers
  set Λ : ℝ := max (max 1 Λ₀) (8 / lam) with hΛ
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans (le_max_left _ _)
  have hΛ0 : 0 < Λ := by linarith
  have hΛlam : 8 ≤ lam * Λ := by
    have : 8 / lam ≤ Λ := le_max_right _ _
    rw [div_le_iff₀ hlam0] at this; linarith
  set T : ℝ := max 1 (max (2 * Real.log C₀ / lam) (2 * Λ * Real.log (2 * C₀) / κ)) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hTl : 2 * Real.log C₀ ≤ lam * T := by
    have : 2 * Real.log C₀ / lam ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hlam0] at this; linarith
  have hTκ : 2 * Λ * Real.log (2 * C₀) ≤ κ * T := by
    have : 2 * Λ * Real.log (2 * C₀) / κ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hκ] at this; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (max 3 (2 * (L₂ * Λ + 4)))
  have hN3 : 3 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hNb : L₂ * Λ + 4 ≤ (N : ℝ) / 2 := by have := (le_max_right _ _).trans hN; linarith
  obtain ⟨ε₁, hε₁, C', hC', hst⟩ := hone T hT1 N hN3
  have hC'0 : 0 < C' := by linarith
  have hC₀0 : 0 < C₀ := by linarith
  refine ⟨Λ, hΛ1, (le_max_right _ _).trans (le_max_left _ _), max W₀ W, hW₀.trans (le_max_left _ _), ?_⟩
  intro ε hε
  set δ : ℝ := min (ε₁ / 4) (ε / (4 * (C₀ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨T₁, hT₁, hT₁δ⟩ : ∃ T₁ ≥ (0 : ℝ), Cr * Real.exp (-lam₁ * T₁) ≤ δ := by
    have h1 : Tendsto (fun s : ℝ => Cr * Real.exp (-lam₁ * s)) atTop (𝓝 (Cr * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul Cr
      exact tendsto_id.const_mul_atTop_of_neg (by linarith [hlam₁.1])
    rw [mul_zero] at h1
    obtain ⟨s, hs⟩ := ((h1.eventually (gt_mem_nhds hδ0)).and (eventually_ge_atTop 0)).exists
    exact ⟨s, hs.2, hs.1.le⟩
  set e₁ : ℝ := Cr * Real.exp (-lam₁ * T₁) with he₁
  have he₁0 : 0 < e₁ := by have := Real.exp_pos (-lam₁ * T₁); positivity
  obtain ⟨ts, hts, C₁, hC₁, hs1⟩ := hstart T₁ hT₁ N (by omega)
  have hC₁0 : 0 < C₁ := by linarith
  -- the constants for the smallness
  set K₁ : ℝ := (C₀ + 2) * C₁ + (C₀ + 1) * (Λ + 1) * (C' * C₁) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set K₃ : ℝ := Real.exp (lam * (T₁ + 2 * T) / 2) with hK₃
  have hK₃0 : 0 < K₃ := Real.exp_pos _
  set K₄ : ℝ := C₀ * (K₃ * (C₁ + e₁)) + K₁ with hK₄
  have hκ2 : 0 < 1 - κ / 2 := by linarith
  have hev : ∀ᶠ t₀ : ℝ in atTop, 2 ≤ t₀ ∧ ts ≤ t₀ ∧ 2 * (T₁ + 2 * T) + 1 ≤ Λ * Real.log t₀ ∧
      (2 * K₁) * ((1 + Real.log t₀) * t₀ ^ (-(1 - κ / 2))) ≤ min (ε₁ / 2) (ε / 2) ∧
      K₄ * ((1 + Real.log t₀) * t₀ ^ (-(κ / 2))) ≤ 1 ∧
      (C' * (C₁ + Λ * (C' * C₁ ^ N)) / C₁) * ((1 + Real.log t₀) * t₀ ^ (-(3 : ℝ))) ≤ 1 := by
    have h1 : Tendsto (fun x : ℝ => Λ * Real.log x) atTop atTop := Real.tendsto_log_atTop.const_mul_atTop hΛ0
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ts, h1.eventually (eventually_ge_atTop (2 * (T₁ + 2 * T) + 1)),
      ev_log (K := 2 * K₁) hκ2 (lt_min (by positivity) (by positivity) : 0 < min (ε₁ / 2) (ε / 2)),
      ev_log (K := K₄) (by positivity : 0 < κ / 2) one_pos,
      ev_log (K := C' * (C₁ + Λ * (C' * C₁ ^ N)) / C₁) (by norm_num : (0 : ℝ) < 3) one_pos] with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨ts', hts'⟩ := eventually_atTop.mp hev
  refine ⟨max 2 ts', le_max_left _ _, ?_⟩
  intro t₀ ht₀
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hts' t₀ ((le_max_right _ _).trans ht₀)
  have ht₀0 : 0 < t₀ := by linarith
  have ht₀1 : 1 ≤ t₀ := by linarith
  set lg := Real.log t₀ with hlg
  have hlg0' : 0 ≤ lg := Real.log_nonneg ht₀1
  set t1 : ℝ := Λ * lg with ht1
  have ht10 : 0 ≤ t1 := by positivity
  have hexplg : ∀ c : ℝ, Real.exp (c * lg) = t₀ ^ c := fun c => by
    rw [Real.rpow_def_of_pos ht₀0, mul_comm]
  set σ : ℝ := (1 + lg) * t₀ ^ (-(1 - κ / 2)) with hσ
  have hpw0 : 0 < t₀ ^ (-(1 - κ / 2)) := Real.rpow_pos_of_pos ht₀0 _
  have hσ0 : 0 < σ := by positivity
  have hpwσ : t₀ ^ (-(1 - κ / 2)) ≤ σ := le_mul_of_one_le_left hpw0.le (by linarith)
  have hinv : 1 / t₀ ≤ t₀ ^ (-(1 - κ / 2)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht₀1 (by linarith)
  have hinv0 : 0 < 1 / t₀ := by positivity
  -- the steps
  have hx1 : 1 ≤ (t1 - T₁) / T := by rw [le_div_iff₀ hT0]; linarith
  set J : ℕ := ⌊(t1 - T₁) / T⌋₊ with hJ
  have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx1).ne'
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJle : (J : ℝ) ≤ (t1 - T₁) / T := Nat.floor_le (by linarith)
  have hJlt : (t1 - T₁) / T < J + 1 := Nat.lt_floor_add_one _
  set h : ℝ := (t1 - T₁) / J with hh
  have hJh : (J : ℝ) * h = t1 - T₁ := by rw [hh]; field_simp
  have hTh : T ≤ h := by
    rw [hh, le_div_iff₀ hJ0]; rw [le_div_iff₀ hT0] at hJle; linarith
  have hhT : h ≤ 2 * T := by
    rw [hh, div_le_iff₀ hJ0]; rw [div_lt_iff₀ hT0] at hJlt; nlinarith
  have hh0 : 0 < h := by linarith
  have hJT : (J : ℝ) * T ≤ t1 := by rw [le_div_iff₀ hT0] at hJle; linarith
  have hJt1 : (J : ℝ) ≤ t1 := by nlinarith
  obtain ⟨f₁, hf₁⟩ := hs1 t₀ c2
  set S : ℝ → State := fun x => gasState (F (x / t₀)) with hS
  have hSb : ∀ x, (S x).InBox m B := fun x => far_inbox hF (hbox _)
  have hSm : Measurable fun z : Phase => (S z.1).gas z.2 := by
    have e : (fun z : Phase => (S z.1).gas z.2) = LMz (scF F t₀) := by ext z; rw [hS]; dsimp only; rw [far_state hF]; rfl
    rw [e]; exact LMz_meas (scF_meas hF.meas t₀)
  set β : ℝ := C₁ * t₀ ^ (-(1 - κ / 2)) with hβ
  have hβ0 : 0 < β := by positivity
  have hCβσ : (J + 1) * (C' * β) ≤ (Λ + 1) * (C' * C₁) * σ := by
    have k1 : (J : ℝ) + 1 ≤ (Λ + 1) * (1 + lg) := by rw [ht1] at hJt1; nlinarith
    calc _ ≤ (Λ + 1) * (1 + lg) * (C' * β) := mul_le_mul_of_nonneg_right k1 (by positivity)
      _ = _ := by rw [hβ, hσ]; ring
  have hinvσ : C₁ * (1 / t₀) ≤ C₁ * σ := mul_le_mul_of_nonneg_left (hinv.trans hpwσ) hC₁0.le
  have hK₁σ : (C₀ + 2) * (C₁ * (1 / t₀)) + (C₀ + 1) * ((J + 1) * (C' * β)) ≤ K₁ * σ := by
    have k1 := mul_le_mul_of_nonneg_left hinvσ (by linarith : 0 ≤ C₀ + 2)
    have k2 := mul_le_mul_of_nonneg_left hCβσ (by linarith : 0 ≤ C₀ + 1)
    calc _ ≤ _ := add_le_add k1 k2
      _ = _ := by rw [hK₁]; ring
  have hs1' : 2 * (K₁ * σ) ≤ ε₁ / 2 := by have := c4.trans (min_le_left _ _); linarith
  have hs2' : 2 * (K₁ * σ) ≤ ε / 2 := by have := c4.trans (min_le_right _ _); linarith
  have hJCβ0 : 0 ≤ (J + 1) * (C' * β) := by positivity
  have hinvC0 : 0 ≤ C₁ * (1 / t₀) := by positivity
  have hit := iterate (J := J) (β := β) (W₀ := W₀) (ε₁ := ε₁) hp hC₀ hC' (by linarith) hlam0 hh0 hT₁ S hSm
    (fun a g₀ ε b n e hg h0 h1 h2 h3 h4 h5 h6 h7 => hst a h hTh hhT S g₀ ε b n e hSb hg h0 h1 h2 h3 h4 h5 h6 h7)
    hf₁.sol hf₁.bdd hf₁.d1 hf₁.dN hf₁.dev hf₁.drift ?_ ?_ ?_ ?_ ?_ J le_rfl
  rotate_left
  · -- the growth of the first differences
    intro j hj
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
    have k1 : (2 * C₀) ^ j ≤ t₀ ^ (κ / 2) := by
      rw [← hexplg, ← Real.exp_log (by positivity : 0 < (2 * C₀) ^ j), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have l1 : (j : ℝ) * T ≤ t1 := (mul_le_mul_of_nonneg_right hjJ hT0.le).trans hJT
      have l2 : (j : ℝ) * Real.log (2 * C₀) * (2 * T) ≤ κ / 2 * lg * (2 * T) := by
        calc _ = 2 * (j * T) * Real.log (2 * C₀) := by ring
          _ ≤ 2 * t1 * Real.log (2 * C₀) := by gcongr
          _ = (2 * Λ * Real.log (2 * C₀)) * lg := by rw [ht1]; ring
          _ ≤ (κ * T) * lg := mul_le_mul_of_nonneg_right hTκ hlg0'
          _ = _ := by ring
      exact le_of_mul_le_mul_right l2 (by positivity)
    calc _ ≤ t₀ ^ (κ / 2) * (C₁ * (1 / t₀)) := mul_le_mul_of_nonneg_right k1 hinvC0
      _ = C₁ * (t₀ ^ (κ / 2) * t₀ ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = β := by rw [← Real.rpow_add ht₀0, hβ]; congr 2; ring
  · -- `β ≤ ε₁`
    have k1 : β ≤ K₁ * σ := by
      have l1 : β ≤ C₁ * σ := mul_le_mul_of_nonneg_left hpwσ hC₁0.le
      have l2 : C₁ ≤ K₁ := by
        have : 0 ≤ (C₀ + 1) * (Λ + 1) * (C' * C₁) := by positivity
        rw [hK₁]; nlinarith
      exact l1.trans (mul_le_mul_of_nonneg_right l2 hσ0.le)
    linarith
  · -- the high differences
    intro j hj
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have k1 : Real.exp (L₂ * (j * h)) ≤ t₀ ^ (L₂ * Λ) := by
      rw [← hexplg]
      refine Real.exp_le_exp.mpr ?_
      have l1 : (j : ℝ) * h ≤ t1 := (mul_le_mul_of_nonneg_right hjJ hh0.le).trans (by rw [hJh]; linarith)
      calc _ ≤ L₂ * t1 := mul_le_mul_of_nonneg_left l1 (by linarith)
        _ = _ := by rw [ht1]; ring
    have k2 : (1 / t₀) ^ N ≤ t₀ ^ (-((N : ℝ) / 2)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht₀0.le]
      exact Real.rpow_le_rpow_of_exponent_le ht₀1 (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                                                      linarith)
    have k3 : β ^ N ≤ C₁ ^ N * t₀ ^ (-((N : ℝ) / 2)) := by
      rw [hβ, mul_pow, ← Real.rpow_natCast (t₀ ^ (-(1 - κ / 2))), ← Real.rpow_mul ht₀0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₀1 ?_) (by positivity)
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    set P := t₀ ^ (-((N : ℝ) / 2)) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos ht₀0 _
    have k4 : C₁ * (1 / t₀) ^ N + j * (C' * β ^ N) ≤ (C₁ + Λ * (C' * C₁ ^ N)) * (1 + lg) * P := by
      have l1 : (j : ℝ) * (C' * β ^ N) ≤ t1 * (C' * (C₁ ^ N * P)) :=
        mul_le_mul (hjJ.trans hJt1) (mul_le_mul_of_nonneg_left k3 hC'0.le) (by positivity) ht10
      have l2 : C₁ * (1 / t₀) ^ N ≤ C₁ * P := mul_le_mul_of_nonneg_left k2 hC₁0.le
      have l3 : 0 ≤ C₁ * lg * P := by positivity
      have l4 : 0 ≤ Λ * (C' * C₁ ^ N) * P := by positivity
      calc _ ≤ C₁ * P + t1 * (C' * (C₁ ^ N * P)) := add_le_add l2 l1
        _ ≤ C₁ * P + t1 * (C' * (C₁ ^ N * P)) + C₁ * lg * P + Λ * (C' * C₁ ^ N) * P := by linarith
        _ = _ := by rw [ht1]; ring
    have k5 : t₀ ^ (L₂ * Λ) * P ≤ t₀ ^ (-(3 : ℝ)) * (1 / t₀) := by
      rw [hP, ← Real.rpow_add ht₀0, one_div, ← Real.rpow_neg_one, ← Real.rpow_add ht₀0]
      exact Real.rpow_le_rpow_of_exponent_le ht₀1 (by linarith)
    have hR0 : 0 ≤ C₁ * (1 / t₀) ^ N + j * (C' * β ^ N) := by positivity
    have hA0 : 0 < C₁ + Λ * (C' * C₁ ^ N) := by positivity
    calc _ ≤ C' * (t₀ ^ (L₂ * Λ) * ((C₁ + Λ * (C' * C₁ ^ N)) * (1 + lg) * P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul k1 k4 hR0 (by positivity)) hC'0.le
      _ = C' * (C₁ + Λ * (C' * C₁ ^ N)) * (1 + lg) * (t₀ ^ (L₂ * Λ) * P) := by ring
      _ ≤ C' * (C₁ + Λ * (C' * C₁ ^ N)) * (1 + lg) * (t₀ ^ (-(3 : ℝ)) * (1 / t₀)) :=
          mul_le_mul_of_nonneg_left k5 (by positivity)
      _ = (C' * (C₁ + Λ * (C' * C₁ ^ N)) / C₁ * ((1 + lg) * t₀ ^ (-(3 : ℝ)))) * (C₁ * (1 / t₀)) := by field_simp
      _ ≤ 1 * (C₁ * (1 / t₀)) := mul_le_mul_of_nonneg_right c6 hinvC0
      _ = _ := one_mul _
  · -- the decay
    have k1 : C₀ ≤ Real.exp (lam * h / 2) := by
      rw [← Real.exp_log hC₀0]
      refine Real.exp_le_exp.mpr ?_
      have : lam * T ≤ lam * h := mul_le_mul_of_nonneg_left hTh hlam0.le
      linarith
    calc _ ≤ Real.exp (lam * h / 2) * Real.exp (-lam * h) := mul_le_mul_of_nonneg_right k1 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · -- the smallness
    have k1 : e₁ ≤ ε₁ / 4 := hT₁δ.trans (min_le_left _ _)
    have k2 : (J : ℝ) * (C' * β) ≤ (J + 1) * (C' * β) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k3 : 2 * (C₁ * (1 / t₀)) + 2 * ((J + 1) * (C' * β)) ≤ 2 * (K₁ * σ) := by
      have l1 : C₁ * (1 / t₀) ≤ (C₀ + 2) * (C₁ * (1 / t₀)) := le_mul_of_one_le_left hinvC0 (by linarith)
      have l2 : (J + 1) * (C' * β) ≤ (C₀ + 1) * ((J + 1) * (C' * β)) := le_mul_of_one_le_left hJCβ0 (by linarith)
      linarith
    linarith
  -- the conclusion
  obtain ⟨f, hf, hfb, hf1, hfi, _⟩ := hit
  have hend : T₁ + J * h = t1 := by rw [hJh]; ring
  rw [hend] at hf hfb
  have hT₁t1 : T₁ ≤ t1 := by linarith
  refine ⟨f, hf, hfb, ?_, ?_⟩
  · intro hφm t ht
    have hφzm : ∀ t, Measurable (fun z : Phase => φ t (z.1 / t₀) z.2) := fun t =>
      hφm.comp ((measurable_const.prodMk (measurable_fst.div_const t₀)).prodMk measurable_snd)
    rcases le_total t T₁ with h1 | h1
    · rw [hf1 t ⟨ht.1, h1⟩]
      refine (hf₁.near hφm t ⟨ht.1, h1⟩).mono ?_
      have l1 : C₁ * (1 / t₀) ≤ (C₀ + 2) * (C₁ * (1 / t₀)) := le_mul_of_one_le_left hinvC0 (by linarith)
      have l2 : 0 ≤ (C₀ + 1) * ((J + 1) * (C' * β)) := by positivity
      linarith
    · obtain ⟨i, hi, hti⟩ := find_step hh0 hJ1 h1 (by rw [hend]; exact ht.2)
      have h2 := hfi i hi t hti
      have h3 : PB p (Cr * Real.exp (-lam₁ * t)) (fun z : Phase => φ t (z.1 / t₀) z.2 - (S z.1).gas z.2) :=
        PB.of_slice ((hφzm t).sub hSm) (Eventually.of_forall fun x => hdec (x / t₀) t ht.1)
      refine ((h2.sub h3).congr (Eventually.of_forall fun z => by ring)).mono ?_
      have k1 : Cr * Real.exp (-lam₁ * t) ≤ e₁ := by
        rw [he₁]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
        nlinarith [hlam₁.1]
      have k2 : Real.exp (-lam * (i * h) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 ≤ lam * (i * h) := by positivity
        linarith)
      have k3 : C₀ * (Real.exp (-lam * (i * h) / 2) * (C₁ * (1 / t₀) + e₁)) ≤ C₀ * (C₁ * (1 / t₀) + e₁) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) k2) hC₀0.le
      have k4 : (C₀ + 1) * e₁ ≤ ε / 4 := by
        have l1 : e₁ ≤ ε / (4 * (C₀ + 1)) := hT₁δ.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at l1; linarith
      have k5 : 0 ≤ K₁ * σ := by positivity
      have k6 : C₀ * (C₁ * (1 / t₀)) + C₁ * (1 / t₀) + (C₀ + 1) * ((J + 1) * (C' * β)) ≤ K₁ * σ := by linarith
      linarith
  · intro t ht
    have h1 : T₁ ≤ t := by have := ht.1; linarith
    obtain ⟨i, hi, hti⟩ := find_step hh0 hJ1 h1 (by rw [hend]; exact ht.2)
    refine (hfi i hi t hti).mono ?_
    have k1 : t1 / 2 - (T₁ + 2 * T) ≤ i * h := by
      have := hti.2; have := ht.1; linarith
    have k2 : Real.exp (-lam * (i * h) / 2) ≤ K₃ * t₀ ^ (-(2 : ℝ)) := by
      rw [hK₃, ← hexplg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have l1 := mul_le_mul_of_nonneg_left k1 hlam0.le
      have l2 : 8 * lg ≤ lam * Λ * lg := mul_le_mul_of_nonneg_right hΛlam hlg0'
      rw [ht1] at l1
      linarith
    have k3 : t₀ ^ (-(2 : ℝ)) ≤ t₀ ^ (-(1 - κ / 2)) := Real.rpow_le_rpow_of_exponent_le ht₀1 (by linarith)
    have k4 : 1 / t₀ ≤ 1 := by rw [div_le_one ht₀0]; exact ht₀1
    have k5 : C₀ * (Real.exp (-lam * (i * h) / 2) * (C₁ * (1 / t₀) + e₁)) ≤ C₀ * (K₃ * (C₁ + e₁)) * σ := by
      have l1 : Real.exp (-lam * (i * h) / 2) ≤ K₃ * σ := k2.trans (mul_le_mul_of_nonneg_left (k3.trans hpwσ) hK₃0.le)
      have l2 : C₁ * (1 / t₀) + e₁ ≤ C₁ + e₁ := by
        have := mul_le_mul_of_nonneg_left k4 hC₁0.le; linarith
      calc _ ≤ C₀ * (K₃ * σ * (C₁ + e₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul l1 l2 (by positivity) (by positivity)) hC₀0.le
        _ = _ := by ring
    have k6 : C₁ * (1 / t₀) ≤ (C₀ + 2) * (C₁ * (1 / t₀)) := le_mul_of_one_le_left hinvC0 (by linarith)
    have k7 : K₄ * σ ≤ t₀ ^ (-1 + κ) := by
      have e : K₄ * σ = (K₄ * ((1 + lg) * t₀ ^ (-(κ / 2)))) * t₀ ^ (-1 + κ) := by
        have e1 : t₀ ^ (-(1 - κ / 2)) = t₀ ^ (-(κ / 2)) * t₀ ^ (-1 + κ) := by rw [← Real.rpow_add ht₀0]; congr 1; ring
        rw [hσ, e1]; ring
      rw [e]
      exact mul_le_of_le_one_left (Real.rpow_pos_of_pos ht₀0 _).le c5
    have k8 : K₄ * σ = C₀ * (K₃ * (C₁ + e₁)) * σ + K₁ * σ := by rw [hK₄]; ring
    linarith

end GasFollowsEuler.LayerAux
