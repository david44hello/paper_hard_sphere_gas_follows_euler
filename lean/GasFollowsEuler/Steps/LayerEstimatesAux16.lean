-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux15

@[expose] public section

/-! # Tools for the initial layer, 16: iteration of the steps, and the solution up to the time `Λ log t₀` -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **The iteration of the steps**, with the numbers as hypotheses. -/
lemma iterate {p lam C₀ L₂ W ν C' ε₁ h T₁ W₀ : ℝ} {N : ℕ} (hp : 6 < p) (hC₀ : 1 ≤ C₀) (hC' : 1 ≤ C') (hL₂ : 0 ≤ L₂)
    (hlam : 0 < lam) (hh : 0 < h) (hT₁ : 0 ≤ T₁) (S : ℝ → State) (hSm : Measurable fun z : Phase => (S z.1).gas z.2)
    (hstep : ∀ (a : ℝ) (g₀ : Phase → ℝ) (ε b n e : ℝ), Measurable g₀ → (∀ z, 0 ≤ g₀ z) → PB p ε (fun z => g₀ z - (S z.1).gas z.2) →
      ε ≤ ε₁ → DB p 1 g₀ b → b ≤ ε₁ → DB p N g₀ n → PB p e (fun z => g₀ z - LMz g₀ z) → e ≤ ε₁ →
        ∃ f, StepOut p lam C₀ L₂ W ν C' N a h g₀ b n e f)
    {F₀ : Phase → ℝ} {f₁ : ℝ → Phase → ℝ} (hf₁ : IsSolution 1 p 0 (Icc 0 T₁) f₁ F₀) (hf₁b : ∀ t ∈ Icc 0 T₁, PB p W₀ (f₁ t))
    {b₀ n₀ e₀ m₀ β : ℝ} {J : ℕ} (hb₀ : DB p 1 (f₁ T₁) b₀) (hn₀ : DB p N (f₁ T₁) n₀)
    (he₀ : PB p e₀ (fun z => f₁ T₁ z - LMz (f₁ T₁) z)) (hm₀ : PB p m₀ (fun z => LMz (f₁ T₁) z - (S z.1).gas z.2))
    (hβ : ∀ j ≤ J, (2 * C₀) ^ j * b₀ ≤ β) (hβε : β ≤ ε₁)
    (hn : ∀ j ≤ J, C' * (Real.exp (L₂ * (j * h)) * (n₀ + j * (C' * β ^ N))) ≤ b₀)
    (hl : C₀ * Real.exp (-lam * h) ≤ Real.exp (-lam * h / 2)) (hsm : e₀ + m₀ + 2 * (J * (C' * β)) ≤ ε₁) :
    ∀ j : ℕ, j ≤ J → ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Icc 0 (T₁ + j * h)) f F₀ ∧
      (∀ t ∈ Icc 0 (T₁ + j * h), PB p (max W₀ W) (f t)) ∧ (∀ t ∈ Icc 0 T₁, f t = f₁ t) ∧
      (∀ i : ℕ, i < j → ∀ t ∈ Icc (T₁ + i * h) (T₁ + (i + 1) * h),
        PB p (C₀ * (Real.exp (-lam * (i * h) / 2) * e₀) + m₀ + (C₀ + 1) * ((J + 1) * (C' * β))) (fun z => f t z - (S z.1).gas z.2)) ∧
      DB p 1 (f (T₁ + j * h)) ((2 * C₀) ^ j * b₀) ∧
      DB p N (f (T₁ + j * h)) (Real.exp (L₂ * (j * h)) * (n₀ + j * (C' * β ^ N))) ∧
      PB p (Real.exp (-lam * (j * h) / 2) * e₀ + j * (C' * β)) (fun z => f (T₁ + j * h) z - LMz (f (T₁ + j * h)) z) ∧
      PB p (m₀ + j * (C' * β)) (fun z => LMz (f (T₁ + j * h)) z - (S z.1).gas z.2) := by
  have hb₀0 := hb₀.nonneg
  have hn₀0 := hn₀.nonneg
  have he₀0 := he₀.nonneg
  have hm₀0 := hm₀.nonneg
  have hC'0 : 0 < C' := by linarith
  have hC₀0 : 0 < C₀ := by linarith
  have hβ0 : 0 ≤ β := by have := hβ 0 (Nat.zero_le _); rw [pow_zero, one_mul] at this; linarith
  have hCβ : 0 ≤ C' * β := by positivity
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨f₁, ?_, ?_, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ?_, ?_, ?_, ?_⟩
    · simpa using hf₁
    · intro t ht
      refine (hf₁b t (by simpa using ht)).mono (le_max_left _ _)
    · simpa using hb₀
    · simpa using hn₀
    · simpa using he₀
    · simpa using hm₀
  | succ j ih =>
    intro hjJ
    obtain ⟨f, hf, hfb, hf1, hfi, h1, h2, h3, h4⟩ := ih (by omega)
    set tj : ℝ := T₁ + j * h with htj
    have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjJr : (j : ℝ) + 1 ≤ J := by exact_mod_cast hjJ
    have htj0 : 0 ≤ tj := by positivity
    have htjm : tj ∈ Icc 0 tj := right_mem_Icc.mpr htj0
    have hbj : (2 * C₀) ^ j * b₀ ≤ β := hβ j (by omega)
    have hej : Real.exp (-lam * (j * h) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ lam * (j * h) := by positivity
      linarith)
    have hej0 := Real.exp_pos (-lam * (j * h) / 2)
    have hee : Real.exp (-lam * (j * h) / 2) * e₀ ≤ e₀ := mul_le_of_le_one_left he₀0 hej
    have hjb : (j : ℝ) * (C' * β) ≤ J * (C' * β) := mul_le_mul_of_nonneg_right (by linarith) hCβ
    have hjb0 : 0 ≤ (j : ℝ) * (C' * β) := by positivity
    have hdist := (h3.add h4).congr (Eventually.of_forall fun z => by ring) (h := fun z => f tj z - (S z.1).gas z.2)
    obtain ⟨g, hg⟩ := hstep tj (f tj) _ _ _ _ (cur hf.meas tj) (hf.nonneg tj htjm) hdist (by linarith) h1 (by linarith) h2 h3
      (by linarith)
    have hT' : T₁ + ((j + 1 : ℕ) : ℝ) * h = tj + h := by rw [htj]; push_cast; ring
    rw [hT']
    have hgl := solution_glue hp htj0 (by linarith : tj ≤ tj + h) hf hg.sol
    have hend : ¬ (tj + h ≤ tj) := by linarith
    have hbjn : 0 ≤ (2 * C₀) ^ j * b₀ := by positivity
    have hβN : ((2 * C₀) ^ j * b₀) ^ N ≤ β ^ N := pow_le_pow_left₀ hbjn hbj N
    refine ⟨fun t => if t ≤ tj then f t else g t, hgl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      dsimp only
      split_ifs with h5
      · exact hfb t ⟨ht.1, h5⟩
      · exact (hg.bdd t ⟨(not_le.mp h5).le, ht.2⟩).mono (le_max_right _ _)
    · intro t ht
      have h5 : t ≤ tj := by have := ht.2; rw [htj]; nlinarith [mul_nonneg hjn hh.le]
      dsimp only
      rw [if_pos h5]; exact hf1 t ht
    · intro i hi t ht
      have hin : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      dsimp only
      split_ifs with h5
      · rcases Nat.lt_or_ge i j with h6 | h6
        · exact hfi i h6 t ht
        · -- `t = tj`
          have h7 : i = j := by omega
          subst h7
          have h8 : t = tj := le_antisymm h5 ht.1
          rw [h8]
          refine hdist.mono ?_
          have k1 : Real.exp (-lam * (i * h) / 2) * e₀ ≤ C₀ * (Real.exp (-lam * (i * h) / 2) * e₀) :=
            le_mul_of_one_le_left (by positivity) hC₀
          have k2 : 2 * (i * (C' * β)) ≤ (C₀ + 1) * ((J + 1) * (C' * β)) := by
            refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hCβ) hjb0 (by linarith)
          linarith
      · have h6 : i = j := by
          by_contra hne
          have h7 : i + 1 ≤ j := by omega
          have h8 : ((i : ℝ) + 1) * h ≤ j * h := mul_le_mul_of_nonneg_right (by exact_mod_cast h7) hh.le
          exact h5 (by rw [htj]; linarith [ht.2])
        subst h6
        have h7 : t ∈ Icc tj (tj + h) := ⟨ht.1, by have := ht.2; rw [htj]; linarith⟩
        refine (((hg.near t h7).add h4).congr (Eventually.of_forall fun z => by ring)).mono ?_
        have k1 : C' * ((2 * C₀) ^ i * b₀) ≤ C' * β := mul_le_mul_of_nonneg_left hbj hC'0.le
        have k2 : C₀ * (i * (C' * β)) ≤ C₀ * (J * (C' * β)) := mul_le_mul_of_nonneg_left hjb hC₀0.le
        have k3 : 0 ≤ C₀ * (C' * β) := by positivity
        have k4 : (C₀ + 1) * ((J + 1) * (C' * β)) = C₀ * (J * (C' * β)) + C₀ * (C' * β) + J * (C' * β) + C' * β := by ring
        rw [k4, mul_add]
        linarith
    · dsimp only
      rw [if_neg hend]
      refine hg.d1.mono ?_
      have k1 := hn j (by omega)
      have k2 : b₀ ≤ C₀ * ((2 * C₀) ^ j * b₀) := by
        have l1 : 1 ≤ C₀ * (2 * C₀) ^ j := by
          have : 1 ≤ (2 * C₀) ^ j := one_le_pow₀ (by linarith)
          nlinarith
        calc b₀ = 1 * b₀ := (one_mul _).symm
          _ ≤ C₀ * (2 * C₀) ^ j * b₀ := mul_le_mul_of_nonneg_right l1 hb₀0
          _ = _ := by ring
      calc _ ≤ C₀ * ((2 * C₀) ^ j * b₀) + C₀ * ((2 * C₀) ^ j * b₀) := by linarith
        _ = _ := by rw [pow_succ]; ring
    · dsimp only
      rw [if_neg hend]
      refine hg.dN.mono ?_
      have k1 : Real.exp (L₂ * h) * Real.exp (L₂ * (j * h)) = Real.exp (L₂ * (((j + 1 : ℕ) : ℝ) * h)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have k2 : 1 ≤ Real.exp (L₂ * (((j + 1 : ℕ) : ℝ) * h)) := Real.one_le_exp (by positivity)
      have k3 : C' * ((2 * C₀) ^ j * b₀) ^ N ≤ Real.exp (L₂ * (((j + 1 : ℕ) : ℝ) * h)) * (C' * β ^ N) :=
        (mul_le_mul_of_nonneg_left hβN hC'0.le).trans (le_mul_of_one_le_left (by positivity) k2)
      calc _ = Real.exp (L₂ * h) * Real.exp (L₂ * (j * h)) * (n₀ + j * (C' * β ^ N)) + C' * ((2 * C₀) ^ j * b₀) ^ N := by ring
        _ ≤ Real.exp (L₂ * (((j + 1 : ℕ) : ℝ) * h)) * (n₀ + j * (C' * β ^ N)) + Real.exp (L₂ * (((j + 1 : ℕ) : ℝ) * h)) * (C' * β ^ N) := by
          rw [k1]; linarith
        _ = _ := by push_cast; ring
    · dsimp only
      rw [if_neg hend]
      refine hg.dev.mono ?_
      have k1 : Real.exp (-lam * h / 2) * Real.exp (-lam * (j * h) / 2) = Real.exp (-lam * (((j + 1 : ℕ) : ℝ) * h) / 2) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have k2 : Real.exp (-lam * h / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hlam hh])
      have k3 : 0 ≤ Real.exp (-lam * (j * h) / 2) * e₀ + j * (C' * β) := by positivity
      have k4 := mul_le_mul_of_nonneg_right hl k3
      have k5 : C' * ((2 * C₀) ^ j * b₀) ≤ C' * β := mul_le_mul_of_nonneg_left hbj hC'0.le
      have k6 : Real.exp (-lam * h / 2) * (j * (C' * β)) ≤ j * (C' * β) := mul_le_of_le_one_left hjb0 k2
      calc _ ≤ Real.exp (-lam * h / 2) * (Real.exp (-lam * (j * h) / 2) * e₀ + j * (C' * β)) + C' * β := add_le_add k4 k5
        _ = (Real.exp (-lam * h / 2) * Real.exp (-lam * (j * h) / 2)) * e₀ + Real.exp (-lam * h / 2) * (j * (C' * β)) + C' * β := by ring
        _ ≤ Real.exp (-lam * (((j + 1 : ℕ) : ℝ) * h) / 2) * e₀ + j * (C' * β) + C' * β := by rw [k1]; linarith
        _ = _ := by push_cast; ring
    · dsimp only
      rw [if_neg hend]
      refine ((hg.drift.add h4).congr (Eventually.of_forall fun z => by ring)).mono ?_
      have k5 : C' * ((2 * C₀) ^ j * b₀) ≤ C' * β := mul_le_mul_of_nonneg_left hbj hC'0.le
      push_cast; linarith

end GasFollowsEuler.LayerAux
