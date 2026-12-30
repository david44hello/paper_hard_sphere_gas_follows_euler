-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux6

@[expose] public section

/-! # Tools for the initial layer, 7: interpolation between the differences (Landau and Kolmogorov) -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The best bound for the differences of the order `k`. -/
noncomputable def Dn (p : ℝ) (k : ℕ) (g : Phase → ℝ) : ℝ := sInf {B | DB p k g B}

lemma Dn_le {p B : ℝ} {k : ℕ} {g : Phase → ℝ} (h : DB p k g B) : Dn p k g ≤ B :=
  csInf_le ⟨0, fun _ hB => DB.nonneg hB⟩ h

lemma Dn_nonneg (p : ℝ) (k : ℕ) (g : Phase → ℝ) : 0 ≤ Dn p k g := Real.sInf_nonneg fun _ hB => DB.nonneg hB

lemma Dn_spec {p B : ℝ} {k : ℕ} {g : Phase → ℝ} (h : DB p k g B) : DB p k g (Dn p k g) := by
  intro rs h1 h2
  have hne : {B | DB p k g B}.Nonempty := ⟨B, h⟩
  have h3 : ∀ n : ℕ, ∃ B', DB p k g B' ∧ B' < Dn p k g + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨B', hB', hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf {B | DB p k g B})
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨B', hB', hlt⟩
  choose B' hB' hlt using h3
  have h4 : ∀ᵐ z : Phase, ∀ n : ℕ, |dl rs g z| ≤ B' n * ang z.2 ^ (-p) := ae_all_iff.mpr fun n => hB' n rs h1 h2
  filter_upwards [h4] with z hz
  have h5 : Tendsto (fun n : ℕ => (Dn p k g + 1 / ((n : ℝ) + 1)) * ang z.2 ^ (-p)) atTop
      (𝓝 ((Dn p k g + 0) * ang z.2 ^ (-p))) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).mul_const _
  rw [add_zero] at h5
  exact ge_of_tendsto' h5 fun n => (hz n).trans (mul_le_mul_of_nonneg_right (hlt n).le (tp_pos p z.2).le)

lemma tel1 {p B r : ℝ} {w : Phase → ℝ} (h : PB p B (df r w)) (n : ℕ) :
    PB p (n * B) (fun z => tr (n * r) w z - w z) := by
  induction n with
  | zero =>
    refine Eventually.of_forall fun z => ?_
    simp [tr]
  | succ n ih =>
    refine (((h.tr (n * r)).add ih).congr (Eventually.of_forall fun z => ?_)).mono (by push_cast; linarith)
    unfold tr df
    dsimp only
    have e : z.1 + (n : ℝ) * r + r = z.1 + ((n + 1 : ℕ) : ℝ) * r := by push_cast; ring
    rw [e]; ring

lemma tel2 {p B r : ℝ} {w : Phase → ℝ} (h : PB p B (df r (df r w))) (n : ℕ) :
    PB p ((n : ℝ) ^ 2 * B) (fun z => tr (n * r) w z - w z - n * df r w z) := by
  have hB := h.nonneg
  induction n with
  | zero =>
    refine Eventually.of_forall fun z => ?_
    simp [tr]
  | succ n ih =>
    refine (((tel1 h n).add ih).congr (Eventually.of_forall fun z => ?_)).mono ?_
    · unfold tr df
      dsimp only
      have e : z.1 + (n : ℝ) * r + r = z.1 + ((n + 1 : ℕ) : ℝ) * r := by push_cast; ring
      rw [e]; push_cast; ring
    · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hB]

lemma interp1 {p W : ℝ} {g : Phase → ℝ} (hg : PB p W g) (m n : ℕ) (hn : 1 ≤ n) :
    Dn p (m + 1) g ≤ 2 / n * Dn p m g + n * Dn p (m + 2) g := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := Dn_spec (DB.of_zero hg m)
  have hC := Dn_spec (DB.of_zero hg (m + 2))
  refine Dn_le fun rs h1 h2 => ?_
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one h1
  have hr : r ∈ Icc (0 : ℝ) 1 := h2 r List.mem_cons_self
  have h3 : rs.length = m := by simpa using h1
  have h4 : ∀ s ∈ rs, s ∈ Icc (0 : ℝ) 1 := fun s hs => h2 s (List.mem_cons_of_mem _ hs)
  have k1 := hA rs h3 h4
  have k2 : PB p (Dn p (m + 2) g) (df r (df r (dl rs g))) := by
    have := hC (r :: r :: rs) (by simp [h3]) (fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hr
      · exact h2 s hs)
    have e : dl (r :: r :: rs) g = df r (df r (dl rs g)) := by
      change dl rs (df r (df r g)) = _
      rw [dl_df, dl_df]
    rwa [e] at this
  have e : dl (r :: rs) g = df r (dl rs g) := by change dl rs (df r g) = _; rw [dl_df]
  rw [e]
  have k3 := ((k1.tr (n * r)).sub k1).sub (tel2 k2 n)
  refine ((k3.smul (n : ℝ)⁻¹).congr (Eventually.of_forall fun z => ?_)).mono (le_of_eq ?_)
  · dsimp only; field_simp; ring
  · rw [abs_of_pos (by positivity)]; field_simp; ring

/-- `D_{m+1}² ≤ 25 D_m D_{m+2}`. -/
lemma interp2 {p W : ℝ} {g : Phase → ℝ} (hg : PB p W g) (m : ℕ) :
    Dn p (m + 1) g ^ 2 ≤ 25 * Dn p m g * Dn p (m + 2) g := by
  set x := Dn p (m + 1) g
  set y := Dn p m g
  set z := Dn p (m + 2) g
  have hx : 0 ≤ x := Dn_nonneg _ _ _
  have hy : 0 ≤ y := Dn_nonneg _ _ _
  have hz : 0 ≤ z := Dn_nonneg _ _ _
  have h := interp1 hg m
  have hzx : z ≤ 2 * x := Dn_le (Dn_spec (DB.of_zero hg (m + 1))).succ
  have hxy : x ≤ 2 * y := Dn_le (Dn_spec (DB.of_zero hg m)).succ
  rcases hz.eq_or_lt with hz0 | hz0
  · -- `z = 0`
    have h1 : x ≤ 0 := by
      have h2 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1) * y) atTop (𝓝 (2 * 0 * y)) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        exact (this.congr fun n => by ring).mul_const y
      rw [mul_zero, zero_mul] at h2
      refine ge_of_tendsto' h2 fun n => ?_
      have := h (n + 1) (by omega)
      change x ≤ 2 / ((n + 1 : ℕ) : ℝ) * y + ((n + 1 : ℕ) : ℝ) * z at this
      rw [← hz0, mul_zero, add_zero] at this
      push_cast at this; exact this
    have : x = 0 := le_antisymm h1 hx
    rw [this, ← hz0]; simp
  · have hy0 : 0 < y := by linarith
    set s := Real.sqrt (y / z) with hs
    have hs2 : s ^ 2 = y / z := Real.sq_sqrt (by positivity)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs1 : 1 / 2 ≤ s := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hz0]; linarith
    set n := ⌈s⌉₊ with hn
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs0).ne'
    have hn2 : s ≤ n := Nat.le_ceil s
    have hn3 : (n : ℝ) ≤ 3 * s := by have := Nat.ceil_lt_add_one hs0.le; linarith
    have h1 := h n hn1
    change x ≤ 2 / (n : ℝ) * y + (n : ℝ) * z at h1
    have h2 : 2 / (n : ℝ) * y ≤ 2 / s * y :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hs0 hn2) hy
    have h3 : (n : ℝ) * z ≤ 3 * s * z := mul_le_mul_of_nonneg_right hn3 hz
    have hyz : y = s ^ 2 * z := by rw [hs2]; field_simp
    have h4 : 2 / s * y = 2 * s * z := by rw [hyz]; field_simp
    have h5 : x ≤ 5 * s * z := by linarith
    calc x ^ 2 ≤ (5 * s * z) ^ 2 := pow_le_pow_left₀ hx h5 2
      _ = 25 * (s ^ 2 * z) * z := by ring
      _ = _ := by rw [← hyz]

/-! ### Logarithmically convex sequences -/

lemma lc_ratio {N : ℕ} {E : ℕ → ℝ} (hE : ∀ k, 0 < E k) (h : ∀ k, 1 ≤ k → k + 2 ≤ N → E (k + 1) ^ 2 ≤ E k * E (k + 2)) :
    ∀ j i : ℕ, 1 ≤ i → i ≤ j → j + 1 ≤ N → E (i + 1) * E j ≤ E i * E (j + 1) := by
  intro j
  induction j with
  | zero => intro i h1 h2; omega
  | succ j ih =>
    intro i h1 h2 h3
    rcases Nat.lt_or_ge j i with h4 | h4
    · have : i = j + 1 := by omega
      subst this
      exact le_of_eq (mul_comm _ _)
    · have k1 := ih i h1 h4 (by omega)
      have k2 := h j (by omega) (by omega)
      refine le_of_mul_le_mul_right ?_ (hE (j + 1))
      have k3 : E (i + 1) * E (j + 1) * E (j + 1) ≤ E (i + 1) * (E j * E (j + 2)) := by
        rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left k2 (hE _).le
      have k4 : E (i + 1) * E j * E (j + 2) ≤ E i * E (j + 1) * E (j + 2) :=
        mul_le_mul_of_nonneg_right k1 (hE _).le
      calc _ ≤ _ := k3
        _ = E (i + 1) * E j * E (j + 2) := by ring
        _ ≤ _ := k4
        _ = _ := by ring

lemma lc_prod {N : ℕ} {E : ℕ → ℝ} (hE : ∀ k, 0 < E k) (h : ∀ k, 1 ≤ k → k + 2 ≤ N → E (k + 1) ^ 2 ≤ E k * E (k + 2)) :
    ∀ i j : ℕ, i + 1 ≤ j → i + 1 + j ≤ N → E (i + 1) * E j ≤ E 1 * E (i + j) := by
  intro i
  induction i with
  | zero => intro j _ _; simp
  | succ i ih =>
    intro j h1 h2
    have k1 := lc_ratio hE h j (i + 1) (by omega) (by omega) (by omega)
    have k2 := ih (j + 1) (by omega) (by omega)
    have e : i + (j + 1) = i + 1 + j := by ring
    rw [e] at k2
    exact k1.trans k2

/-- The products in the source are small compared with the highest difference, up to a power of the first one. -/
lemma lc_source {N : ℕ} (hN : 2 ≤ N) {E : ℕ → ℝ} (hE : ∀ k, 0 < E k)
    (h : ∀ k, 1 ≤ k → k + 2 ≤ N → E (k + 1) ^ 2 ≤ E k * E (k + 2)) {μ : ℝ} (hμ : 0 < μ) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = N → E i * E j ≤ μ * E N + (1 / μ) ^ (N - 2) * E 1 ^ N := by
  have key : ∀ i j : ℕ, 1 ≤ i → i ≤ j → i + j = N → E i * E j ≤ μ * E N + (1 / μ) ^ (N - 2) * E 1 ^ N := by
    intro i j h1 h2 h3
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have k1 := lc_prod hE h i j h2 (by omega)
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    have e : i + j = M + 1 := by omega
    rw [e] at k1
    refine k1.trans ?_
    have hEN := hE (M + 2)
    have hE1 := hE 1
    simp only [Nat.add_sub_cancel]
    rcases le_total (E 1 * E (M + 1)) (μ * E (M + 2)) with h4 | h4
    · have : 0 ≤ (1 / μ) ^ M * E 1 ^ (M + 2) := by positivity
      linarith
    · -- all ratios are at most `E 1 / μ`
      have h5 : ∀ k, 1 ≤ k → k ≤ M + 1 → E (k + 1) ≤ E 1 / μ * E k := by
        intro k hk1 hk2
        have h6 := lc_ratio hE h (M + 1) k hk1 hk2 (by omega)
        rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
        refine le_of_mul_le_mul_right ?_ (hE (M + 1))
        calc E (k + 1) * μ * E (M + 1) = μ * (E (k + 1) * E (M + 1)) := by ring
          _ ≤ μ * (E k * E (M + 2)) := mul_le_mul_of_nonneg_left h6 hμ.le
          _ = E k * (μ * E (M + 2)) := by ring
          _ ≤ E k * (E 1 * E (M + 1)) := mul_le_mul_of_nonneg_left h4 (hE k).le
          _ = _ := by ring
      have h7 : ∀ k, k ≤ M → E (k + 1) ≤ (E 1 / μ) ^ k * E 1 := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          refine (h5 (k + 1) (by omega) (by omega)).trans ?_
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      have h8 := mul_le_mul_of_nonneg_left (h7 M le_rfl) hE1.le
      have h9 : 0 ≤ μ * E (M + 2) := by positivity
      refine h8.trans ?_
      have : E 1 * ((E 1 / μ) ^ M * E 1) = (1 / μ) ^ M * E 1 ^ (M + 2) := by
        rw [div_pow, div_pow, one_pow]; ring
      rw [this]; linarith
  intro i j h1 h2 h3
  rcases le_total i j with h4 | h4
  · exact key i j h1 h4 h3
  · rw [mul_comm]; exact key j i h2 h4 (by omega)

lemma lc_second {N : ℕ} (hN : 3 ≤ N) {E : ℕ → ℝ} (hE : ∀ k, 0 < E k)
    (h : ∀ k, 1 ≤ k → k + 2 ≤ N → E (k + 1) ^ 2 ≤ E k * E (k + 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    E 2 ≤ ρ * E 1 + (1 / ρ) ^ (N - 2) * E N := by
  have hE1 := hE 1
  have hEN := hE N
  rcases le_total (E 2) (ρ * E 1) with h1 | h1
  · have : 0 ≤ (1 / ρ) ^ (N - 2) * E N := by positivity
    linarith
  · have h2 : ∀ k, 1 ≤ k → k + 1 ≤ N → ρ * E k ≤ E (k + 1) := by
      intro k hk1 hk2
      have h3 := lc_ratio hE h k 1 le_rfl hk1 hk2
      refine le_of_mul_le_mul_left ?_ hE1
      calc E 1 * (ρ * E k) = ρ * E 1 * E k := by ring
        _ ≤ E 2 * E k := mul_le_mul_of_nonneg_right h1 (hE k).le
        _ ≤ _ := h3
    have h4 : ∀ k, k + 2 ≤ N → ρ ^ k * E 2 ≤ E (k + 2) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        refine le_trans ?_ (h2 (k + 2) (by omega) (by omega))
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (by omega)) hρ.le
    have h5 := h4 (N - 2) (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ N)] at h5
    have h6 : E 2 ≤ (1 / ρ) ^ (N - 2) * E N := by
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]; exact h5
    have : 0 ≤ ρ * E 1 := by positivity
    linarith

/-- The sequence `5^{k²} D_k + ε` is positive and logarithmically convex. -/
lemma lc_of_Dn {p W : ℝ} {g : Phase → ℝ} (hg : PB p W g) {ε : ℝ} (hε : 0 < ε) :
    (∀ k, 0 < 5 ^ (k ^ 2) * Dn p k g + ε) ∧ ∀ k, (5 ^ ((k + 1) ^ 2) * Dn p (k + 1) g + ε) ^ 2 ≤
      (5 ^ (k ^ 2) * Dn p k g + ε) * (5 ^ ((k + 2) ^ 2) * Dn p (k + 2) g + ε) := by
  refine ⟨fun k => by have := Dn_nonneg p k g; positivity, fun k => ?_⟩
  have h := interp2 hg k
  set x := Dn p (k + 1) g
  set y := Dn p k g
  set z := Dn p (k + 2) g
  have hx : 0 ≤ x := Dn_nonneg _ _ _
  have hy : 0 ≤ y := Dn_nonneg _ _ _
  have hz : 0 ≤ z := Dn_nonneg _ _ _
  set a : ℝ := 5 ^ (k ^ 2) * y with ha
  set b : ℝ := 5 ^ ((k + 2) ^ 2) * z with hb
  set c : ℝ := 5 ^ ((k + 1) ^ 2) * x with hc
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c := by positivity
  have h1 : c ^ 2 ≤ a * b := by
    have e : a * b = 5 ^ (2 * (k + 1) ^ 2) * (25 * y * z) := by
      have : (5 : ℝ) ^ (k ^ 2) * 5 ^ ((k + 2) ^ 2) = 5 ^ (2 * (k + 1) ^ 2) * 25 := by
        rw [← pow_add, show (25 : ℝ) = 5 ^ 2 by norm_num, ← pow_add]; congr 1; ring
      calc a * b = ((5 : ℝ) ^ (k ^ 2) * 5 ^ ((k + 2) ^ 2)) * (y * z) := by rw [ha, hb]; ring
        _ = _ := by rw [this]; ring
    have e' : c ^ 2 = 5 ^ (2 * (k + 1) ^ 2) * x ^ 2 := by rw [hc, mul_pow, ← pow_mul]; ring_nf
    rw [e, e']; exact mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : 2 * c ≤ a + b := by nlinarith [sq_nonneg (a - b)]
  nlinarith

/-- The products `D_i D_j` with `i + j = N`. -/
lemma Dn_source {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ : 0 < μ) : ∃ C > (0 : ℝ), ∀ (p W : ℝ) (g : Phase → ℝ), PB p W g →
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = N → Dn p i g * Dn p j g ≤ μ * Dn p N g + C * Dn p 1 g ^ N := by
  set μ' : ℝ := μ / 5 ^ (N ^ 2) with hμ'
  have hμ'0 : 0 < μ' := by positivity
  refine ⟨(1 / μ') ^ (N - 2) * 5 ^ N, by positivity, fun p W g hg i j hi hj hij => ?_⟩
  have key : ∀ ε > (0 : ℝ), Dn p i g * Dn p j g ≤ μ' * (5 ^ (N ^ 2) * Dn p N g + ε) +
      (1 / μ') ^ (N - 2) * (5 ^ (1 ^ 2) * Dn p 1 g + ε) ^ N := by
    intro ε hε
    obtain ⟨h1, h2⟩ := lc_of_Dn hg hε
    have h3 := lc_source hN (E := fun k => 5 ^ (k ^ 2) * Dn p k g + ε) h1 (fun k _ _ => h2 k) hμ'0 i j hi hj hij
    refine le_trans ?_ h3
    have h4 : ∀ k, Dn p k g ≤ 5 ^ (k ^ 2) * Dn p k g + ε := fun k => by
      have := le_mul_of_one_le_left (Dn_nonneg p k g) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5) (n := k ^ 2))
      linarith
    exact mul_le_mul (h4 i) (h4 j) (Dn_nonneg _ _ _) (h1 i).le
  have hlim : Tendsto (fun ε : ℝ => μ' * (5 ^ (N ^ 2) * Dn p N g + ε) + (1 / μ') ^ (N - 2) * (5 ^ (1 ^ 2) * Dn p 1 g + ε) ^ N)
      (𝓝[>] 0) (𝓝 (μ' * (5 ^ (N ^ 2) * Dn p N g + 0) + (1 / μ') ^ (N - 2) * (5 ^ (1 ^ 2) * Dn p 1 g + 0) ^ N)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Continuous.tendsto (f := fun ε : ℝ => μ' * (5 ^ (N ^ 2) * Dn p N g + ε) +
      (1 / μ') ^ (N - 2) * (5 ^ (1 ^ 2) * Dn p 1 g + ε) ^ N) (by fun_prop) 0
  have h5 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)
  refine h5.trans (le_of_eq ?_)
  have e : μ' * 5 ^ (N ^ 2) = μ := by rw [hμ']; field_simp
  rw [add_zero, add_zero, mul_pow, show (5 : ℝ) ^ (1 ^ 2) = 5 by norm_num, ← mul_assoc μ', e]
  ring

/-- The second difference is small compared with the first one, up to a multiple of a high one. -/
lemma Dn_second {N : ℕ} (hN : 3 ≤ N) {η : ℝ} (hη : 0 < η) : ∃ C > (0 : ℝ), ∀ (p W : ℝ) (g : Phase → ℝ), PB p W g →
    Dn p 2 g ≤ η * Dn p 1 g + C * Dn p N g := by
  set ρ : ℝ := η / 5 with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨(1 / ρ) ^ (N - 2) * 5 ^ (N ^ 2), by positivity, fun p W g hg => ?_⟩
  have key : ∀ ε > (0 : ℝ), Dn p 2 g ≤ ρ * (5 ^ (1 ^ 2) * Dn p 1 g + ε) +
      (1 / ρ) ^ (N - 2) * (5 ^ (N ^ 2) * Dn p N g + ε) := by
    intro ε hε
    obtain ⟨h1, h2⟩ := lc_of_Dn hg hε
    have h3 := lc_second hN (E := fun k => 5 ^ (k ^ 2) * Dn p k g + ε) h1 (fun k _ _ => h2 k) hρ0
    refine le_trans ?_ h3
    have := le_mul_of_one_le_left (Dn_nonneg p 2 g) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5) (n := 2 ^ 2))
    linarith
  have hlim : Tendsto (fun ε : ℝ => ρ * (5 ^ (1 ^ 2) * Dn p 1 g + ε) + (1 / ρ) ^ (N - 2) * (5 ^ (N ^ 2) * Dn p N g + ε))
      (𝓝[>] 0) (𝓝 (ρ * (5 ^ (1 ^ 2) * Dn p 1 g + 0) + (1 / ρ) ^ (N - 2) * (5 ^ (N ^ 2) * Dn p N g + 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Continuous.tendsto (f := fun ε : ℝ => ρ * (5 ^ (1 ^ 2) * Dn p 1 g + ε) +
      (1 / ρ) ^ (N - 2) * (5 ^ (N ^ 2) * Dn p N g + ε)) (by fun_prop) 0
  have h5 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)
  refine h5.trans (le_of_eq ?_)
  rw [add_zero, add_zero, hρ]
  ring

/-- **Growth of a high difference** on an interval of a bounded length: the factor does not depend on the order. -/
lemma diff_growth {p CQ W ν ℓ CS : ℝ} (hp : 6 < p) (hC : QConst p CQ) (hν : 0 < ν) (hLS : LSConst p W (ν / 2) ℓ CS)
    {N : ℕ} (hN : 2 ≤ N) (T : ℝ) : ∃ C' > (0 : ℝ), ∀ (a b : ℝ), a ≤ b → b - a ≤ T → ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p a (Icc a b) f f₀ → (∀ t ∈ Icc a b, PB p W (f t)) →
      (∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v) → ∀ β n : ℝ,
      (∀ t ∈ Icc a b, DB p 1 (f t) β) → DB p N (f a) n →
        ∀ t ∈ Icc a b, DB p N (f t) (2 * (CS * Real.exp (CS * T)) * n + C' * β ^ N) := by
  have hCS := hLS.nonneg.2
  have hC0 := hC.1
  set Γ : ℝ := CS * Real.exp (CS * T) with hΓ
  have hΓ0 : 0 < Γ := by positivity
  set μ : ℝ := 1 / (2 * (Γ * (4 ^ N * CQ) + 1)) with hμ
  have hμ0 : 0 < μ := by positivity
  obtain ⟨Cμ, hCμ, hsrc⟩ := Dn_source hN hμ0
  refine ⟨2 * Γ * (4 ^ N * (CQ * Cμ)) + 1, by positivity, ?_⟩
  intro a b hab hbT f f₀ hf hfb hfν β n hβ hn
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hβ0 := (hβ a ha).nonneg
  have hn0 := hn.nonneg
  -- the supremum
  have hbdd : ∀ s ∈ Icc a b, Dn p N (f s) ≤ 2 ^ N * W := fun s hs => Dn_le (DB.of_zero (hfb s hs) N)
  set S : ℝ := sSup ((fun s => Dn p N (f s)) '' Icc a b) with hS
  have hSb : BddAbove ((fun s => Dn p N (f s)) '' Icc a b) := ⟨2 ^ N * W, by rintro _ ⟨s, hs, rfl⟩; exact hbdd s hs⟩
  have hle : ∀ s ∈ Icc a b, Dn p N (f s) ≤ S := fun s hs => le_csSup hSb ⟨s, hs, rfl⟩
  have hS0 : 0 ≤ S := (Dn_nonneg _ _ _).trans (hle a ha)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set P : ℝ := μ * S + Cμ * β ^ (M + 1) with hP
  have hP0 : 0 ≤ P := by positivity
  have hstep := diff_step hp hC hν hLS hab hf hfb hfν hP0 (fun s hs i j hi hj hij => by
    refine ⟨Dn p i (f s), Dn p j (f s), Dn_spec (DB.of_zero (hfb s hs) i), Dn_spec (DB.of_zero (hfb s hs) j), ?_⟩
    refine (hsrc p W (f s) (hfb s hs) i j hi hj hij).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (hle s hs) hμ0.le
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Dn_nonneg _ _ _) (Dn_le (hβ s hs)) _) hCμ.le) hn
  have hsum0 : 0 ≤ n + 4 ^ (M + 1) * (CQ * P) := by positivity
  have hstep' : ∀ t ∈ Icc a b, DB p (M + 1) (f t) (Γ * (n + 4 ^ (M + 1) * (CQ * P))) := fun t ht => by
    refine (hstep t ht).mono (mul_le_mul_of_nonneg_right ?_ hsum0)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hCS.le
  have hS1 : S ≤ Γ * (n + 4 ^ (M + 1) * (CQ * P)) := by
    refine csSup_le ⟨_, a, ha, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Dn_le (hstep' s hs)
  have hμS : Γ * (4 ^ (M + 1) * CQ) * μ ≤ 1 / 2 := by
    rw [hμ, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hS2 : Γ * (n + 4 ^ (M + 1) * (CQ * P)) = Γ * n + Γ * (4 ^ (M + 1) * CQ) * μ * S +
      Γ * (4 ^ (M + 1) * (CQ * Cμ)) * β ^ (M + 1) := by rw [hP]; ring
  have hS3 : Γ * (4 ^ (M + 1) * CQ) * μ * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right hμS hS0
  have hS4 : S ≤ 2 * (Γ * n) + 2 * (Γ * (4 ^ (M + 1) * (CQ * Cμ)) * β ^ (M + 1)) := by linarith
  intro t ht
  refine (hstep' t ht).mono ?_
  have hpow : 0 ≤ β ^ (M + 1) := by positivity
  nlinarith

end GasFollowsEuler.LayerAux
