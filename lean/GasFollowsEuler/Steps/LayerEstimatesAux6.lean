-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux2

@[expose] public section

/-! # Tools for the initial layer, 6: differences in `x` of a high order -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The shift in `x`. -/
def tr (r : ℝ) (g : Phase → ℝ) : Phase → ℝ := fun z => g (z.1 + r, z.2)

/-- The difference in `x`. -/
def df (r : ℝ) (g : Phase → ℝ) : Phase → ℝ := fun z => g (z.1 + r, z.2) - g z

/-- Differences of a higher order. -/
def dl : List ℝ → (Phase → ℝ) → Phase → ℝ
  | [], g => g
  | r :: rs, g => dl rs (df r g)

/-- All differences of the order `k` with steps in `[0, 1]` are bounded by `B` in the norm. -/
def DB (p : ℝ) (k : ℕ) (g : Phase → ℝ) (B : ℝ) : Prop :=
  ∀ rs : List ℝ, rs.length = k → (∀ r ∈ rs, r ∈ Icc (0 : ℝ) 1) → PB p B (dl rs g)

lemma tr_meas {g : Phase → ℝ} (hg : Measurable g) (r : ℝ) : Measurable (tr r g) := by
  unfold tr; exact hg.comp (by fun_prop)

lemma df_meas {g : Phase → ℝ} (hg : Measurable g) (r : ℝ) : Measurable (df r g) := (tr_meas hg r).sub hg

lemma dl_meas (rs : List ℝ) : ∀ {g : Phase → ℝ}, Measurable g → Measurable (dl rs g) := by
  induction rs with
  | nil => intro g hg; exact hg
  | cons r rs ih => intro g hg; exact ih (df_meas hg r)

lemma dl_meas_t (rs : List ℝ) : ∀ {f : ℝ → Phase → ℝ}, Measurable (Function.uncurry f) →
    Measurable (Function.uncurry fun t => dl rs (f t)) := by
  induction rs with
  | nil => intro f hf; exact hf
  | cons r rs ih =>
    intro f hf
    refine ih (f := fun t => df r (f t)) ?_
    have h1 : Measurable (fun q : ℝ × Phase => Function.uncurry f (q.1, ((q.2.1 + r, q.2.2) : Phase))) :=
      hf.comp (by fun_prop)
    exact h1.sub hf

lemma dl_add (rs : List ℝ) : ∀ g h : Phase → ℝ, dl rs (fun z => g z + h z) = fun z => dl rs g z + dl rs h z := by
  induction rs with
  | nil => intro g h; rfl
  | cons r rs ih =>
    intro g h
    change dl rs (df r _) = fun z => dl rs (df r g) z + dl rs (df r h) z
    rw [← ih]; congr 1; ext z; unfold df; ring

lemma dl_sub (rs : List ℝ) : ∀ g h : Phase → ℝ, dl rs (fun z => g z - h z) = fun z => dl rs g z - dl rs h z := by
  induction rs with
  | nil => intro g h; rfl
  | cons r rs ih =>
    intro g h
    change dl rs (df r _) = fun z => dl rs (df r g) z - dl rs (df r h) z
    rw [← ih]; congr 1; ext z; unfold df; ring

lemma dl_tr (rs : List ℝ) (s : ℝ) : ∀ g : Phase → ℝ, dl rs (tr s g) = tr s (dl rs g) := by
  induction rs with
  | nil => intro g; rfl
  | cons r rs ih =>
    intro g
    change dl rs (df r _) = tr s (dl rs (df r g))
    rw [← ih]; congr 1; ext z; unfold df tr; dsimp only; rw [add_right_comm]

lemma dl_df (rs : List ℝ) (s : ℝ) (g : Phase → ℝ) : dl rs (df s g) = df s (dl rs g) := by
  have h1 : df s g = fun z => tr s g z - g z := rfl
  rw [h1, dl_sub, dl_tr]; rfl

lemma dl_congr (rs : List ℝ) : ∀ {g h : Phase → ℝ}, g =ᵐ[volume] h → dl rs g =ᵐ[volume] dl rs h := by
  induction rs with
  | nil => intro g h hgh; exact hgh
  | cons r rs ih =>
    intro g h hgh
    refine ih ?_
    have h1 := ae_trans (P := fun z => g z = h z) hgh r
    filter_upwards [hgh, h1] with z h2 h3
    unfold df; rw [h2, h3]

lemma PB.tr {p A : ℝ} {g : Phase → ℝ} (h : PB p A g) (r : ℝ) : PB p A (LayerAux.tr r g) := h.trans r

lemma PB.df {p A : ℝ} {g : Phase → ℝ} (h : PB p A g) (r : ℝ) : PB p (2 * A) (LayerAux.df r g) :=
  ((h.trans r).sub h).mono (by linarith)

lemma DB.mono {p B B' : ℝ} {k : ℕ} {g : Phase → ℝ} (h : DB p k g B) (hB : B ≤ B') : DB p k g B' :=
  fun rs h1 h2 => (h rs h1 h2).mono hB

lemma DB.nonneg {p B : ℝ} {k : ℕ} {g : Phase → ℝ} (h : DB p k g B) : 0 ≤ B :=
  (h (List.replicate k 0) (List.length_replicate) (fun r hr => by
    rw [List.eq_of_mem_replicate hr]; exact ⟨le_rfl, zero_le_one⟩)).nonneg

lemma DB.zero {p B : ℝ} {g : Phase → ℝ} (h : PB p B g) : DB p 0 g B := fun rs h1 _ => by
  rw [List.length_eq_zero_iff.mp h1]; exact h

lemma DB.succ {p B : ℝ} {k : ℕ} {g : Phase → ℝ} (h : DB p k g B) : DB p (k + 1) g (2 * B) := by
  intro rs h1 h2
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one h1
  change PB p (2 * B) (dl rs (LayerAux.df r g))
  rw [dl_df]
  exact (h rs (by simpa using h1) (fun s hs => h2 s (List.mem_cons_of_mem _ hs))).df r

lemma DB.of_zero {p B : ℝ} {g : Phase → ℝ} (h : PB p B g) : ∀ k : ℕ, DB p k g (2 ^ k * B) := by
  intro k
  induction k with
  | zero => exact (DB.zero h).mono (by simp)
  | succ k ih => exact ih.succ.mono (by rw [pow_succ]; ring_nf; rfl)

lemma DB.dfs {p B : ℝ} {k : ℕ} {g : Phase → ℝ} (h : DB p (k + 1) g B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    DB p k (LayerAux.df r g) B := fun rs h1 h2 =>
  h (r :: rs) (by simp [h1]) (fun s hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hr
    · exact h2 s hs)

lemma DB.trs {p B : ℝ} {k : ℕ} {g : Phase → ℝ} (h : DB p k g B) (r : ℝ) : DB p k (LayerAux.tr r g) B :=
  fun rs h1 h2 => by rw [dl_tr]; exact (h rs h1 h2).tr r

lemma DB.one {p B : ℝ} {g : Phase → ℝ} (h : DB p 1 g B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : PB p B (LayerAux.df r g) :=
  h [r] rfl (fun s hs => by rw [List.mem_singleton.mp hs]; exact hr)

/-! ### The rule of Leibniz for `Q` -/

lemma leib_one {p A B : ℝ} (hp : 6 < p) {a b : Phase → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : PB p A a) (hbb : PB p B b) (r : ℝ) :
    df r (QQ a b) =ᵐ[volume] fun z => QQ (df r a) (tr r b) z + QQ a (df r b) z := by
  filter_upwards [QQ_sub_left hp (tr_meas ha r) ha (tr_meas hb r) (hab.tr r) hab (hbb.tr r),
    QQ_sub_right hp (tr_meas hb r) hb ha (hbb.tr r) hbb hab] with z h1 h2
  have e1 : df r (QQ a b) z = QQ (tr r a) (tr r b) z - QQ a b z := rfl
  have e2 : QQ (df r a) (tr r b) z = QQ (tr r a) (tr r b) z - QQ a (tr r b) z := h1
  have e3 : QQ a (df r b) z = QQ a (tr r b) z - QQ a b z := h2
  rw [e1, e2, e3]; ring

/-- The differences of `Q(a, b)`: all terms but the first and the last are products of proper differences. -/
lemma leib {p CQ : ℝ} (hp : 6 < p) (hC : QConst p CQ) : ∀ (n : ℕ) (rs : List ℝ), rs.length = n + 1 → (∀ r ∈ rs, r ∈ Icc (0 : ℝ) 1) →
    ∀ (a b : Phase → ℝ) (A B P : ℝ), Measurable a → Measurable b → PB p A a → PB p B b → 0 ≤ P →
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = n + 1 → ∃ Ai Bj : ℝ, DB p i a Ai ∧ DB p j b Bj ∧ Ai * Bj ≤ P) →
      ∀ᵐ z : Phase, |dl rs (QQ a b) z - QQ a (dl rs b) z - QQ (dl rs a) (tr rs.sum b) z| ≤
        4 ^ (n + 1) * (CQ * P) * (ang z.2 * ang z.2 ^ (-p)) := by
  have hC0 := hC.1
  intro n
  induction n with
  | zero =>
    intro rs h1 h2 a b A B P ha hb hab hbb hP _
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one h1
    have : rs = [] := List.length_eq_zero_iff.mp (by simpa using h1)
    subst this
    filter_upwards [leib_one hp ha hb hab hbb r] with z hz
    have e : dl [r] (QQ a b) z = df r (QQ a b) z := rfl
    have e' : dl [r] b = df r b := rfl
    have e'' : dl [r] a = df r a := rfl
    rw [e, e', e'', hz, List.sum_singleton]
    have hv := tp_pos p z.2
    have hv' := ang_pos z.2
    rw [show QQ (df r a) (tr r b) z + QQ a (df r b) z - QQ a (df r b) z - QQ (df r a) (tr r b) z = 0 by ring, abs_zero]
    positivity
  | succ n ih =>
    intro rs h1 h2 a b A B P ha hb hab hbb hP hprod
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one h1
    have hr : r ∈ Icc (0 : ℝ) 1 := h2 r List.mem_cons_self
    have h3 : rs.length = n + 1 := by simpa using h1
    have h4 : ∀ s ∈ rs, s ∈ Icc (0 : ℝ) 1 := fun s hs => h2 s (List.mem_cons_of_mem _ hs)
    have hda := df_meas ha r
    have hdb := df_meas hb r
    have hta := tr_meas hb r
    have k1 := ih rs h3 h4 (df r a) (tr r b) _ _ P hda hta (hab.df r) (hbb.tr r) hP (fun i j hi hj hij => by
      obtain ⟨Ai, Bj, h5, h6, h7⟩ := hprod (i + 1) j (by omega) hj (by omega)
      exact ⟨Ai, Bj, h5.dfs hr, h6.trs r, h7⟩)
    have k2 := ih rs h3 h4 a (df r b) _ _ P ha hdb hab (hbb.df r) hP (fun i j hi hj hij => by
      obtain ⟨Ai, Bj, h5, h6, h7⟩ := hprod i (j + 1) hi (by omega) (by omega)
      exact ⟨Ai, Bj, h5, h6.dfs hr, h7⟩)
    obtain ⟨A1, Bn, a1, a2, a3⟩ := hprod 1 (n + 1) le_rfl (by omega) (by omega)
    obtain ⟨An, B1, b1, b2, b3⟩ := hprod (n + 1) 1 (by omega) le_rfl (by omega)
    have k3 := QQ_le hC hda (dl_meas rs hta) (a1.one hr) (a2.trs r rs h3 h4)
    have k4 := QQ_le hC (dl_meas rs ha) (tr_meas hdb rs.sum) (b1 rs h3 h4) ((b2.one hr).tr rs.sum)
    filter_upwards [k1, k2, k3, k4, dl_congr rs (leib_one hp ha hb hab hbb r)] with z j1 j2 j3 j4 j5
    rw [dl_add] at j5
    have e0 : dl (r :: rs) (QQ a b) z = dl rs (QQ (df r a) (tr r b)) z + dl rs (QQ a (df r b)) z := j5
    have e1 : dl (r :: rs) b = dl rs (df r b) := rfl
    have e2 : dl (r :: rs) a = dl rs (df r a) := rfl
    have e3 : tr (r :: rs).sum b = tr rs.sum (tr r b) := by
      ext y; unfold tr; dsimp only; rw [List.sum_cons, add_assoc, add_comm rs.sum r]
    rw [e0, e1, e2, e3]
    set T := ang z.2 * ang z.2 ^ (-p) with hT
    have hT0 : 0 ≤ T := by have := tp_pos p z.2; have := ang_pos z.2; positivity
    have l3 : |QQ (df r a) (dl rs (tr r b)) z| ≤ CQ * P * T := j3.trans (by
      rw [mul_assoc CQ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 hC0) hT0)
    have l4 : |QQ (dl rs a) (tr rs.sum (df r b)) z| ≤ CQ * P * T := j4.trans (by
      rw [mul_assoc CQ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b3 hC0) hT0)
    have hCP : 0 ≤ CQ * P * T := by positivity
    have hpow : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hfin : 2 * (4 ^ (n + 1) * (CQ * P) * T) + 2 * (CQ * P * T) ≤ 4 ^ (n + 1 + 1) * (CQ * P) * T := by
      rw [pow_succ (4 : ℝ) (n + 1)]; nlinarith
    rw [abs_le] at j1 j2 l3 l4 ⊢
    constructor <;> linarith [j1.1, j1.2, j2.1, j2.2, l3.1, l3.2, l4.1, l4.2]

lemma MildD.dl {a b : ℝ} (rs : List ℝ) : ∀ {u R : ℝ → Phase → ℝ}, MildD a b u R →
    MildD a b (fun t => LayerAux.dl rs (u t)) (fun t => LayerAux.dl rs (R t)) := by
  induction rs with
  | nil => intro u R h; exact h
  | cons r rs ih => intro u R h; exact ih ((h.trans r).sub h)

/-- The growth of the differences of the order `n + 1` of a solution. -/
lemma diff_step {p CQ W ν ℓ CS : ℝ} (hp : 6 < p) (hC : QConst p CQ) (hν : 0 < ν) (hLS : LSConst p W (ν / 2) ℓ CS) {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p a (Icc a b) f f₀)
    (hfb : ∀ t ∈ Icc a b, PB p W (f t)) (hfν : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v)
    {n : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (hprod : ∀ s ∈ Icc a b, ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = n + 1 →
      ∃ Ai Bj : ℝ, DB p i (f s) Ai ∧ DB p j (f s) Bj ∧ Ai * Bj ≤ P) {B : ℝ} (hB : DB p (n + 1) (f a) B) :
    ∀ t ∈ Icc a b, DB p (n + 1) (f t) (CS * Real.exp (CS * (t - a)) * (B + 4 ^ (n + 1) * (CQ * P))) := by
  intro t ht rs h1 h2
  have hC0 := hC.1
  have hm := hf.meas
  have htr : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => f s (z.1 + rs.sum, z.2)) :=
    hm.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, ((q.2.1 + rs.sum, q.2.2) : Phase)))
  have hGm : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => 2⁻¹ * (f s z + f s (z.1 + rs.sum, z.2))) :=
    (hm.add htr).const_mul _
  have hdm := dl_meas_t rs hm
  have hQm : Measurable (Function.uncurry fun (s : ℝ) => QQ (f s) (f s)) := QQ_meas hm hm
  have hqm : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => dl rs (QQ (f s) (f s)) z -
      2 * QQ (fun z => 2⁻¹ * (f s z + f s (z.1 + rs.sum, z.2))) (dl rs (f s)) z) :=
    (dl_meas_t rs hQm).sub ((QQ_meas hGm hdm).const_mul 2)
  have key := hLS.2.2 a b (fun s z => 2⁻¹ * (f s z + f s (z.1 + rs.sum, z.2))) (fun s => dl rs (f s))
    (fun s z => dl rs (QQ (f s) (f s)) z - 2 * QQ (fun z => 2⁻¹ * (f s z + f s (z.1 + rs.sum, z.2))) (dl rs (f s)) z)
    (fun _ => 1) hab hGm hdm hqm
    (fun t ht z => by have := hf.nonneg t ht z; have := hf.nonneg t ht (z.1 + rs.sum, z.2); positivity)
    (fun t ht => by
      refine (((hfb t ht).add ((hfb t ht).trans rs.sum)).smul 2⁻¹).mono (le_of_eq ?_)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; ring)
    ?_ (one_ok ℓ hLS.1) ⟨2 ^ (n + 1) * W, fun t ht => DB.of_zero (hfb t ht) (n + 1) rs h1 h2⟩ ?_ t ht B
    (4 ^ (n + 1) * (CQ * P)) (by positivity) ?_ ?_
  · simpa using key
  · intro s hs
    have h3 : ∀ᵐ x : ℝ, VB p W (fun v => f s (x + rs.sum, v)) := ((hfb s hs).trans rs.sum).slice
    filter_upwards [hfν s hs, (hfb s hs).slice, h3] with x hx k1 k2 v
    have e1 : nu (fun w => 2⁻¹ * (f s (x, w) + f s (x + rs.sum, w))) v =
        2⁻¹ * (nu (fun w => f s (x, w)) v + nu (fun w => f s (x + rs.sum, w)) v) := by
      rw [← nu_add hp (slc (cur hm s) x) (slc (cur hm s) (x + rs.sum)) k1 k2 v]
      unfold nu; rw [← integral_const_mul]; congr 1; ext w; ring
    have h4 : 0 ≤ nu (fun w => f s (x + rs.sum, w)) v :=
      integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg s hs _)
    rw [e1]; linarith [hx v]
  · have h3 := (sol_mildD hf).dl rs
    refine h3.congr (dl_meas_t rs hQm) (((QQ_meas hGm hdm).const_mul 2).add hqm) fun s _ => Eventually.of_forall fun z => ?_
    ring
  · simpa using hB rs h1 h2
  · intro s hs
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hfm := cur hm s
    have k0 := dl_meas rs hfm
    have k1 := DB.of_zero (hfb s hs') (n + 1) rs h1 h2
    filter_upwards [leib hp hC n rs h1 h2 (f s) (f s) W W P hfm hfm (hfb s hs') (hfb s hs') hP (hprod s hs'),
      QQ_add_left hp hfm (tr_meas hfm rs.sum) k0 (hfb s hs') ((hfb s hs').tr rs.sum) k1] with z j1 j2
    have e1 : QQ (fun z => 2⁻¹ * (f s z + f s (z.1 + rs.sum, z.2))) (dl rs (f s)) z =
        2⁻¹ * QQ (fun w => f s w + tr rs.sum (f s) w) (dl rs (f s)) z := QQ_smul_left _ _ _ _
    rw [one_mul, e1, j2, QQ_symm (tr rs.sum (f s))]
    refine le_trans (le_of_eq ?_) j1
    congr 1; ring

end GasFollowsEuler.LayerAux
