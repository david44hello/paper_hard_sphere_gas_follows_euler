-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import Mathlib.Analysis.Calculus.ImplicitContDiff

public import Mathlib.Analysis.Calculus.Taylor

public import Mathlib.Topology.Algebra.Polynomial

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import Mathlib.MeasureTheory.Function.JacobianOneDim

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Helpers for the expanding solution of Burgers' equation
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-- The inverse functions of a smooth family of functions of one variable depend smoothly on the parameter. -/
theorem contDiffAt_family_inverse {n : WithTop ℕ∞} (hn : n ≠ 0) {P Z : ℝ → ℝ → ℝ} {s y c : ℝ}
    (hP : ContDiffAt ℝ n (Function.uncurry P) (s, Z s y)) (hd : HasDerivAt (P s) c (Z s y)) (hc : c ≠ 0)
    (hinj : ∀ᶠ s' in 𝓝 s, Function.Injective (P s')) (hZ : ∀ᶠ s' in 𝓝 s, ∀ y', P s' (Z s' y') = y') :
    ContDiffAt ℝ n (Function.uncurry Z) (s, y) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun q => Function.uncurry P (q.1.1, q.2) - q.1.2
  let u : (ℝ × ℝ) × ℝ := ((s, y), Z s y)
  have hf : ContDiffAt ℝ n f u := by
    have h1 : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) u := by fun_prop
    exact (ContDiffAt.comp u (g := Function.uncurry P) hP h1).sub (by fun_prop)
  have hfu : f u = 0 := by
    simp only [f, u, Function.uncurry]
    rw [hZ.self_of_nhds y]; ring
  have hinv : (fderiv ℝ f u ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc), ?_⟩
    have h1 : HasFDerivAt (fun z : ℝ => f ((s, y), z)) (fderiv ℝ f u ∘L .inr ℝ (ℝ × ℝ) ℝ) (Z s y) :=
      HasFDerivAt.comp (Z s y) (f := fun z : ℝ => (((s, y), z) : (ℝ × ℝ) × ℝ))
        (hf.differentiableAt hn).hasFDerivAt (hasFDerivAt_prodMk_right (s, y) (Z s y))
    have h2 : HasDerivAt (fun z : ℝ => f ((s, y), z)) c (Z s y) := by
      simpa [f, Function.uncurry] using hd.sub_const y
    have h3 := h1.hasDerivAt.unique h2
    ext
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, one_mul]
    exact h3.symm
  have h4 := hf.contDiffAt_implicitFunction hn hinv
  refine h4.congr_of_eventuallyEq ?_
  have h5 := hf.eventually_apply_implicitFunction hn hinv
  have h6 : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, y), Function.Injective (P x.1) ∧ ∀ y', P x.1 (Z x.1 y') = y' :=
    (continuous_fst.tendsto (s, y)).eventually (hinj.and hZ)
  filter_upwards [h5, h6] with x hx hx'
  rw [hfu] at hx
  refine hx'.1 ?_
  simp only [Function.uncurry]
  rw [hx'.2]
  simp only [f, Function.uncurry] at hx
  exact (sub_eq_zero.1 hx).symm

/-- On a part where the slope of `f ≥ 0` has no zero, the integral of `|f'| (1 + f)⁻²` is at most one. -/
theorem integral_piece_le_one {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hz : ∀ x ∈ Ioo a b, f' x ≠ 0) :
    ∫ x in a..b, |f' x| / (1 + f x) ^ 2 ≤ 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hpos : ∀ x ∈ Icc a b, 0 < 1 + f x := fun x hx => by linarith [h0 x hx]
  have hcont : ContinuousOn (fun x => f' x / (1 + f x) ^ 2) (Icc a b) :=
    hc.continuousOn.div (by fun_prop) fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  have hint : ∫ x in a..b, f' x / (1 + f x) ^ 2 = -(1 + f b)⁻¹ - -(1 + f a)⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(1 + f x)⁻¹) ?_ ?_
    · intro x hx
      rw [uIcc_of_le hab] at hx
      have := (((hf x).const_add 1).inv (hpos x hx).ne').neg
      convert this using 1
      ring
    · exact (hcont.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hb1 : 0 < (1 + f b)⁻¹ ∧ (1 + f b)⁻¹ ≤ 1 :=
    ⟨inv_pos.2 (hpos b ⟨hab, le_rfl⟩), inv_le_one_of_one_le₀ (by linarith [h0 b ⟨hab, le_rfl⟩])⟩
  have ha1 : 0 < (1 + f a)⁻¹ ∧ (1 + f a)⁻¹ ≤ 1 :=
    ⟨inv_pos.2 (hpos a ⟨le_rfl, hab⟩), inv_le_one_of_one_le₀ (by linarith [h0 a ⟨le_rfl, hab⟩])⟩
  have hsign : (∀ x ∈ Ioo a b, 0 < f' x) ∨ (∀ x ∈ Ioo a b, f' x < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x, hx, hx'⟩, ⟨z, hz', hz''⟩⟩ := hcon
    have hsub : uIcc x z ⊆ Ioo a b := by
      intro t ht
      rcases le_total x z with h | h
      · rw [uIcc_of_le h] at ht; exact ⟨hx.1.trans_le ht.1, ht.2.trans_lt hz'.2⟩
      · rw [uIcc_of_ge h] at ht; exact ⟨hz'.1.trans_le ht.1, ht.2.trans_lt hx.2⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc (a := x) (b := z) (f := f') hc.continuousOn
      (show (0 : ℝ) ∈ uIcc (f' x) (f' z) from by rw [uIcc_of_le (hx'.trans hz'')]; exact ⟨hx', hz''⟩)
    exact hz t (hsub ht) ht'
  rcases hsign with h | h
  · have : ∫ x in a..b, |f' x| / (1 + f x) ^ 2 = ∫ x in a..b, f' x / (1 + f x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume b] with x hxb hx
      rw [uIoc_of_le hab] at hx
      rw [abs_of_pos (h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩)]
    rw [this, hint]; linarith
  · have : ∫ x in a..b, |f' x| / (1 + f x) ^ 2 = -∫ x in a..b, f' x / (1 + f x) ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume b] with x hxb hx
      rw [uIoc_of_le hab] at hx
      rw [abs_of_neg (h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩)]; ring
    rw [this, hint]; linarith

/-- If the slope of `f ≥ 0` has at most `n` zeros, the integral of `|f'| (1 + f)⁻²` is at most `n + 1`. -/
theorem integral_pieces_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    ∀ (n : ℕ) (S : Finset ℝ) (a b : ℝ), S.card ≤ n → a ≤ b → (∀ x ∈ Icc a b, 0 ≤ f x) →
      (∀ x ∈ Ioo a b, f' x = 0 → x ∈ S) → ∫ x in a..b, |f' x| / (1 + f x) ^ 2 ≤ (S.card : ℝ) + 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  intro n
  induction n with
  | zero =>
    intro S a b hS hab h0 hz
    have hS' : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst hS'
    simpa using integral_piece_le_one hab hf hc h0 fun x hx h => by simpa using hz x hx h
  | succ n ih =>
    intro S a b hS hab h0 hz
    by_cases hex : ∃ x ∈ Ioo a b, f' x = 0
    · obtain ⟨x, hx, hx0⟩ := hex
      have hxS := hz x hx hx0
      have hcard : (S.filter (· < x)).card + (S.filter (x < ·)).card + 1 ≤ S.card := by
        have h1 : Disjoint (S.filter (· < x)) (S.filter (x < ·)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact absurd (Finset.mem_filter.1 hz1).2 (not_lt.2 (Finset.mem_filter.1 hz2).2.le)
        rw [← Finset.card_union_of_disjoint h1]
        have h2 : (S.filter (· < x)) ∪ (S.filter (x < ·)) ⊆ S.erase x := by
          intro z hz1
          rcases Finset.mem_union.1 hz1 with h | h
          · exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 h).2.ne, (Finset.mem_filter.1 h).1⟩
          · exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 h).2.ne', (Finset.mem_filter.1 h).1⟩
        have h3 := Finset.card_le_card h2
        rw [Finset.card_erase_of_mem hxS] at h3
        have h4 : 0 < S.card := Finset.card_pos.2 ⟨x, hxS⟩
        omega
      have hii : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
          IntervalIntegrable (fun x => |f' x| / (1 + f x) ^ 2) volume c d := by
        intro c d hac hcd hdb
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hcd]
        refine hc.abs.continuousOn.div (by fun_prop) fun z hz1 => pow_ne_zero 2 ?_
        have := h0 z ⟨hac.trans hz1.1, hz1.2.trans hdb⟩
        linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii a x le_rfl hx.1.le hx.2.le)
        (hii x b hx.1.le hx.2.le le_rfl)]
      have h1 := ih (S.filter (· < x)) a x (by omega) hx.1.le
        (fun z hz1 => h0 z ⟨hz1.1, hz1.2.trans hx.2.le⟩)
        (fun z hz1 hz2 => Finset.mem_filter.2 ⟨hz z ⟨hz1.1, hz1.2.trans hx.2⟩ hz2, hz1.2⟩)
      have h2 := ih (S.filter (x < ·)) x b (by omega) hx.2.le
        (fun z hz1 => h0 z ⟨hx.1.le.trans hz1.1, hz1.2⟩)
        (fun z hz1 hz2 => Finset.mem_filter.2 ⟨hz z ⟨hx.1.trans hz1.1, hz1.2⟩ hz2, hz1.1⟩)
      have h3 : ((S.filter (· < x)).card : ℝ) + (S.filter (x < ·)).card + 1 ≤ S.card := by exact_mod_cast hcard
      linarith
    · push Not at hex
      have := integral_piece_le_one hab hf hc h0 hex
      have h1 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      linarith

/-- Taylor's theorem with a polynomial. -/
theorem exists_poly_approx {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) {K : ℝ}
    (hK : ∀ x, |iteratedDeriv (n + 1) f x| ≤ K) {a b : ℝ} (hab : a < b) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ n ∧ ∀ x ∈ Icc a b, |f x - q.eval x| ≤ K * (b - a) ^ (n + 1) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ⟨∑ k ∈ Finset.range (n + 1), Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDerivWithin k f (Icc a b) a) *
    (Polynomial.X - Polynomial.C a) ^ k, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
    rw [Polynomial.natDegree_X_sub_C, mul_one]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  · intro x hx
    have h1 := taylor_mean_remainder_bound (f := f) (n := n) (C := K)
      ((hf.of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn) hx (fun y hy => by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
          ((hf.of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt) hy]
        exact hK y)
    have h2 : taylorWithinEval f n (Icc a b) a x = Polynomial.eval x
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDerivWithin k f (Icc a b) a) *
          (Polynomial.X - Polynomial.C a) ^ k) := by
      rw [taylor_within_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        smul_eq_mul]
      ring
    rw [← h2]
    refine h1.trans ?_
    have h3 : (x - a) ^ (n + 1) ≤ (b - a) ^ (n + 1) :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
    have h4 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    calc K * (x - a) ^ (n + 1) / n.factorial ≤ K * (x - a) ^ (n + 1) :=
          div_le_self (mul_nonneg hK0 (pow_nonneg (by linarith [hx.1]) _)) h4
      _ ≤ _ := by gcongr

/-- The estimate on one small interval. -/
theorem small_interval_bound {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h0 : ∀ x, 0 ≤ g x) (n : ℕ) {K : ℝ}
    (hK : ∀ x, |iteratedDeriv (n + 1) (deriv g) x| ≤ K) {s l : ℝ} (hs : 0 < s) (hl : 0 < l) (hsl : s * l ^ (n + 2) = 1)
    (a : ℝ) : ∫ x in a..(a + l), |deriv g x| / (1 + s * g x) ^ 2 ≤ ((1 + 2 * K) ^ 2 * ((n : ℝ) + 1) + K) / s := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := ((contDiff_infty_iff_deriv).1 hg).2
  have hgD : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    ((hg.differentiable (by simp)) x).hasDerivAt
  obtain ⟨q, hq, hqa⟩ := exists_poly_approx hgd n hK (a := a) (b := a + l) (by linarith)
  have hal : a + l - a = l := by ring
  rw [hal] at hqa
  set p : ℝ → ℝ := fun x => g a + ∫ t in a..x, q.eval t with hp
  have hqc : Continuous fun x : ℝ => q.eval x := Polynomial.continuous q
  have hpD : ∀ x, HasDerivAt p (q.eval x) x := fun x =>
    ((hqc.integral_hasStrictDerivAt a x).hasDerivAt).const_add (g a)
  have hdiff : ∀ x ∈ Icc a (a + l), |g x - p x| ≤ K / s := by
    intro x hx
    have h1 := (convex_Icc a (a + l)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => g x - p x)
      (f' := fun x => deriv g x - q.eval x) (C := K * l ^ (n + 1))
      (fun z _ => ((hgD z).sub (hpD z)).hasDerivWithinAt) (fun z hz => hqa z hz)
      (left_mem_Icc.2 (by linarith)) hx
    have h2 : g a - p a = 0 := by simp [hp]
    simp only [h2, sub_zero, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h3 : |x - a| ≤ l := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    calc K * l ^ (n + 1) * |x - a| ≤ K * l ^ (n + 1) * l := by gcongr
      _ = K * l ^ (n + 2) := by ring
      _ = K / s := by rw [eq_div_iff hs.ne', mul_assoc, mul_comm (l ^ (n + 2)), hsl, mul_one]
  set f : ℝ → ℝ := fun x => s * p x + K with hfdef
  have hfD : ∀ x, HasDerivAt f (s * q.eval x) x := fun x => ((hpD x).const_mul s).add_const K
  have hf1 : ∀ x ∈ Icc a (a + l), s * g x ≤ f x ∧ f x ≤ s * g x + 2 * K := by
    intro x hx
    have h1 := abs_le.1 (hdiff x hx)
    have h2 : s * (K / s) = K := by field_simp
    have h3 : s * (g x - p x) ≤ K := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1.2 hs.le
    have h4 : -K ≤ s * (g x - p x) := by
      rw [← h2, ← mul_neg]; exact mul_le_mul_of_nonneg_left h1.1 hs.le
    simp only [hfdef]
    constructor <;> nlinarith
  have hf0 : ∀ x ∈ Icc a (a + l), 0 ≤ f x := fun x hx => (mul_nonneg hs.le (h0 x)).trans (hf1 x hx).1
  have hmain : ∫ x in a..(a + l), |s * q.eval x| / (1 + f x) ^ 2 ≤ (n : ℝ) + 1 := by
    by_cases hq0 : q = 0
    · simp only [hq0, Polynomial.eval_zero, mul_zero, abs_zero, zero_div, intervalIntegral.integral_zero]
      positivity
    · have h1 := integral_pieces_le hfD (by fun_prop) q.roots.toFinset.card q.roots.toFinset a (a + l) le_rfl
        (by linarith) hf0 (fun x _ hx => by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
          exact (mul_eq_zero.1 hx).resolve_left hs.ne')
      refine h1.trans ?_
      have h2 : q.roots.toFinset.card ≤ n :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans hq)
      have h3 : (q.roots.toFinset.card : ℝ) ≤ n := by exact_mod_cast h2
      linarith
  have hgc : Continuous g := hg.continuous
  have hgdc : Continuous (deriv g) := hgd.continuous
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hfD x).continuousAt
  have hle : ∀ x ∈ Icc a (a + l), |deriv g x| / (1 + s * g x) ^ 2 ≤
      (1 + 2 * K) ^ 2 / s * (|s * q.eval x| / (1 + f x) ^ 2) + K * l ^ (n + 1) := by
    intro x hx
    have hsg : 0 ≤ s * g x := mul_nonneg hs.le (h0 x)
    have h1 : 1 + f x ≤ (1 + 2 * K) * (1 + s * g x) := by nlinarith [(hf1 x hx).2]
    have h2 : 0 < 1 + f x := by linarith [hf0 x hx]
    have h3 : |deriv g x| ≤ |q.eval x| + K * l ^ (n + 1) := by
      have := abs_sub_abs_le_abs_sub (deriv g x) (q.eval x)
      linarith [hqa x hx]
    have h4 : 1 / (1 + s * g x) ^ 2 ≤ (1 + 2 * K) ^ 2 / (1 + f x) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ h2.le h1 2
    have h5 : 1 / (1 + s * g x) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    have hKl : 0 ≤ K * l ^ (n + 1) := by positivity
    calc |deriv g x| / (1 + s * g x) ^ 2 ≤ (|q.eval x| + K * l ^ (n + 1)) * (1 / (1 + s * g x) ^ 2) := by
          rw [mul_one_div]; gcongr
      _ = |q.eval x| * (1 / (1 + s * g x) ^ 2) + K * l ^ (n + 1) * (1 / (1 + s * g x) ^ 2) := by ring
      _ ≤ |q.eval x| * ((1 + 2 * K) ^ 2 / (1 + f x) ^ 2) + K * l ^ (n + 1) * 1 := by gcongr
      _ = _ := by rw [abs_mul, abs_of_pos hs]; field_simp
  have hi1 : IntervalIntegrable (fun x => |deriv g x| / (1 + s * g x) ^ 2) volume a (a + l) := by
    refine (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_).intervalIntegrable _ _
    have := mul_nonneg hs.le (h0 x)
    positivity
  have hi2 : IntervalIntegrable (fun x => |s * q.eval x| / (1 + f x) ^ 2) volume a (a + l) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have := hf0 x hx
    positivity
  calc ∫ x in a..(a + l), |deriv g x| / (1 + s * g x) ^ 2
      ≤ ∫ x in a..(a + l), ((1 + 2 * K) ^ 2 / s * (|s * q.eval x| / (1 + f x) ^ 2) + K * l ^ (n + 1)) :=
        intervalIntegral.integral_mono_on (by linarith) hi1
          ((hi2.const_mul _).add intervalIntegrable_const) hle
    _ = (1 + 2 * K) ^ 2 / s * (∫ x in a..(a + l), |s * q.eval x| / (1 + f x) ^ 2) + l * (K * l ^ (n + 1)) := by
        rw [intervalIntegral.integral_add (hi2.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hal, smul_eq_mul]
    _ ≤ (1 + 2 * K) ^ 2 / s * ((n : ℝ) + 1) + K / s := by
        have : l * (K * l ^ (n + 1)) = K / s := by
          rw [eq_div_iff hs.ne']
          calc l * (K * l ^ (n + 1)) * s = K * (s * l ^ (n + 2)) := by ring
            _ = K := by rw [hsl, mul_one]
        rw [this]
        gcongr
    _ = _ := by ring

/-- `|g'| ≤ C g^{1/2}` for a function `g ≥ 0` with a bounded second derivative. -/
theorem sq_deriv_le {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h0 : ∀ x, 0 ≤ g x) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ x, |deriv (deriv g) x| ≤ K) (z : ℝ) : deriv g z ^ 2 ≤ 4 * K * g z := by
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := ((contDiff_infty_iff_deriv).1 hg).2
  have hgD : ∀ x, HasDerivAt g (deriv g x) x := fun x => ((hg.differentiable (by simp)) x).hasDerivAt
  have hgD2 : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x =>
    ((hgd.differentiable (by simp)) x).hasDerivAt
  have key : ∀ h : ℝ, g (z + h) ≤ g z + deriv g z * h + K * h ^ 2 := by
    intro h
    have hlip : ∀ x, |deriv g x - deriv g z| ≤ K * |x - z| := fun x =>
      (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y _ => (hgD2 y).hasDerivWithinAt)
        (fun y _ => hK y) (mem_univ z) (mem_univ x)
    have h1 := (convex_uIcc z (z + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => g x - deriv g z * x) (f' := fun x => deriv g x - deriv g z) (C := K * |h|)
      (fun y _ => by
        have := ((hgD y).fun_sub ((hasDerivAt_id y).const_mul (deriv g z))).hasDerivWithinAt (s := uIcc z (z + h))
        simpa using this)
      (fun y hy => (hlip y).trans (by
        have : |y - z| ≤ |h| := by simpa using abs_sub_left_of_mem_uIcc hy
        gcongr)) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at h1
    have h2 : K * |h| * |h| = K * h ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
    rw [h2] at h1
    have h3 := (abs_le.1 h1).2
    nlinarith
  have h1 := (h0 _).trans (key (-(deriv g z) / (2 * K)))
  have h2 : g z + deriv g z * (-(deriv g z) / (2 * K)) + K * (-(deriv g z) / (2 * K)) ^ 2 =
      g z - deriv g z ^ 2 / (4 * K) := by field_simp; ring
  rw [h2] at h1
  have h3 : deriv g z ^ 2 / (4 * K) ≤ g z := by linarith
  rw [div_le_iff₀ (by positivity)] at h3
  linarith

/-- All derivatives of a smooth function with compact support are bounded. -/
theorem exists_bound_iteratedDeriv (n : ℕ) : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
    ∃ K : ℝ, ∀ x, |iteratedDeriv n g x| ≤ K := by
  induction n with
  | zero =>
    intro g hg hc
    simpa using hc.exists_bound_of_continuous hg.continuous
  | succ n ih =>
    intro g hg hc
    rw [iteratedDeriv_succ']
    exact ih ((contDiff_infty_iff_deriv).1 hg).2 hc.deriv

theorem integral_steps_le {F : ℝ → ℝ} (hF : Continuous F) {a l B : ℝ} (hB : ∀ c, ∫ x in c..(c + l), F x ≤ B) (N : ℕ) :
    ∫ x in a..(a + N * l), F x ≤ N * B := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a (a + N * l))
      (hF.intervalIntegrable _ _)]
    have h1 : a + ((N + 1 : ℕ) : ℝ) * l = a + N * l + l := by push_cast; ring
    rw [h1]
    have h2 := hB (a + N * l)
    push_cast
    linarith

/-- The integral in the proof of Lemma 5.6. -/
theorem integral_slope_bound {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h0 : ∀ x, 0 ≤ g x) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y, R ≤ |y| → g y = 0) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ (0 : ℝ), (∫⁻ x, ENNReal.ofReal (|deriv g x| / (1 + s * g x) ^ 2)) ≤
      ENNReal.ofReal (C * (1 + s) ^ (-1 + 1 / (k : ℝ))) := by
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := ((contDiff_infty_iff_deriv).1 hg).2
  have hcs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun x hx => ?_
    by_contra hcon
    refine hx (hsupp x ?_)
    by_contra h
    exact hcon (abs_le.1 (not_le.1 h).le)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨K, hK⟩ := exists_bound_iteratedDeriv (n + 1) hgd hcs.deriv
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hd0 : ∀ y, R < |y| → deriv g y = 0 := by
    intro y hy
    have : g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds hy] with z hz
      exact hsupp z (le_of_lt hz)
    rw [this.deriv_eq]; simp
  set B : ℝ := (1 + 2 * K) ^ 2 * ((n : ℝ) + 1) + K with hB
  have hB0 : 0 ≤ B := by positivity
  have hI : Integrable fun x => |deriv g x| := (hgd.continuous.integrable_of_hasCompactSupport hcs.deriv).abs
  set I : ℝ := ∫ x, |deriv g x| with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  have hkk : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hkk2 : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hkk]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hkk1 : 0 ≤ 1 / ((n + 2 : ℕ) : ℝ) := by positivity
  set e : ℝ := -1 + 1 / ((n + 2 : ℕ) : ℝ) with he
  refine ⟨2 * I + 2 * ((2 * R + 3) * B), by positivity, fun s hs => ?_⟩
  have h1s : 0 < 1 + s := by linarith
  have hpe : 0 ≤ (1 + s) ^ e := Real.rpow_nonneg h1s.le _
  have hden : ∀ x, 1 ≤ (1 + s * g x) ^ 2 := fun x => one_le_pow₀ (by linarith [mul_nonneg hs (h0 x)])
  rcases le_total s 1 with hs1 | hs1
  · have h1 : (∫⁻ x, ENNReal.ofReal (|deriv g x| / (1 + s * g x) ^ 2)) ≤ ENNReal.ofReal I := by
      rw [hIdef, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => abs_nonneg _)]
      exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (div_le_self (abs_nonneg _) (hden x))
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (1 : ℝ) / 2 ≤ (1 + s) ^ e := by
      calc (1 : ℝ) / 2 ≤ (1 + s)⁻¹ := by rw [one_div]; exact inv_anti₀ h1s (by linarith)
        _ = (1 + s) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
        _ ≤ (1 + s) ^ e := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [he]; linarith)
    have h3 : 0 ≤ (2 * ((2 * R + 3) * B)) * (1 + s) ^ e := by positivity
    nlinarith
  · have hs0 : 0 < s := by linarith
    set l : ℝ := s ^ (-(1 / ((n + 2 : ℕ) : ℝ))) with hl
    have hl0 : 0 < l := Real.rpow_pos_of_pos hs0 _
    have hl1 : l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
    have hsl : s * l ^ (n + 2) = 1 := by
      rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      have : -(1 / ((n + 2 : ℕ) : ℝ)) * ((n + 2 : ℕ) : ℝ) = -1 := by field_simp
      rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hs0.ne']
    set F : ℝ → ℝ := fun x => |deriv g x| / (1 + s * g x) ^ 2 with hFdef
    have hFc : Continuous F := (hgd.continuous.abs).div (by have := hg.continuous; fun_prop) fun x => by
      have := hden x; positivity
    have hF0 : ∀ x, 0 ≤ F x := fun x => by have := hden x; positivity
    set N : ℕ := ⌈(2 * R + 2) / l⌉₊ with hN
    have hN1 : 2 * R + 2 ≤ N * l := by
      have := Nat.le_ceil ((2 * R + 2) / l)
      rwa [div_le_iff₀ hl0] at this
    have hN2 : (N : ℝ) ≤ (2 * R + 3) / l := by
      have h1 := (Nat.ceil_lt_add_one (a := (2 * R + 2) / l) (by positivity)).le
      have h2 : 1 ≤ 1 / l := by rw [le_div_iff₀ hl0]; linarith
      calc (N : ℝ) ≤ (2 * R + 2) / l + 1 := h1
        _ ≤ (2 * R + 2) / l + 1 / l := by linarith
        _ = _ := by ring
    have h1 := integral_steps_le hFc (a := -(R + 1)) (l := l) (B := B / s)
      (fun c => small_interval_bound hg h0 n hK hs0 hl0 hsl c) N
    have hab : -(R + 1) ≤ -(R + 1) + N * l := by nlinarith
    have h2 : (∫⁻ x, ENNReal.ofReal (F x)) = ENNReal.ofReal (∫ x in -(R + 1)..(-(R + 1) + N * l), F x) := by
      rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
        ((hFc.intervalIntegrable _ _).1) (ae_of_all _ hF0), ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Ioc (-(R + 1)) (-(R + 1) + N * l)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have : R < |x| := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with h | h
          · rw [lt_abs]; right; linarith
          · rw [lt_abs]; left; linarith
        simp [hFdef, hd0 x this]
    rw [h2]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    have h3 : l⁻¹ / s = s ^ e := by
      rw [hl, ← Real.rpow_neg hs0.le, neg_neg, he, add_comm, Real.rpow_add hs0, Real.rpow_neg_one, div_eq_inv_mul]
    have h4 : s ^ e ≤ 2 * (1 + s) ^ e := by
      have h5 : ((1 + s) / 2) ^ e = (1 + s) ^ e * 2 ^ (-e) := by
        rw [Real.div_rpow h1s.le (by norm_num), Real.rpow_neg (by norm_num)]; rfl
      have h6 : (2 : ℝ) ^ (-e) ≤ 2 := by
        calc (2 : ℝ) ^ (-e) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [he]; linarith)
          _ = 2 := Real.rpow_one 2
      calc s ^ e ≤ ((1 + s) / 2) ^ e :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by rw [he]; linarith)
        _ = (1 + s) ^ e * 2 ^ (-e) := h5
        _ ≤ (1 + s) ^ e * 2 := by gcongr
        _ = _ := by ring
    calc (N : ℝ) * (B / s) ≤ (2 * R + 3) / l * (B / s) := by gcongr
      _ = (2 * R + 3) * B * (l⁻¹ / s) := by ring
      _ = (2 * R + 3) * B * s ^ e := by rw [h3]
      _ ≤ (2 * R + 3) * B * (2 * (1 + s) ^ e) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hI0 hpe]

end GasFollowsEuler
