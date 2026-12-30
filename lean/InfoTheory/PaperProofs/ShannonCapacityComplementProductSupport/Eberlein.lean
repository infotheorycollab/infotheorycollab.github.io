import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Lemma 4: Three-Regime Non-Asymptotic Eberlein Bounds (`lem:eberlein-bounds`)

Also provides the reusable `alternating_sum_bounds` helper (used in both Lemma 4 and Lemma 2).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

/-! ## Reusable Alternating Sum & Product Helpers -/

/-- For a nonnegative sequence `a` vanishing below `u₀` and decaying by factor `c ∈ [0, 1]`
on `[u₀, n]`, the alternating sum `S = (-1)^{u₀} ∑_{u=0}^n (-1)^u a u` satisfies
`(1 - c) * a u₀ ≤ S ≤ a u₀`. -/
theorem alternating_sum_bounds (a : ℕ → ℝ) (u₀ n : ℕ) (c : ℝ)
    (hu₀ : u₀ ≤ n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hzero : ∀ u < u₀, a u = 0)
    (hnn : ∀ u ≤ n, 0 ≤ a u)
    (hdec : ∀ u, u₀ ≤ u → u < n → a (u + 1) ≤ c * a u) :
    (1 - c) * a u₀ ≤ (-1 : ℝ) ^ u₀ * (∑ u ∈ Finset.range (n + 1), (-1 : ℝ) ^ u * a u) ∧
    (-1 : ℝ) ^ u₀ * (∑ u ∈ Finset.range (n + 1), (-1 : ℝ) ^ u * a u) ≤ a u₀ := by
  -- Reindex sum to start at u₀: S = ∑ k ∈ range (n - u₀ + 1), (-1)^k * a (u₀ + k)
  have hreindex : (-1 : ℝ) ^ u₀ * (∑ u ∈ Finset.range (n + 1), (-1 : ℝ) ^ u * a u) =
      ∑ k ∈ Finset.range (n - u₀ + 1), (-1 : ℝ) ^ k * a (u₀ + k) := by
    rw [Finset.mul_sum]
    have hsplit : Finset.range (n + 1) = Finset.range u₀ ∪ Finset.Ico u₀ (n + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range u₀) (Finset.Ico u₀ (n + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst : ∑ u ∈ Finset.range u₀, (-1 : ℝ) ^ u₀ * ((-1 : ℝ) ^ u * a u) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [hzero u (Finset.mem_range.mp hu)]; ring
    rw [hfirst, zero_add]
    refine Finset.sum_bij (fun u _ => u - u₀) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_Ico, Finset.mem_range] at hu ⊢; omega
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_Ico] at hu₁ hu₂; omega
    · intro k hk
      refine ⟨u₀ + k, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro u hu
      simp only [Finset.mem_Ico] at hu
      have hu_eq : u₀ + (u - u₀) = u := by omega
      rw [hu_eq, ← mul_assoc, ← pow_add]
      have hpow : (-1 : ℝ) ^ (u₀ + u) = (-1 : ℝ) ^ (u - u₀) := by
        have : u₀ + u = (u - u₀) + 2 * u₀ := by omega
        rw [this, pow_add, pow_mul]
        norm_num
      rw [hpow]
  rw [hreindex]
  -- Prove by induction on m = n - u₀ that for any decreasing nonnegative b:
  -- b 0 - b 1 ≤ ∑_{k=0}^m (-1)^k b k ≤ b 0 (for m ≥ 1), and equals b 0 for m = 0.
  have haux : ∀ (m : ℕ) (b : ℕ → ℝ),
      (∀ k ≤ m, 0 ≤ b k) →
      (∀ k < m, b (k + 1) ≤ b k) →
      (if m = 0 then b 0 else b 0 - b 1) ≤ ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * b k ∧
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * b k ≤ b 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro b hb_nn hb_dec
      rcases m with _ | m'
      · simp
      · rcases m' with _ | m''
        · simp [Finset.sum_range_succ]
          linarith [hb_nn 1 (by omega)]
        · -- m = m'' + 2: peel off first two terms b 0 - b 1
          have hpeel : ∑ k ∈ Finset.range (m'' + 2 + 1), (-1 : ℝ) ^ k * b k =
              b 0 - b 1 + ∑ k ∈ Finset.range (m'' + 1), (-1 : ℝ) ^ k * b (k + 2) := by
            have h1 : ∀ N (f : ℕ → ℝ),
                ∑ k ∈ Finset.range (N + 2), f k = f 0 + f 1 + ∑ k ∈ Finset.range N, f (k + 2) := by
              intro N f
              induction N with
              | zero => simp [Finset.sum_range_succ]
              | succ N ihN =>
                rw [Finset.sum_range_succ, ihN, Finset.sum_range_succ]; ring
            rw [h1 (m'' + 1) (fun k => (-1 : ℝ) ^ k * b k)]
            have h2 : ∑ k ∈ Finset.range (m'' + 1), (-1 : ℝ) ^ (k + 2) * b (k + 2) =
                ∑ k ∈ Finset.range (m'' + 1), (-1 : ℝ) ^ k * b (k + 2) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [pow_add]; norm_num
            rw [h2]; norm_num; ring
          have hrec := ih m'' (by omega) (fun k => b (k + 2))
            (fun k hk => hb_nn (k + 2) (by omega))
            (fun k hk => hb_dec (k + 2) (by omega))
          have htail_nn : 0 ≤ ∑ k ∈ Finset.range (m'' + 1), (-1 : ℝ) ^ k * b (k + 2) := by
            refine le_trans ?_ hrec.1
            split_ifs with hm''
            · exact hb_nn 2 (by omega)
            · linarith [hb_dec 2 (by omega)]
          have htail_le : ∑ k ∈ Finset.range (m'' + 1), (-1 : ℝ) ^ k * b (k + 2) ≤ b 2 := hrec.2
          rw [hpeel]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          constructor
          · linarith
          · linarith [hb_dec 1 (by omega)]
  have hb_nn : ∀ k ≤ n - u₀, 0 ≤ a (u₀ + k) := fun k hk => hnn (u₀ + k) (by omega)
  have hb_dec : ∀ k < n - u₀, a (u₀ + (k + 1)) ≤ a (u₀ + k) := fun k hk => by
    have h1 := hdec (u₀ + k) (by omega) (by omega)
    have h2 : c * a (u₀ + k) ≤ a (u₀ + k) := by nlinarith [hb_nn k (by omega)]
    simpa [Nat.add_assoc] using h1.trans h2
  have hres := haux (n - u₀) (fun k => a (u₀ + k)) hb_nn hb_dec
  refine ⟨?_, hres.2⟩
  refine le_trans ?_ hres.1
  split_ifs with hm
  · simp only [add_zero]; nlinarith [hnn u₀ hu₀]
  · simp only [add_zero]
    have h1 : a (u₀ + 1) ≤ c * a u₀ := hdec u₀ le_rfl (by omega)
    linarith

/-- Product monotonicity for nonneg reals. -/
private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a t)
    have hale := hfg a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have htle : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg ht0
    exact mul_le_mul hale (ih ht0 htle) hprod_nn (ha0.trans hale)

/-- Product `≤ 1` for reals in `[0, 1]`. -/
private lemma prod_le_one_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nn s f (fun _ => 1) hf0 hf1

/-- Bernoulli-type product lower bound: if `∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1`, then
`1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hih := ih ht0 ht1
    nlinarith

/-- Product of ratios `∏ a ∈ range m, (A - a) / (B - a)` equals `choose A m / choose B m`
when `m ≤ A` and `m ≤ B`. -/
lemma choose_div_choose_eq_prod (A B m : ℕ) (hB : m ≤ B) :
    (Nat.choose A m : ℝ) / (Nat.choose B m : ℝ) =
      ∏ a ∈ Finset.range m, ((A - a : ℕ) : ℝ) / ((B - a : ℕ) : ℝ) := by
  have hdesc : ∀ n, (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) =
      ∏ a ∈ Finset.range m, ((n - a : ℕ) : ℝ) := by
    intro n
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n m
    have h2 : (Nat.descFactorial n m : ℝ) = ∏ a ∈ Finset.range m, ((n - a : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      rfl
    rw [← h2, h1]
    push_cast
    ring
  have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hBpos : (Nat.choose B m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hB).ne'
  rw [Finset.prod_div_distrib, ← hdesc A, ← hdesc B]
  field_simp [hmf, hBpos]

/-- `2^u / u! ≤ 2` for all `u : ℕ`. -/
lemma two_pow_div_factorial_le_two (u : ℕ) : (2 : ℝ) ^ u / (Nat.factorial u : ℝ) ≤ 2 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos u))]
  have h : 2 ^ u ≤ 2 * Nat.factorial u := by
    induction u with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | n'
      · norm_num
      · rw [pow_succ, Nat.factorial_succ]
        have : 2 ≤ n' + 2 := by omega
        calc 2 ^ (n' + 1) * 2 ≤ (2 * Nat.factorial (n' + 1)) * 2 := Nat.mul_le_mul_right 2 ih
          _ ≤ (2 * Nat.factorial (n' + 1)) * (n' + 2) := Nat.mul_le_mul_left _ this
          _ = 2 * ((n' + 2) * Nat.factorial (n' + 1)) := by ring
  exact_mod_cast h

/-- `choose t u ≤ k^u / u!` for `t ≤ k`. -/
lemma choose_le_pow_div_factorial (t k u : ℕ) (htk : t ≤ k) :
    (Nat.choose t u : ℝ) ≤ (k : ℝ) ^ u / (Nat.factorial u : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos u))]
  have h : Nat.choose t u * Nat.factorial u ≤ k ^ u := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    calc Nat.descFactorial t u ≤ t ^ u := Nat.descFactorial_le_pow t u
      _ ≤ k ^ u := Nat.pow_le_pow_left htk u
  exact_mod_cast h

/-! ## Core Term Ratio Lemma for Eberlein Polynomials -/

/-- Exact integer identity for consecutive Eberlein terms `T u = choose t u * choose (k-t) (s-u) * choose (r-k-t) (s-u)`. -/
private lemma eberlein_term_step (r k t s u : ℕ)
    (hu : u < min t s) (hkt : t ≤ k) (hrkt : k + t ≤ r) (hs_ge : u + (k - t) ≥ s → True) :
    let T := fun j => Nat.choose t j * Nat.choose (k - t) (s - j) * Nat.choose (r - k - t) (s - j)
    u + 1 ≤ s → s - u ≤ k - t → s - u ≤ r - k - t →
    T (u + 1) * ((u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1)))) =
      T u * ((t - u) * (s - u) * (s - u)) := by
  intro T hu1 h1 h2
  have hsu_pos : 1 ≤ s - u := by omega
  have hsu_eq : s - u = (s - (u + 1)) + 1 := by omega
  have hc1 : Nat.choose t (u + 1) * (u + 1) = Nat.choose t u * (t - u) :=
    Nat.choose_succ_right_eq t u
  have hc2 : Nat.choose (k - t) (s - u) * (s - u) =
      Nat.choose (k - t) (s - (u + 1)) * ((k - t) - (s - (u + 1))) := by
    conv_lhs => rw [hsu_eq]
    exact Nat.choose_succ_right_eq (k - t) (s - (u + 1))
  have hc3 : Nat.choose (r - k - t) (s - u) * (s - u) =
      Nat.choose (r - k - t) (s - (u + 1)) * ((r - k - t) - (s - (u + 1))) := by
    conv_lhs => rw [hsu_eq]
    exact Nat.choose_succ_right_eq (r - k - t) (s - (u + 1))
  dsimp only [T]
  calc (Nat.choose t (u + 1) * Nat.choose (k - t) (s - (u + 1)) * Nat.choose (r - k - t) (s - (u + 1))) *
        ((u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))))
      = (Nat.choose t (u + 1) * (u + 1)) *
        (Nat.choose (k - t) (s - (u + 1)) * ((k - t) - (s - (u + 1)))) *
        (Nat.choose (r - k - t) (s - (u + 1)) * ((r - k - t) - (s - (u + 1)))) := by ring
    _ = (Nat.choose t u * (t - u)) *
        (Nat.choose (k - t) (s - u) * (s - u)) *
        (Nat.choose (r - k - t) (s - u) * (s - u)) := by rw [hc1, ← hc2, ← hc3]
    _ = (Nat.choose t u * Nat.choose (k - t) (s - u) * Nat.choose (r - k - t) (s - u)) *
        ((t - u) * (s - u) * (s - u)) := by ring

/-! ## Lemma 4 (`lem:eberlein-bounds`): Three-Regime Eberlein Bounds -/

/-- **Lemma 4(1) (`eq:eb-sub`)**: Subdiagonal Eberlein bound (`t + s ≤ k`). -/
theorem eberlein_subdiagonal (r k t s : ℕ)
    (hk : 3 ≤ k) (hr : 2 * k + 2 * k ^ 3 ≤ r)
    (ht1 : 1 ≤ t) (hs1 : 1 ≤ s) (hts : t + s ≤ k) :
    (1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
        ((Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ)) ≤
      normEberlein r k t s ∧
    normEberlein r k t s ≤
      (Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ) := by
  have hk3_ge : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hr2k_pos : (0 : ℝ) < (r : ℝ) - 2 * (k : ℝ) := by
    have hlt : 2 * (k : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 2 * k < r)
    linarith
  have hks_pos : (0 : ℝ) < Nat.choose k s :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrks_pos : (0 : ℝ) < Nat.choose (r - k) s :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hvs_pos : 0 < johnsonValency r k s := mul_pos hks_pos hrks_pos
  let T : ℕ → ℝ := fun u =>
    (Nat.choose t u : ℝ) * (Nat.choose (k - t) (s - u) : ℝ) * (Nat.choose (r - k - t) (s - u) : ℝ)
  have hT_dec : ∀ u, 0 ≤ u → u < min t s →
      T (u + 1) ≤ ((k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) * T u := by
    intro u _ hu
    have hstep := eberlein_term_step r k t s u hu (by omega) (by omega) (fun _ => trivial)
      (by omega) (by omega) (by omega)
    have hstepR : T (u + 1) * (((u + 1) * ((k - t) - (s - (u + 1))) *
        ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) =
        T u * (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) := by
      dsimp only [T]; exact_mod_cast hstep
    have hden_ge : ((r : ℝ) - 2 * (k : ℝ)) ≤
        (((u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) := by
      have h1 : 1 ≤ u + 1 := by omega
      have h2 : 1 ≤ (k - t) - (s - (u + 1)) := by omega
      have h3 : r - 2 * k ≤ (r - k - t) - (s - (u + 1)) := by omega
      have hnat : r - 2 * k ≤ (u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) := by
        calc r - 2 * k = 1 * 1 * (r - 2 * k) := by ring
          _ ≤ (u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hcast : ((r - 2 * k : ℕ) : ℝ) = (r : ℝ) - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hnat
    have hnum_le : (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hnat : (t - u) * (s - u) * (s - u) ≤ k ^ 3 := by
        rw [pow_three]
        calc (t - u) * (s - u) * (s - u) = (t - u) * ((s - u) * (s - u)) := mul_assoc _ _ _
          _ ≤ k * (k * k) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      exact_mod_cast hnat
    have hTnn : 0 ≤ T (u + 1) := by dsimp only [T]; positivity
    have hTunn : 0 ≤ T u := by dsimp only [T]; positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2k_pos]
    calc T (u + 1) * ((r : ℝ) - 2 * (k : ℝ))
        ≤ T (u + 1) * (((u + 1) * ((k - t) - (s - (u + 1))) *
            ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hden_ge hTnn
      _ = T u * (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) := hstepR
      _ ≤ T u * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hnum_le hTunn
      _ = (k : ℝ) ^ 3 * T u := mul_comm _ _
  have hc1 : (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one hr2k_pos]
    have hR : 2 * (k : ℝ) + (k : ℝ) ^ 3 ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 * k + k ^ 3 ≤ r)
    linarith
  have halt := alternating_sum_bounds T 0 (min t s) ((k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)))
    (Nat.zero_le _) (by positivity) hc1 (fun u hu => by omega)
    (fun u _ => by dsimp only [T]; positivity) hT_dec
  have heb_eq : eberlein r k t s = ∑ u ∈ Finset.range (min t s + 1), (-1 : ℝ) ^ u * T u := by
    unfold eberlein; refine Finset.sum_congr rfl fun u _ => by dsimp only [T]; ring
  simp only [pow_zero, one_mul, ← heb_eq] at halt
  have hT0 : T 0 = (Nat.choose (k - t) s : ℝ) * (Nat.choose (r - k - t) s : ℝ) := by
    simp [T]
  -- Ratio bound: 1 - t*s / (r - 2k) ≤ choose (r-k-t) s / choose (r-k) s ≤ 1
  have hratio_eq := choose_div_choose_eq_prod (r - k - t) (r - k) s (by omega)
  have hratio_le : (Nat.choose (r - k - t) s : ℝ) / (Nat.choose (r - k) s : ℝ) ≤ 1 := by
    rw [hratio_eq]
    refine prod_le_one_nn _ _ (fun a _ => by positivity) (fun a ha => ?_)
    have ha' : a < s := Finset.mem_range.mp ha
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (by omega : r - k - t - a ≤ r - k - a)
  have hratio_ge : 1 - (t : ℝ) * (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ)) ≤
      (Nat.choose (r - k - t) s : ℝ) / (Nat.choose (r - k) s : ℝ) := by
    rw [hratio_eq]
    have hterm : ∀ a ∈ Finset.range s,
        ((r - k - t - a : ℕ) : ℝ) / ((r - k - a : ℕ) : ℝ) =
          1 - (t : ℝ) / ((r - k - a : ℕ) : ℝ) := by
      intro a ha
      have ha' : a < s := Finset.mem_range.mp ha
      have hpos : (0 : ℝ) < ((r - k - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((r - k - t - a : ℕ) : ℝ) = ((r - k - a : ℕ) : ℝ) - (t : ℝ) := by
        have : r - k - t - a + t = r - k - a := by omega
        have hR : ((r - k - t - a : ℕ) : ℝ) + (t : ℝ) = ((r - k - a : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hsub, sub_div, div_self hpos.ne']
    rw [Finset.prod_congr rfl hterm]
    have hbern := one_sub_sum_le_prod_one_sub (Finset.range s)
      (fun a => (t : ℝ) / ((r - k - a : ℕ) : ℝ))
      (fun a _ => by positivity)
      (fun a ha => by
        have ha' : a < s := Finset.mem_range.mp ha
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : t ≤ r - k - a))
    refine le_trans ?_ hbern
    have hsum_le : ∑ a ∈ Finset.range s, (t : ℝ) / ((r - k - a : ℕ) : ℝ) ≤
        (t : ℝ) * (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ)) := by
      calc ∑ a ∈ Finset.range s, (t : ℝ) / ((r - k - a : ℕ) : ℝ)
          ≤ ∑ _a ∈ Finset.range s, (t : ℝ) / ((r : ℝ) - 2 * (k : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha' : a < s := Finset.mem_range.mp ha
            refine div_le_div_of_nonneg_left (by positivity) hr2k_pos ?_
            have hnat : r - 2 * k ≤ r - k - a := by omega
            have hcast : ((r - 2 * k : ℕ) : ℝ) = (r : ℝ) - 2 * (k : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [← hcast]; exact_mod_cast hnat
        _ = (s : ℝ) * ((t : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) := by simp
        _ = (t : ℝ) * (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ)) := by ring
    linarith
  -- Combine
  have hnorm_eq : normEberlein r k t s = eberlein r k t s / johnsonValency r k s := rfl
  have hT0_div : T 0 / johnsonValency r k s =
      ((Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ)) *
        ((Nat.choose (r - k - t) s : ℝ) / (Nat.choose (r - k) s : ℝ)) := by
    rw [hT0, johnsonValency]; ring
  constructor
  · have h1 : (1 - (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) * (T 0 / johnsonValency r k s) ≤
        normEberlein r k t s := by
      rw [hnorm_eq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right halt.1 hvs_pos.le
    rw [hT0_div] at h1
    have h2 : 1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) ≤
        (1 - (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
          (1 - (t : ℝ) * (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) := by
      have hts_le : (t : ℝ) * (s : ℝ) ≤ (k : ℝ) ^ 3 := by
        have hnat : t * s ≤ k ^ 3 := by
          rw [pow_three]
          calc t * s ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
            _ = 1 * (k * k) := (one_mul _).symm
            _ ≤ k * (k * k) := Nat.mul_le_mul_right _ (by omega)
        exact_mod_cast hnat
      set x := (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))
      set y := (t : ℝ) * (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))
      have hx_nn : 0 ≤ x := by positivity
      have hy_nn : 0 ≤ y := by positivity
      have hy_le : y ≤ x := div_le_div_of_nonneg_right hts_le hr2k_pos.le
      have h2x : 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) = 2 * x := by dsimp only [x]; ring
      rw [h2x]
      nlinarith [mul_nonneg hx_nn hy_nn]
    have hcoeff_nn : 0 ≤ 1 - (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) := by linarith
    have hchoose_nn : 0 ≤ (Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ) := by positivity
    calc (1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
            ((Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ))
        ≤ (1 - (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
            (1 - (t : ℝ) * (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) *
            ((Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hchoose_nn
      _ ≤ (1 - (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
            (((Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ)) *
              ((Nat.choose (r - k - t) s : ℝ) / (Nat.choose (r - k) s : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hratio_ge (mul_nonneg hcoeff_nn hchoose_nn)
          linarith
      _ ≤ normEberlein r k t s := h1
  · calc normEberlein r k t s
        ≤ T 0 / johnsonValency r k s := div_le_div_of_nonneg_right halt.2 hvs_pos.le
      _ = ((Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ)) *
            ((Nat.choose (r - k - t) s : ℝ) / (Nat.choose (r - k) s : ℝ)) := hT0_div
      _ ≤ ((Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = (Nat.choose (k - t) s : ℝ) / (Nat.choose k s : ℝ) := mul_one _

/-- **Lemma 4(2) (`eq:eb-diag`)**: Diagonal Eberlein bound (`t + s = k + 1`). -/
theorem eberlein_diagonal (r k t s : ℕ)
    (hk : 3 ≤ k) (hr : 2 * k + 2 * k ^ 3 ≤ r)
    (ht1 : 1 ≤ t) (hs1 : 1 ≤ s) (hts : t + s = k + 1) :
    (1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
        ((t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ)))) ≤
      -normEberlein r k t s ∧
    -normEberlein r k t s ≤
      (t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ))) := by
  have hk3_ge : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hr2k_pos : (0 : ℝ) < (r : ℝ) - 2 * (k : ℝ) := by
    have hlt : 2 * (k : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 2 * k < r)
    linarith
  have hrk_pos : (0 : ℝ) < (r : ℝ) - (k : ℝ) := by linarith
  have hks_pos : (0 : ℝ) < Nat.choose k s :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrks_pos : (0 : ℝ) < Nat.choose (r - k) s :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hvs_pos : 0 < johnsonValency r k s := mul_pos hks_pos hrks_pos
  let T : ℕ → ℝ := fun u =>
    (Nat.choose t u : ℝ) * (Nat.choose (k - t) (s - u) : ℝ) * (Nat.choose (r - k - t) (s - u) : ℝ)
  have hT0 : T 0 = 0 := by
    dsimp only [T]
    simp only [Nat.sub_zero]
    have hgt : k - t < s := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  have hT1 : T 1 = (t : ℝ) * (Nat.choose (r - k - t) (s - 1) : ℝ) := by
    dsimp only [T]
    have heq : k - t = s - 1 := by omega
    rw [heq, Nat.choose_one_right, Nat.choose_self]; simp
  have hT_dec : ∀ u, 1 ≤ u → u < min t s →
      T (u + 1) ≤ ((k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ)))) * T u := by
    intro u hu1 hu
    have hstep := eberlein_term_step r k t s u hu (by omega) (by omega) (fun _ => trivial)
      (by omega) (by omega) (by omega)
    have hstepR : T (u + 1) * (((u + 1) * ((k - t) - (s - (u + 1))) *
        ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) =
        T u * (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) := by
      dsimp only [T]; exact_mod_cast hstep
    have hden_ge : 2 * ((r : ℝ) - 2 * (k : ℝ)) ≤
        (((u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) := by
      have h1 : 2 ≤ u + 1 := by omega
      have h2 : 1 ≤ (k - t) - (s - (u + 1)) := by omega
      have h3 : r - 2 * k ≤ (r - k - t) - (s - (u + 1)) := by omega
      have hnat : 2 * (r - 2 * k) ≤ (u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) := by
        calc 2 * (r - 2 * k) = 2 * 1 * (r - 2 * k) := by ring
          _ ≤ (u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hcast : ((2 * (r - 2 * k) : ℕ) : ℝ) = 2 * ((r : ℝ) - 2 * (k : ℝ)) := by
        push_cast [Nat.cast_sub (by omega : 2 * k ≤ r)]; ring
      rw [← hcast]; exact_mod_cast hnat
    have hnum_le : (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hnat : (t - u) * (s - u) * (s - u) ≤ k ^ 3 := by
        rw [pow_three]
        calc (t - u) * (s - u) * (s - u) = (t - u) * ((s - u) * (s - u)) := mul_assoc _ _ _
          _ ≤ k * (k * k) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      exact_mod_cast hnat
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc T (u + 1) * (2 * ((r : ℝ) - 2 * (k : ℝ)))
        ≤ T (u + 1) * (((u + 1) * ((k - t) - (s - (u + 1))) *
            ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hden_ge (by dsimp only [T]; positivity)
      _ = T u * (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) := hstepR
      _ ≤ T u * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hnum_le (by dsimp only [T]; positivity)
      _ = (k : ℝ) ^ 3 * T u := mul_comm _ _
  have hc1 : (k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hR : 2 * (k : ℝ) + (k : ℝ) ^ 3 ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 * k + k ^ 3 ≤ r)
    linarith
  have halt := alternating_sum_bounds T 1 (min t s) ((k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ))))
    (by omega) (by positivity) hc1 (fun u hu => by rw [Nat.lt_one_iff.mp hu]; exact hT0)
    (fun u _ => by dsimp only [T]; positivity) hT_dec
  have heb_eq : eberlein r k t s = ∑ u ∈ Finset.range (min t s + 1), (-1 : ℝ) ^ u * T u := by
    unfold eberlein; refine Finset.sum_congr rfl fun u _ => by dsimp only [T]; ring
  simp only [pow_one, neg_one_mul, ← heb_eq] at halt
  -- Ratio identity: choose (r-k-t) (s-1) / choose (r-k) s = (s / (r-k)) * choose (r-k-t) (s-1) / choose (r-k-1) (s-1)
  have hcho_step : (Nat.choose (r - k) s : ℝ) * (s : ℝ) =
      ((r : ℝ) - (k : ℝ)) * (Nat.choose (r - k - 1) (s - 1) : ℝ) := by
    have hs_eq : s = (s - 1) + 1 := by omega
    have hrk_eq : r - k = (r - k - 1) + 1 := by omega
    have hnat : (r - k) * Nat.choose (r - k - 1) (s - 1) = Nat.choose (r - k) s * s := by
      conv_lhs => rw [hrk_eq]
      conv_rhs => rw [hrk_eq, hs_eq]
      exact Nat.add_one_mul_choose_eq (r - k - 1) (s - 1)
    have hR : ((r - k : ℕ) : ℝ) * (Nat.choose (r - k - 1) (s - 1) : ℝ) =
        (Nat.choose (r - k) s : ℝ) * (s : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : k ≤ r)] at hR
    exact hR.symm
  have hratio_split : (Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k) s : ℝ) =
      ((s : ℝ) / ((r : ℝ) - (k : ℝ))) *
        ((Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k - 1) (s - 1) : ℝ)) := by
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < Nat.choose (r - k - 1) (s - 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    field_simp [hrks_pos.ne', hrk_pos.ne', hpos2.ne']
    nlinarith [hcho_step]
  have hprod_eq := choose_div_choose_eq_prod (r - k - t) (r - k - 1) (s - 1) (by omega)
  have hprod_le : (Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k - 1) (s - 1) : ℝ) ≤ 1 := by
    rw [hprod_eq]
    refine prod_le_one_nn _ _ (fun a _ => by positivity) (fun a ha => ?_)
    have ha' : a < s - 1 := Finset.mem_range.mp ha
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (by omega : r - k - t - a ≤ r - k - 1 - a)
  have hprod_ge : 1 - (k : ℝ) ^ 2 / ((r : ℝ) - 2 * (k : ℝ)) ≤
      (Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k - 1) (s - 1) : ℝ) := by
    rw [hprod_eq]
    have hterm : ∀ a ∈ Finset.range (s - 1),
        ((r - k - t - a : ℕ) : ℝ) / ((r - k - 1 - a : ℕ) : ℝ) =
          1 - ((t - 1 : ℕ) : ℝ) / ((r - k - 1 - a : ℕ) : ℝ) := by
      intro a ha
      have ha' : a < s - 1 := Finset.mem_range.mp ha
      have hpos : (0 : ℝ) < ((r - k - 1 - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((r - k - t - a : ℕ) : ℝ) = ((r - k - 1 - a : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) := by
        have : r - k - t - a + (t - 1) = r - k - 1 - a := by omega
        have hR : ((r - k - t - a : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) = ((r - k - 1 - a : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      rw [hsub, sub_div, div_self hpos.ne']
    rw [Finset.prod_congr rfl hterm]
    have hbern := one_sub_sum_le_prod_one_sub (Finset.range (s - 1))
      (fun a => ((t - 1 : ℕ) : ℝ) / ((r - k - 1 - a : ℕ) : ℝ))
      (fun a _ => by positivity)
      (fun a ha => by
        have ha' : a < s - 1 := Finset.mem_range.mp ha
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : t - 1 ≤ r - k - 1 - a))
    refine le_trans ?_ hbern
    have hsum_le : ∑ a ∈ Finset.range (s - 1), ((t - 1 : ℕ) : ℝ) / ((r - k - 1 - a : ℕ) : ℝ) ≤
        (k : ℝ) ^ 2 / ((r : ℝ) - 2 * (k : ℝ)) := by
      calc ∑ a ∈ Finset.range (s - 1), ((t - 1 : ℕ) : ℝ) / ((r - k - 1 - a : ℕ) : ℝ)
          ≤ ∑ _a ∈ Finset.range (s - 1), (k : ℝ) / ((r : ℝ) - 2 * (k : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha' : a < s - 1 := Finset.mem_range.mp ha
            refine div_le_div₀ (by positivity) (by exact_mod_cast (by omega : t - 1 ≤ k)) hr2k_pos ?_
            have hnat : r - 2 * k ≤ r - k - 1 - a := by omega
            have hcast : ((r - 2 * k : ℕ) : ℝ) = (r : ℝ) - 2 * (k : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [← hcast]; exact_mod_cast hnat
        _ = ((s - 1 : ℕ) : ℝ) * ((k : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) := by simp
        _ ≤ (k : ℝ) * ((k : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s - 1 ≤ k)) (by positivity)
        _ = (k : ℝ) ^ 2 / ((r : ℝ) - 2 * (k : ℝ)) := by ring
    linarith
  have hT1_div : T 1 / johnsonValency r k s =
      ((t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ)))) *
        ((Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k - 1) (s - 1) : ℝ)) := by
    rw [hT1, johnsonValency]
    have h1 : (t : ℝ) * (Nat.choose (r - k - t) (s - 1) : ℝ) /
        ((Nat.choose k s : ℝ) * (Nat.choose (r - k) s : ℝ)) =
        ((t : ℝ) / (Nat.choose k s : ℝ)) *
          ((Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k) s : ℝ)) := by ring
    rw [h1, hratio_split]
    field_simp [hks_pos.ne', hrk_pos.ne', (Nat.cast_pos.mpr (Nat.choose_pos (by omega : s - 1 ≤ r - k - 1))).ne']
  have hneg_norm : -normEberlein r k t s = (-eberlein r k t s) / johnsonValency r k s := by
    unfold normEberlein; ring
  constructor
  · have h1 : (1 - (k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ)))) * (T 1 / johnsonValency r k s) ≤
        -normEberlein r k t s := by
      rw [hneg_norm, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right halt.1 hvs_pos.le
    rw [hT1_div] at h1
    have h2 : 1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) ≤
        (1 - (k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ)))) *
          (1 - (k : ℝ) ^ 2 / ((r : ℝ) - 2 * (k : ℝ))) := by
      have hk2_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
        have : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast this
      set x := (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))
      set y := (k : ℝ) ^ 2 / ((r : ℝ) - 2 * (k : ℝ))
      have hx : 0 ≤ x := by positivity
      have hy : y ≤ x := div_le_div_of_nonneg_right hk2_le hr2k_pos.le
      have hy0 : 0 ≤ y := by positivity
      have hx2 : (k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ))) = x / 2 := by
        dsimp only [x]; field_simp [hr2k_pos.ne']
      have h2x : 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) = 2 * x := by dsimp only [x]; ring
      rw [hx2, h2x]
      nlinarith [mul_nonneg hx hy0]
    have hcoeff_nn : 0 ≤ 1 - (k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ))) := by linarith
    have hfac_nn : 0 ≤ (t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ))) := by positivity
    calc (1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
            ((t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ))))
        ≤ (1 - (k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ)))) *
            (1 - (k : ℝ) ^ 2 / ((r : ℝ) - 2 * (k : ℝ))) *
            ((t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ)))) :=
          mul_le_mul_of_nonneg_right h2 hfac_nn
      _ ≤ (1 - (k : ℝ) ^ 3 / (2 * ((r : ℝ) - 2 * (k : ℝ)))) *
            (((t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ)))) *
              ((Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k - 1) (s - 1) : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hprod_ge (mul_nonneg hcoeff_nn hfac_nn)
          linarith
      _ ≤ -normEberlein r k t s := h1
  · calc -normEberlein r k t s
        ≤ T 1 / johnsonValency r k s := by
          rw [hneg_norm]; exact div_le_div_of_nonneg_right halt.2 hvs_pos.le
      _ = ((t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ)))) *
            ((Nat.choose (r - k - t) (s - 1) : ℝ) / (Nat.choose (r - k - 1) (s - 1) : ℝ)) := hT1_div
      _ ≤ ((t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ)))) * 1 :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (t : ℝ) * (s : ℝ) / ((Nat.choose k s : ℝ) * ((r : ℝ) - (k : ℝ))) := mul_one _

/-- **Lemma 4(3) (`eq:eb-sup`)**: Superdiagonal Eberlein bound (`t + s ≥ k + 2`). -/
theorem eberlein_superdiagonal (r k t s : ℕ)
    (hk : 3 ≤ k) (hr : 2 * k + 2 * k ^ 3 ≤ r)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hs1 : 1 ≤ s) (hsk : s ≤ k) (hts : k + 2 ≤ t + s) :
    let u₀ := t + s - k
    |normEberlein r k t s| ≤
      2 * (k : ℝ) ^ (2 * u₀) / ((Nat.choose k s : ℝ) * (r : ℝ) ^ u₀) := by
  intro u₀
  have hu₀_ge : 2 ≤ u₀ := by omega
  have hu₀_le : u₀ ≤ min t s := by omega
  have hk3_ge : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hr2k_pos : (0 : ℝ) < (r : ℝ) - 2 * (k : ℝ) := by
    have hlt : 2 * (k : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 2 * k < r)
    linarith
  have hks_pos : (0 : ℝ) < Nat.choose k s := Nat.cast_pos.mpr (Nat.choose_pos hsk)
  have hrks_pos : (0 : ℝ) < Nat.choose (r - k) s := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hvs_pos : 0 < johnsonValency r k s := mul_pos hks_pos hrks_pos
  let T : ℕ → ℝ := fun u =>
    (Nat.choose t u : ℝ) * (Nat.choose (k - t) (s - u) : ℝ) * (Nat.choose (r - k - t) (s - u) : ℝ)
  have hT_zero : ∀ u < u₀, T u = 0 := by
    intro u hu
    dsimp only [T]
    have hgt : k - t < s - u := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  have hTu₀ : T u₀ = (Nat.choose t u₀ : ℝ) * (Nat.choose (r - k - t) (s - u₀) : ℝ) := by
    dsimp only [T]
    have heq : s - u₀ = k - t := by omega
    rw [heq, Nat.choose_self]; simp
  have hT_dec : ∀ u, u₀ ≤ u → u < min t s →
      T (u + 1) ≤ ((k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) * T u := by
    intro u hu₀u hu
    have hstep := eberlein_term_step r k t s u hu htk (by omega) (fun _ => trivial)
      (by omega) (by omega) (by omega)
    have hstepR : T (u + 1) * (((u + 1) * ((k - t) - (s - (u + 1))) *
        ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) =
        T u * (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) := by
      dsimp only [T]; exact_mod_cast hstep
    have hden_ge : ((r : ℝ) - 2 * (k : ℝ)) ≤
        (((u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) := by
      have h1 : 1 ≤ u + 1 := by omega
      have h2 : 1 ≤ (k - t) - (s - (u + 1)) := by omega
      have h3 : r - 2 * k ≤ (r - k - t) - (s - (u + 1)) := by omega
      have hnat : r - 2 * k ≤ (u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) := by
        calc r - 2 * k = 1 * 1 * (r - 2 * k) := by ring
          _ ≤ (u + 1) * ((k - t) - (s - (u + 1))) * ((r - k - t) - (s - (u + 1))) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hcast : ((r - 2 * k : ℕ) : ℝ) = (r : ℝ) - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hcast]; exact_mod_cast hnat
    have hnum_le : (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hnat : (t - u) * (s - u) * (s - u) ≤ k ^ 3 := by
        rw [pow_three]
        calc (t - u) * (s - u) * (s - u) = (t - u) * ((s - u) * (s - u)) := mul_assoc _ _ _
          _ ≤ k * (k * k) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      exact_mod_cast hnat
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2k_pos]
    calc T (u + 1) * ((r : ℝ) - 2 * (k : ℝ))
        ≤ T (u + 1) * (((u + 1) * ((k - t) - (s - (u + 1))) *
            ((r - k - t) - (s - (u + 1))) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hden_ge (by dsimp only [T]; positivity)
      _ = T u * (((t - u) * (s - u) * (s - u) : ℕ) : ℝ) := hstepR
      _ ≤ T u * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hnum_le (by dsimp only [T]; positivity)
      _ = (k : ℝ) ^ 3 * T u := mul_comm _ _
  have hc1 : (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one hr2k_pos]
    have hR : 2 * (k : ℝ) + (k : ℝ) ^ 3 ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 * k + k ^ 3 ≤ r)
    linarith
  have halt := alternating_sum_bounds T u₀ (min t s) ((k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)))
    hu₀_le (by positivity) hc1 hT_zero (fun u _ => by dsimp only [T]; positivity) hT_dec
  have heb_eq : eberlein r k t s = ∑ u ∈ Finset.range (min t s + 1), (-1 : ℝ) ^ u * T u := by
    unfold eberlein; refine Finset.sum_congr rfl fun u _ => by dsimp only [T]; ring
  rw [← heb_eq] at halt
  have heb_abs : |eberlein r k t s| ≤ T u₀ := by
    have hnn : 0 ≤ (-1 : ℝ) ^ u₀ * eberlein r k t s :=
      le_trans (mul_nonneg (by linarith) (by dsimp only [T]; positivity)) halt.1
    calc |eberlein r k t s| = |(-1 : ℝ) ^ u₀ * eberlein r k t s| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = (-1 : ℝ) ^ u₀ * eberlein r k t s := abs_of_nonneg hnn
      _ ≤ T u₀ := halt.2
  -- Ratio bound: choose (r-k-t) (s-u₀) / choose (r-k) s ≤ (s / (r - 2k))^u₀
  have hratio_le : (Nat.choose (r - k - t) (s - u₀) : ℝ) / (Nat.choose (r - k) s : ℝ) ≤
      ((s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) ^ u₀ := by
    -- Use choose(A, B) * B! = descFactorial A B
    have hdesc : ∀ n m, (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) =
        ∏ a ∈ Finset.range m, ((n - a : ℕ) : ℝ) := by
      intro n m
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n m
      have h2 : (Nat.descFactorial n m : ℝ) = ∏ a ∈ Finset.range m, ((n - a : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range]; push_cast; rfl
      rw [← h2, h1]; push_cast; ring
    have hs_eq : s = u₀ + (s - u₀) := by omega
    have hfac_split : (Nat.factorial s : ℝ) / (Nat.factorial (s - u₀) : ℝ) =
        ∏ a ∈ Finset.range u₀, ((s - a : ℕ) : ℝ) := by
      have hnat : Nat.factorial s = Nat.descFactorial s u₀ * Nat.factorial (s - u₀) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial u₀),
          Nat.choose_mul_factorial_mul_factorial (by omega : u₀ ≤ s)]
      have hR : (Nat.factorial s : ℝ) =
          (∏ a ∈ Finset.range u₀, ((s - a : ℕ) : ℝ)) * (Nat.factorial (s - u₀) : ℝ) := by
        rw [hnat, Nat.descFactorial_eq_prod_range]; push_cast; rfl
      rw [hR, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have hprod_rk : ∏ a ∈ Finset.range s, ((r - k - a : ℕ) : ℝ) =
        (∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ)) *
          (∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ)) := by
      conv_lhs => rw [hs_eq, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun a _ => by congr 1; omega
    have hprod_le_1 : (∏ a ∈ Finset.range (s - u₀), ((r - k - t - a : ℕ) : ℝ)) ≤
        ∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ) := by
      refine prod_le_prod_nn _ _ _ (fun a _ => by positivity) (fun a _ => ?_)
      exact_mod_cast (by omega : r - k - t - a ≤ r - k - u₀ - a)
    have hratio_id : (Nat.choose (r - k - t) (s - u₀) : ℝ) / (Nat.choose (r - k) s : ℝ) =
        ((∏ a ∈ Finset.range u₀, ((s - a : ℕ) : ℝ)) /
          (∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ))) *
        ((∏ a ∈ Finset.range (s - u₀), ((r - k - t - a : ℕ) : ℝ)) /
          (∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ))) := by
      have hf1 : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (Nat.factorial (s - u₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp1 : ∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a ha =>
          Nat.cast_ne_zero.mpr (by have := Finset.mem_range.mp ha; omega)
      have hp2 : ∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a ha =>
          Nat.cast_ne_zero.mpr (by have := Finset.mem_range.mp ha; omega)
      have hA := hdesc (r - k - t) (s - u₀)
      have hB := hdesc (r - k) s
      rw [hprod_rk] at hB
      have hC : (Nat.choose (r - k - t) (s - u₀) : ℝ) =
          (∏ a ∈ Finset.range (s - u₀), ((r - k - t - a : ℕ) : ℝ)) / (Nat.factorial (s - u₀) : ℝ) :=
        eq_div_of_mul_eq hf2 hA
      have hD : (Nat.choose (r - k) s : ℝ) =
          ((∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ)) *
            (∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ))) / (Nat.factorial s : ℝ) :=
        eq_div_of_mul_eq hf1 hB
      rw [hC, hD, div_div_div_eq]
      have : (∏ a ∈ Finset.range (s - u₀), ((r - k - t - a : ℕ) : ℝ)) * (Nat.factorial s : ℝ) /
          ((Nat.factorial (s - u₀) : ℝ) *
            ((∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ)) *
              (∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ)))) =
          ((Nat.factorial s : ℝ) / (Nat.factorial (s - u₀) : ℝ) /
            (∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ))) *
          ((∏ a ∈ Finset.range (s - u₀), ((r - k - t - a : ℕ) : ℝ)) /
            (∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ))) := by
        field_simp [hf1, hf2, hp1, hp2]
      rw [this, hfac_split]
    rw [hratio_id]
    have hp2_pos : 0 < ∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ) :=
      Finset.prod_pos fun a ha => Nat.cast_pos.mpr (by have := Finset.mem_range.mp ha; omega)
    have hsec_le_one : (∏ a ∈ Finset.range (s - u₀), ((r - k - t - a : ℕ) : ℝ)) /
        (∏ a ∈ Finset.range (s - u₀), ((r - k - u₀ - a : ℕ) : ℝ)) ≤ 1 :=
      (div_le_one hp2_pos).mpr hprod_le_1
    have hfirst_le : (∏ a ∈ Finset.range u₀, ((s - a : ℕ) : ℝ)) /
        (∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ)) ≤
        ((s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) ^ u₀ := by
      rw [← Finset.prod_div_distrib]
      calc ∏ a ∈ Finset.range u₀, ((s - a : ℕ) : ℝ) / ((r - k - a : ℕ) : ℝ)
          ≤ ∏ _a ∈ Finset.range u₀, (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ)) := by
            refine prod_le_prod_nn _ _ _ (fun a _ => by positivity) (fun a ha => ?_)
            have ha' : a < u₀ := Finset.mem_range.mp ha
            refine div_le_div₀ (by positivity) (by exact_mod_cast Nat.sub_le s a) hr2k_pos ?_
            have hnat : r - 2 * k ≤ r - k - a := by omega
            have hcast : ((r - 2 * k : ℕ) : ℝ) = (r : ℝ) - 2 * (k : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [← hcast]; exact_mod_cast hnat
        _ = ((s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) ^ u₀ := by simp [div_pow]
    have hfirst_nn : 0 ≤ (∏ a ∈ Finset.range u₀, ((s - a : ℕ) : ℝ)) /
        (∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ)) := by positivity
    calc _ ≤ ((∏ a ∈ Finset.range u₀, ((s - a : ℕ) : ℝ)) /
              (∏ a ∈ Finset.range u₀, ((r - k - a : ℕ) : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left hsec_le_one hfirst_nn
      _ = _ := mul_one _
      _ ≤ ((s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) ^ u₀ := hfirst_le
  -- Combine with r - 2k ≥ r/2, choose t u₀ ≤ k^u₀ / u₀!, 2^u₀ / u₀! ≤ 2
  have hr_half : (r : ℝ) / 2 ≤ (r : ℝ) - 2 * (k : ℝ) := by
    have hR : 4 * (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4 * k ≤ r)
    linarith
  have hr_pos : (0 : ℝ) < r := by linarith
  have hs_div_le : ((s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))) ^ u₀ ≤ (2 * (k : ℝ) / (r : ℝ)) ^ u₀ := by
    refine pow_le_pow_left₀ (by positivity) ?_ u₀
    calc (s : ℝ) / ((r : ℝ) - 2 * (k : ℝ))
        ≤ (k : ℝ) / ((r : ℝ) / 2) :=
          div_le_div₀ (by positivity) (by exact_mod_cast hsk) (by positivity) hr_half
      _ = 2 * (k : ℝ) / (r : ℝ) := by ring
  calc |normEberlein r k t s|
      = |eberlein r k t s| / johnsonValency r k s := by
        unfold normEberlein; rw [abs_div, abs_of_pos hvs_pos]
    _ ≤ T u₀ / johnsonValency r k s := div_le_div_of_nonneg_right heb_abs hvs_pos.le
    _ = ((Nat.choose t u₀ : ℝ) / (Nat.choose k s : ℝ)) *
          ((Nat.choose (r - k - t) (s - u₀) : ℝ) / (Nat.choose (r - k) s : ℝ)) := by
        rw [hTu₀, johnsonValency]; ring
    _ ≤ (((k : ℝ) ^ u₀ / (Nat.factorial u₀ : ℝ)) / (Nat.choose k s : ℝ)) *
          (2 * (k : ℝ) / (r : ℝ)) ^ u₀ := by
        refine mul_le_mul ?_ (hratio_le.trans hs_div_le) (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right (choose_le_pow_div_factorial t k u₀ htk) hks_pos.le
    _ = ((2 : ℝ) ^ u₀ / (Nat.factorial u₀ : ℝ)) *
          ((k : ℝ) ^ (2 * u₀) / ((Nat.choose k s : ℝ) * (r : ℝ) ^ u₀)) := by
        rw [div_pow, mul_pow, pow_mul, pow_two, mul_pow]
        ring
    _ ≤ 2 * ((k : ℝ) ^ (2 * u₀) / ((Nat.choose k s : ℝ) * (r : ℝ) ^ u₀)) :=
        mul_le_mul_of_nonneg_right (two_pow_div_factorial_le_two u₀) (by positivity)
    _ = 2 * (k : ℝ) ^ (2 * u₀) / ((Nat.choose k s : ℝ) * (r : ℝ) ^ u₀) := by ring

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct
