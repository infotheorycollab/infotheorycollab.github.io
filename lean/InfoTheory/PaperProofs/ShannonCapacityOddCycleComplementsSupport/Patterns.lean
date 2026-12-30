import InfoTheory.Known

/-!
# Wildcard-pattern substitution for complements of cycles (Lemma 1)

Let `G = C̄_q` be the complement of the cycle `C_q` and `a_n = α(G^{⊠ n})`.  A *pattern* of
length `d` is a word over `ZMod q ∪ {*}` (`Option (ZMod q)`, with `none = *`).  Two patterns are
*fixed-separated* if some coordinate carries letters `a, b` in both with `a, b` adjacent in `C_q`.

* `pattern_recurrence` — for a family of pairwise fixed-separated patterns,
  `∑ᵢ a_{n + sᵢ} ≤ a_{n + d}` where `sᵢ` is the number of stars of pattern `i`.
* `exists_unique_pos_root` — if every pattern has fewer than `d` stars, the equation
  `ρ^d = ∑ᵢ ρ^{sᵢ}` has a unique positive root.
* `le_shannonCapacity_of_pattern` — every `ρ > 0` with `ρ^d ≤ ∑ᵢ ρ^{sᵢ}` satisfies `ρ ≤ Θ(C̄_q)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Patterns

open InfoTheory InfoTheory.Known

/-- The complement `C̄_q` of the cycle. -/
abbrev G (q : ℕ) : SimpleGraph (ZMod q) := (cycleGraph q)ᶜ

/-- `a_n(q) = α(C̄_q^{⊠ n})`. -/
noncomputable def a (q n : ℕ) [NeZero q] : ℕ := indepNumber (strongPower (G q) n)

/-- A wildcard pattern of length `d`. -/
abbrev Pattern (q d : ℕ) := Fin d → Option (ZMod q)

/-- Number of stars of a pattern. -/
def stars {q d : ℕ} (p : Pattern q d) : ℕ := Fintype.card {k : Fin d // p k = none}

/-- Fixed separation: some coordinate carries `C_q`-adjacent letters in both patterns. -/
def FixedSep {q d : ℕ} (p p' : Pattern q d) : Prop :=
  ∃ j : Fin d, ∃ x y : ZMod q, p j = some x ∧ p' j = some y ∧ (cycleGraph q).Adj x y

/-- Boolean test of fixed separation at a given coordinate. -/
def sepAt {q d : ℕ} (p p' : Pattern q d) (j : Fin d) : Bool :=
  match p j, p' j with
  | some x, some y => decide ((cycleGraph q).Adj x y)
  | _, _ => false

theorem fixedSep_of_sepAt {q d : ℕ} {p p' : Pattern q d} {j : Fin d}
    (h : sepAt p p' j = true) : FixedSep p p' := by
  unfold sepAt at h
  rcases hp : p j with _ | x <;> rcases hp' : p' j with _ | y <;> rw [hp, hp'] at h <;>
    simp only [Bool.false_eq_true] at h
  exact ⟨j, x, y, hp, hp', of_decide_eq_true h⟩

section Encode

variable {q d : ℕ}

/-- Insert the first `stars p` symbols of `x` into the stars of `p` and append the rest. -/
noncomputable def encode {n : ℕ} (p : Pattern q d) (x : Fin (stars p + n) → ZMod q) :
    Fin (d + n) → ZMod q :=
  Fin.append
    (fun k => if h : p k = none then
        x (Fin.castAdd n (Fintype.equivFin {k : Fin d // p k = none} ⟨k, h⟩))
      else (p k).getD 0)
    (fun j => x (Fin.natAdd (stars p) j))

theorem encode_fixed {n : ℕ} (p : Pattern q d) (x : Fin (stars p + n) → ZMod q) (k : Fin d)
    {a : ZMod q} (h : p k = some a) : encode p x (Fin.castAdd n k) = a := by
  simp [encode, h]

theorem encode_copy {n : ℕ} (p : Pattern q d) (t : Fin (stars p + n)) :
    ∃ k : Fin (d + n), ∀ x : Fin (stars p + n) → ZMod q, encode p x k = x t := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · set e := Fintype.equivFin {k : Fin d // p k = none}
    refine ⟨Fin.castAdd n (e.symm t).1, fun x => ?_⟩
    have h := (e.symm t).2
    simp only [encode, Fin.append_left, h, dite_true]
    congr 2
    have : (⟨(e.symm t).1, h⟩ : {k : Fin d // p k = none}) = e.symm t := rfl
    rw [this]
    exact e.apply_symm_apply t
  · exact ⟨Fin.natAdd d t, fun x => by simp [encode]⟩

end Encode

section Recurrence

variable {q d : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 1 (pattern recurrence).** For pairwise fixed-separated patterns `pat i`,
`∑ᵢ a_{sᵢ + n} ≤ a_{d + n}`. -/
theorem pattern_recurrence (pat : ι → Pattern q d)
    (hsep : ∀ i j, i ≠ j → FixedSep (pat i) (pat j)) (n : ℕ) :
    ∑ i, a q (stars (pat i) + n) ≤ a q (d + n) := by
  classical
  choose S hS hcard using fun m => exists_indepSet_card_eq_indepNumber (strongPower (G q) m)
  let D := (i : ι) × ↥(S (stars (pat i) + n))
  let f : D → Fin (d + n) → ZMod q := fun z => encode (pat z.1) z.2.val
  have unique : ∀ u v : D, (∀ k, f u k = f v k ∨ (G q).Adj (f u k) (f v k)) → u = v := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    change ∀ k, encode (pat i) x k = encode (pat j) y k ∨
      (G q).Adj (encode (pat i) x k) (encode (pat j) y k) at h
    by_cases hij : i = j
    · subst j
      have hxy : x = y := by
        by_contra hn
        refine hS _ x hx y hy ⟨hn, fun t => ?_⟩
        obtain ⟨k, hk⟩ := encode_copy (n := n) (pat i) t
        simpa only [hk] using h k
      subst y
      rfl
    · obtain ⟨k, a1, b1, ha, hb, he⟩ := hsep i j hij
      specialize h (Fin.castAdd n k)
      rw [encode_fixed _ x k ha, encode_fixed _ y k hb] at h
      exact (h.elim he.ne (fun hc => hc.2 he)).elim
  have inj : Function.Injective f := fun u v h =>
    unique u v (fun k => .inl (congrFun h k))
  have hind : IsIndepSet (strongPower (G q) (d + n)) (Finset.univ.image f) := by
    intro x hx y hy ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact ha.1 (congrArg f (unique u v ha.2))
  have h := card_le_indepNumber hind
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ] at h
  simp only [D, Fintype.card_sigma, Fintype.card_coe, hcard] at h
  exact h

theorem one_le_a (m : ℕ) : 1 ≤ a q m := one_le_indepNumber _

/-- Growth: if `1 ≤ ρ`, all star counts are below `d` and `ρ^d ≤ ∑ ρ^{sᵢ}`, then
`ρ^m ≤ ρ^{d-1} a_m` for all `m`. -/
theorem growth (pat : ι → Pattern q d) (hsep : ∀ i j, i ≠ j → FixedSep (pat i) (pat j))
    (hlt : ∀ i, stars (pat i) < d) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hP : ρ ^ d ≤ ∑ i, ρ ^ stars (pat i)) (m : ℕ) :
    ρ ^ m ≤ ρ ^ (d - 1) * (a q m : ℝ) := by
  have hρ0 : 0 < ρ := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < d
    · have ha : (1 : ℝ) ≤ a q m := by exact_mod_cast one_le_a m
      exact (pow_le_pow_right₀ hρ (by omega)).trans (le_mul_of_one_le_right (by positivity) ha)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm)
    have hrec : (∑ i, (a q (stars (pat i) + n) : ℝ)) ≤ (a q (d + n) : ℝ) := by
      exact_mod_cast pattern_recurrence pat hsep n
    calc ρ ^ (d + n) = ρ ^ d * ρ ^ n := pow_add _ _ _
      _ ≤ (∑ i, ρ ^ stars (pat i)) * ρ ^ n := by gcongr
      _ = ∑ i, ρ ^ (stars (pat i) + n) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (pow_add _ _ _).symm
      _ ≤ ∑ i, ρ ^ (d - 1) * (a q (stars (pat i) + n) : ℝ) := by
          gcongr with i
          exact ih _ (by have := hlt i; omega)
      _ = ρ ^ (d - 1) * ∑ i, (a q (stars (pat i) + n) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ρ ^ (d - 1) * a q (d + n) := mul_le_mul_of_nonneg_left hrec (by positivity)

/-- **Lemma 1 (capacity bound).** Every `ρ > 0` with `ρ^d ≤ ∑ᵢ ρ^{sᵢ}` is at most `Θ(C̄_q)`. -/
theorem le_shannonCapacity_of_pattern (pat : ι → Pattern q d)
    (hsep : ∀ i j, i ≠ j → FixedSep (pat i) (pat j)) (hlt : ∀ i, stars (pat i) < d)
    {ρ : ℝ} (hρ : 0 < ρ) (hP : ρ ^ d ≤ ∑ i, ρ ^ stars (pat i)) :
    ρ ≤ shannonCapacity (G q) := by
  rcases lt_or_ge ρ 1 with h1 | hρ1
  · exact h1.le.trans (one_le_shannonCapacity _)
  by_contra! h
  have hC : 0 < ρ ^ (d - 1) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (ρ ^ (d - 1))⁻¹ by positivity)
    ((div_lt_one hρ).mpr h)
  rw [div_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_comm] at hm
  have hm0 : m ≠ 0 := by
    intro hz
    subst m
    simp only [pow_zero, mul_one] at hm
    exact (not_lt_of_ge (one_le_pow₀ hρ1)) hm
  have hu := indepNumber_strongPower_rpow_le_shannonCapacity (G q) (Nat.pos_of_ne_zero hm0)
  rw [one_div] at hu
  have hpow := pow_le_pow_left₀ (by positivity) hu m
  rw [Real.rpow_inv_natCast_pow (by positivity) hm0] at hpow
  have hh := (growth pat hsep hlt hρ1 hP m).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))
  exact (not_lt.mpr hh) hm

end Recurrence

section Root

variable {ι : Type*} [Fintype ι]

/-- The equation `ρ^d = ∑ᵢ ρ^{sᵢ}` (all `sᵢ < d`, nonempty index set) has a unique positive
root. -/
theorem exists_unique_pos_root [Nonempty ι] (s : ι → ℕ) (d : ℕ) (hlt : ∀ i, s i < d) :
    ∃! ρ : ℝ, 0 < ρ ∧ ρ ^ d = ∑ i, ρ ^ s i := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (hlt i0)
  set f : ℝ → ℝ := fun ρ => ρ ^ d - ∑ i, ρ ^ s i with hf
  have hcont : Continuous f := by
    simp only [hf]; fun_prop
  -- below: at ρ = 1/2
  have hlow : f (1 / 2) < 0 := by
    simp only [hf, sub_neg]
    calc ((1 : ℝ) / 2) ^ d < (1 / 2) ^ s i0 :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (hlt i0)
      _ ≤ ∑ i, ((1 : ℝ) / 2) ^ s i :=
          Finset.single_le_sum (f := fun i => ((1 : ℝ) / 2) ^ s i)
            (fun i _ => by positivity) (Finset.mem_univ i0)
  set M : ℝ := (Fintype.card ι : ℝ) + 1 with hM
  have hM1 : 1 ≤ M := by simp [hM]
  have hhigh : 0 < f M := by
    simp only [hf, sub_pos]
    calc ∑ i, M ^ s i ≤ ∑ _i : ι, M ^ (d - 1) :=
          Finset.sum_le_sum fun i _ => pow_le_pow_right₀ hM1 (by have := hlt i; omega)
      _ = (Fintype.card ι : ℝ) * M ^ (d - 1) := by simp
      _ < M * M ^ (d - 1) := by
          apply mul_lt_mul_of_pos_right (by simp [hM]) (by positivity)
      _ = M ^ d := by rw [← pow_succ']; congr 1; omega
  have hle : (1 / 2 : ℝ) ≤ M := by linarith
  obtain ⟨ρ, hρmem, hρ⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (1 / 2)) (f M) from ⟨hlow.le, hhigh.le⟩)
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρmem.1
  refine ⟨ρ, ⟨hρpos, by simpa [hf, sub_eq_zero] using hρ⟩, ?_⟩
  -- uniqueness: `∑ ρ^{s_i - d}` is strictly decreasing
  have key : ∀ x y : ℝ, 0 < x → x < y → y ^ d = ∑ i, y ^ s i → x ^ d < ∑ i, x ^ s i := by
    intro x y hx hxy hy
    have hy0 : 0 < y := hx.trans hxy
    have hterm : ∀ i, x ^ d * y ^ s i < x ^ s i * y ^ d := by
      intro i
      have h1 : x ^ (d - s i) < y ^ (d - s i) :=
        pow_lt_pow_left₀ hxy hx.le (by have := hlt i; omega)
      have e1 : x ^ d = x ^ s i * x ^ (d - s i) := by
        rw [← pow_add]; congr 1; have := hlt i; omega
      have e2 : y ^ d = y ^ s i * y ^ (d - s i) := by
        rw [← pow_add]; congr 1; have := hlt i; omega
      rw [e1, e2]
      have : 0 < x ^ s i * y ^ s i := by positivity
      nlinarith
    have hsum : x ^ d * ∑ i, y ^ s i < (∑ i, x ^ s i) * y ^ d := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
    rw [← hy] at hsum
    exact lt_of_mul_lt_mul_right hsum (by positivity)
  rintro y ⟨hy0, hy⟩
  have hρeq : ρ ^ d = ∑ i, ρ ^ s i := by simpa [hf, sub_eq_zero] using hρ
  rcases lt_trichotomy y ρ with h | h | h
  · exact absurd hy (ne_of_lt (key y ρ hy0 h hρeq))
  · exact h
  · exact absurd hρeq (ne_of_lt (key ρ y hρpos h hy))

end Root


section Compare

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Core comparison: for `0 < x < y`, `x^d ∑ y^{sᵢ} < (∑ x^{sᵢ}) y^d` when all `sᵢ < d`. -/
theorem cross_lt (s : ι → ℕ) (d : ℕ) (hlt : ∀ i, s i < d) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x ^ d * ∑ i, y ^ s i < (∑ i, x ^ s i) * y ^ d := by
  have hterm : ∀ i, x ^ d * y ^ s i < x ^ s i * y ^ d := by
    intro i
    have h1 : x ^ (d - s i) < y ^ (d - s i) :=
      pow_lt_pow_left₀ hxy hx.le (by have := hlt i; omega)
    have e1 : x ^ d = x ^ s i * x ^ (d - s i) := by
      rw [← pow_add]; congr 1; have := hlt i; omega
    have e2 : y ^ d = y ^ s i * y ^ (d - s i) := by
      rw [← pow_add]; congr 1; have := hlt i; omega
    rw [e1, e2]
    have : 0 < x ^ s i * y ^ s i := by have := hx.trans hxy; positivity
    nlinarith
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i

/-- If `y > 0` is a root of `ρ^d = ∑ ρ^{sᵢ}` and `x > 0` satisfies `x^d < ∑ x^{sᵢ}`, then
`x < y`. -/
theorem lt_root_of_pow_lt (s : ι → ℕ) (d : ℕ) (hlt : ∀ i, s i < d) {x y : ℝ}
    (hy0 : 0 < y) (hy : y ^ d = ∑ i, y ^ s i) (h : x ^ d < ∑ i, x ^ s i) : x < y := by
  by_contra! hyx
  rcases hyx.lt_or_eq with hlt' | heq
  · have hc := cross_lt s d hlt hy0 hlt'
    rw [← hy] at hc
    have hpos : 0 < y ^ d := by positivity
    have : y ^ d * ∑ i, x ^ s i < y ^ d * x ^ d := by linarith [mul_comm (y ^ d) (x ^ d)]
    have := lt_of_mul_lt_mul_left this hpos.le
    linarith
  · subst heq
    exact absurd hy (ne_of_lt h)

/-- If `y > 0` is a root and `x > 0` satisfies `x^d > ∑ x^{sᵢ}`, then `y < x`. -/
theorem root_lt_of_lt_pow (s : ι → ℕ) (d : ℕ) (hlt : ∀ i, s i < d) {x y : ℝ}
    (hx : 0 < x) (hy : y ^ d = ∑ i, y ^ s i) (h : ∑ i, x ^ s i < x ^ d) : y < x := by
  by_contra! hxy
  rcases hxy.lt_or_eq with hlt' | heq
  · have hc := cross_lt s d hlt hx hlt'
    rw [← hy] at hc
    have hy0 : 0 < y := hx.trans hlt'
    have := lt_of_mul_lt_mul_right hc (by positivity : (0 : ℝ) ≤ y ^ d)
    linarith
  · subst heq
    exact absurd hy (ne_of_gt h)

end Compare

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Patterns
