import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.AhLeak
import InfoTheory.Bridge.UniversalCoding
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# No finite-letter Ahlswede–Han scheme beats Körner–Marton close to a symmetric source

Specialization of `no_gain_abstract` to `m` independent copies of a binary source.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

/-- The group structure of `ZMod 2` on `Bool`. -/
@[reducible] def boolAddGroup : AddCommGroup Bool where
  add := xor
  zero := false
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  nsmul := @nsmulRec Bool ⟨false⟩ ⟨xor⟩
  zsmul := @zsmulRec Bool ⟨false⟩ ⟨xor⟩ ⟨id⟩ (@nsmulRec Bool ⟨false⟩ ⟨xor⟩)

attribute [local instance] boolAddGroup

lemma bool_add_self (b : Bool) : b + b = 0 := by cases b <;> rfl

lemma word_add_self {m : ℕ} (x : Fin m → Bool) : x + x = 0 := funext fun i => bool_add_self (x i)

variable (P : ProbDist (Bool × Bool)) (m : ℕ)

/-- Expectation of a product of per-coordinate functions. -/
lemma wordLaw_expect_prod (f : Fin m → Bool × Bool → ℝ) :
    ∑ t, (wordLaw P m).pmf t * ∏ i, f i (t.1 i, t.2 i) = ∏ i, ∑ s, P.pmf s * f i s := by
  unfold wordLaw
  rw [map_expect _ _ (fun t : (Fin m → Bool) × (Fin m → Bool) => ∏ i, f i (t.1 i, t.2 i)),
    Fintype.prod_sum]
  exact Finset.sum_congr rfl fun s _ => by simp only [iidDist]; rw [Finset.prod_mul_distrib]

lemma wordLaw_pmf (x y : Fin m → Bool) :
    (wordLaw P m).pmf (x, y) = ∏ i, P.pmf (x i, y i) := by
  refine map_pmf_of_expect (q := fun t : (Fin m → Bool) × (Fin m → Bool) =>
    ∏ i, P.pmf (t.1 i, t.2 i)) (fun φ => ?_) (x, y)
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) fun _ => Bool)
    _ _ fun s => rfl

lemma wordLaw_fst (x : Fin m → Bool) : (wordLaw P m).fst.pmf x = ∏ i, P.fst.pmf (x i) := by
  simp only [ProbDist.fst, wordLaw_pmf]
  rw [Fintype.prod_sum]

lemma wordLaw_zLaw (z : Fin m → Bool) :
    (zLaw (wordLaw P m)).pmf z = ∏ i, (zLaw P).pmf (z i) := by
  rw [zLaw_pmf word_add_self]
  simp only [wordLaw_pmf, zLaw_pmf bool_add_self, Pi.add_apply]
  rw [Fintype.prod_sum]

/-- `H(Z^m) = m H(Z)`. -/
lemma entropy_zLaw_word : shannonEntropy (zLaw (wordLaw P m)) = m * entZ P := by
  have h : zLaw (wordLaw P m) = iidDist (zLaw P) m := probDist_ext fun z => wordLaw_zLaw P m z
  rw [h, shannonEntropy_iidDist]; rfl

/-! ### `χ²` tensorizes -/

lemma chiXZ_add_one {G : Type*} [Fintype G] [AddCommGroup G] (h2 : ∀ x : G, x + x = 0)
    (p : ProbDist (G × G)) (hp : ∀ t, 0 < p.pmf t) :
    chiXZ p + 1 = ∑ t : G × G, p.pmf (t.1, t.1 + t.2) ^ 2 / (p.fst.pmf t.1 * (zLaw p).pmf t.2) := by
  have hw0 : ∀ x, 0 < p.fst.pmf x := fun x => by
    simp only [ProbDist.fst]
    exact Finset.sum_pos (fun y _ => hp _) ⟨x, Finset.mem_univ x⟩
  have hr0 : ∀ z, 0 < (zLaw p).pmf z := fun z => by
    rw [zLaw_pmf h2]
    exact Finset.sum_pos (fun y _ => hp _) ⟨z, Finset.mem_univ z⟩
  have hsumz : ∀ x, ∑ z, p.pmf (x, x + z) = p.fst.pmf x := by
    intro x
    simp only [ProbDist.fst]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => rfl
  have h1 : ∀ x z, (p.pmf (x, x + z) - p.fst.pmf x * (zLaw p).pmf z) ^ 2 /
      (p.fst.pmf x * (zLaw p).pmf z) = p.pmf (x, x + z) ^ 2 / (p.fst.pmf x * (zLaw p).pmf z)
        - 2 * p.pmf (x, x + z) + p.fst.pmf x * (zLaw p).pmf z := by
    intro x z
    have := (hw0 x).ne'
    have := (hr0 z).ne'
    field_simp; ring
  unfold chiXZ
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumz]
  rw [p.fst.sum_one, (zLaw p).sum_one, ← Finset.sum_mul, p.fst.sum_one, Fintype.sum_prod_type]
  ring

theorem chiXZ_word (hp : ∀ s, 0 < P.pmf s) :
    chiXZ (wordLaw P m) = (1 + chiXZ P) ^ m - 1 := by
  have hpw : ∀ t, 0 < (wordLaw P m).pmf t := fun t => by
    obtain ⟨x, y⟩ := t; rw [wordLaw_pmf]; exact Finset.prod_pos fun i _ => hp _
  have h := chiXZ_add_one word_add_self (wordLaw P m) hpw
  have h1 := chiXZ_add_one bool_add_self P hp
  have h3 : ∑ t : (Fin m → Bool) × (Fin m → Bool), (wordLaw P m).pmf (t.1, t.1 + t.2) ^ 2 /
      ((wordLaw P m).fst.pmf t.1 * (zLaw (wordLaw P m)).pmf t.2) = (chiXZ P + 1) ^ m := by
    rw [h1, Fintype.sum_pow]
    refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool)
      fun _ => Bool) _ _ fun s => ?_).symm
    simp only [wordLaw_pmf, wordLaw_fst, wordLaw_zLaw]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    rfl
  rw [h3] at h
  rw [add_comm 1]; linarith

lemma pow_sub_one_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (1 + r) ^ m - 1 ≤ 2 ^ m * r := by
  have h : (1 + r) ^ m ≤ 1 + (2 ^ m - 1) * r := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      have h3 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + r)
      have h4 : (2 ^ k - 1) * (r * r) ≤ (2 ^ k - 1) * r :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      rw [pow_succ, pow_succ]; nlinarith
  linarith

/-! ### Single-letter values in Fourier coordinates -/

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

lemma fst_pmf (x : Bool) : P.fst.pmf x = (1 + muX P * sgn x) / 2 := by
  simp only [ProbDist.fst, Fintype.sum_bool, pmf_fourier P]
  cases x <;> simp [sgn] <;> ring

lemma zLaw_bool_pmf (z : Bool) : (zLaw P).pmf z = (1 + rhoZ P * sgn z) / 2 := by
  rw [zLaw_pmf bool_add_self]
  have h : ∀ x z : Bool, x + z = xor x z := fun _ _ => rfl
  simp only [h, Fintype.sum_bool, pmf_fourier P]
  cases z <;> simp [sgn] <;> ring

lemma chiXZ_bool (hx : |muX P| < 1) (hz : |rhoZ P| < 1) :
    chiXZ P = (muY P - rhoZ P * muX P) ^ 2 / ((1 - muX P ^ 2) * (1 - rhoZ P ^ 2)) := by
  have h : ∀ x z : Bool, x + z = xor x z := fun _ _ => rfl
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  have a1 : 1 + muX P ≠ 0 := by linarith
  have a2 : 1 - muX P ≠ 0 := by linarith
  have a3 : 1 + rhoZ P ≠ 0 := by linarith
  have a4 : 1 - rhoZ P ≠ 0 := by linarith
  have a5 : 1 - muX P ^ 2 = (1 - muX P) * (1 + muX P) := by ring
  have a6 : 1 - rhoZ P ^ 2 = (1 - rhoZ P) * (1 + rhoZ P) := by ring
  unfold chiXZ
  simp only [fst_pmf, zLaw_bool_pmf, h, pmf_fourier P, Fintype.sum_bool]
  rw [a5, a6]
  simp only [sgn]
  simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, ite_true,
    Bool.false_eq_true, ite_false, mul_one, mul_neg_one, ← sub_eq_add_neg]
  field_simp
  ring

lemma muX_pswap : muX (pswap P) = muY P := by
  simp only [muX, muY, pswap, sum_bool_prod]; simp [sgn]; ring

lemma muY_pswap : muY (pswap P) = muX P := by
  simp only [muX, muY, pswap, sum_bool_prod]; simp [sgn]; ring

lemma rhoZ_pswap : rhoZ (pswap P) = rhoZ P := by
  simp only [rhoZ, pswap, sum_bool_prod]; simp [sgn]; ring

lemma wordLaw_pswap : pswap (wordLaw P m) = wordLaw (pswap P) m := by
  refine probDist_ext fun t => ?_
  obtain ⟨x, y⟩ := t
  rw [wordLaw_pmf]
  simp only [pswap, wordLaw_pmf]

lemma cells_bounds {l : ℝ} (hP : ∀ s, l ≤ P.pmf s) :
    4 * l ≤ 1 - |muX P| ∧ 4 * l ≤ 1 - |muY P| ∧ 4 * l ≤ 1 - |rhoZ P| := by
  have h1 := hP (false, false)
  have h2 := hP (false, true)
  have h3 := hP (true, false)
  have h4 := hP (true, true)
  simp only [pmf_fourier P] at h1 h2 h3 h4
  simp [sgn] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · rcases abs_cases (muX P) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · rcases abs_cases (muY P) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · rcases abs_cases (rhoZ P) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

lemma chi_sum_le {l : ℝ} (hl : 0 < l) (hP : ∀ s, l ≤ P.pmf s) :
    chiXZ P + chiXZ (pswap P) ≤ (muX P ^ 2 + muY P ^ 2) / (4 * l ^ 2) := by
  obtain ⟨hx, hy, hz⟩ := cells_bounds P hP
  rw [chiXZ_bool P (by linarith) (by linarith), chiXZ_bool (pswap P)
    (by rw [muX_pswap]; linarith) (by rw [rhoZ_pswap]; linarith), muX_pswap, muY_pswap, rhoZ_pswap]
  have hb : ∀ a : ℝ, 4 * l ≤ 1 - |a| → 4 * l ≤ 1 - a ^ 2 := fun a ha => by
    rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hd : ∀ a : ℝ, 4 * l ≤ 1 - |a| → 16 * l ^ 2 ≤ (1 - a ^ 2) * (1 - rhoZ P ^ 2) := fun a ha => by
    nlinarith [mul_le_mul (hb a ha) (hb _ hz) (by positivity) (by linarith [hb a ha])]
  have h16 : (0 : ℝ) < 16 * l ^ 2 := by positivity
  have h1 := div_le_div_of_nonneg_left (sq_nonneg (muY P - rhoZ P * muX P)) h16 (hd _ hx)
  have h2 := div_le_div_of_nonneg_left (sq_nonneg (muX P - rhoZ P * muY P)) h16 (hd _ hy)
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div, div_le_div_iff₀ h16 (by positivity)]
  have hr : |rhoZ P| ≤ 1 := by linarith
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have h3 : (muY P - rhoZ P * muX P) ^ 2 + (muX P - rhoZ P * muY P) ^ 2 ≤
      4 * (muX P ^ 2 + muY P ^ 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + rhoZ P) (sq_nonneg (muX P + muY P)),
      mul_nonneg (by linarith : 0 ≤ 1 - rhoZ P) (sq_nonneg (muX P - muY P)),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + rhoZ P) (by linarith : 0 ≤ 1 - rhoZ P))
        (add_nonneg (sq_nonneg (muX P)) (sq_nonneg (muY P)))]
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg l)]

lemma chiXZ_nonneg : 0 ≤ chiXZ P := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (P.fst.nonneg _) ((zLaw P).nonneg _))

/-! ### Characters of words -/

lemma mult_sum {G ι : Type*} [AddCommGroup G] (χ : G → ℝ) (h0 : χ 0 = 1)
    (hmul : ∀ x y, χ (x + y) = χ x * χ y) (s : Finset ι) (f : ι → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hmul, ih]

/-- Every proper subgroup of an elementary abelian `2`-group is annihilated by a nontrivial sign
character. -/
lemma exists_sign_char {G : Type*} [Finite G] [AddCommGroup G] (h2 : ∀ x : G, x + x = 0)
    (S : AddSubgroup G) (hS : S ≠ ⊤) : ∃ χ : G → ℝ, (∀ x, χ x = 1 ∨ χ x = -1) ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ s ∈ S, χ s = 1) ∧ ∃ g, χ g = -1 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ S := by
    by_contra h; push Not at h; exact hS (eq_top_iff.2 fun x _ => h x)
  have ha : (QuotientAddGroup.mk g : G ⧸ S) ≠ 0 := fun h =>
    hg ((QuotientAddGroup.eq_zero_iff g).1 h)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 ha
  have hv : ∀ x : G, ψ (QuotientAddGroup.mk x : G ⧸ S) = 1 ∨
      ψ (QuotientAddGroup.mk x : G ⧸ S) = -1 := by
    intro x
    rw [← mul_self_eq_one_iff, ← AddChar.map_add_eq_mul, ← QuotientAddGroup.mk_add, h2,
      QuotientAddGroup.mk_zero, AddChar.map_zero_eq_one]
  refine ⟨fun x => (ψ (QuotientAddGroup.mk x : G ⧸ S)).re, fun x => ?_, fun x y => ?_,
    fun s hs => ?_, g, ?_⟩
  · rcases hv x with h | h <;> simp [h]
  · beta_reduce; rw [QuotientAddGroup.mk_add, AddChar.map_add_eq_mul]
    rcases hv x with h | h <;> rcases hv y with h' | h' <;> simp [h, h']
  · beta_reduce; rw [(QuotientAddGroup.eq_zero_iff s).2 hs, AddChar.map_zero_eq_one]; simp
  · beta_reduce; rw [(hv g).resolve_left hψ]; simp

theorem sepChar_word {ρ : ℝ} (hρ : rhoZ P = ρ) (hρ1 : |ρ| ≤ 1)
    (hprod : |muX P * muY P| ≤ |ρ| / 2) : SepChar (wordLaw P m) (|ρ| ^ m / 2) := by
  classical
  intro S hS
  obtain ⟨χ, hχ, hmul, hχS, g, hg⟩ := exists_sign_char word_add_self S hS
  refine ⟨χ, hχ, hmul, hχS, ?_⟩
  have h0 : χ 0 = 1 := hχS 0 S.zero_mem
  let c : Fin m → Bool → ℝ := fun i b => χ (Pi.single i b)
  have hc : ∀ x, χ x = ∏ i, c i (x i) := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    exact mult_sum χ h0 hmul _ _
  have hc0 : ∀ i, c i false = 1 := fun i => by
    have : (Pi.single i false : Fin m → Bool) = 0 := Pi.single_zero i
    simp only [c, this, h0]
  let T : Finset (Fin m) := Finset.univ.filter fun i => c i true = -1
  have hcT : ∀ i b, c i b = if i ∈ T then sgn b else 1 := by
    intro i b
    cases b
    · simp [hc0, sgn]
    · by_cases h : c i true = -1
      · simp [T, h, sgn]
      · rw [ite_eq_right (by simp [T, h])]; exact (hχ _).resolve_right h
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : χ g = 1 := by
      rw [hc]; exact Finset.prod_eq_one fun i _ => by rw [hcT, h]; simp
    rw [this] at hg; norm_num at hg
  set k := T.card with hk
  have hk1 : 1 ≤ k := hTne.card_pos
  have hkm : k ≤ m := by simpa using T.card_le_univ
  have hprodT : ∀ a : ℝ, (∏ i : Fin m, if i ∈ T then a else 1) = a ^ k := fun a => by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have e1 : ∑ t, (wordLaw P m).pmf t * (χ t.1 * χ t.2) = ρ ^ k := by
    have h := wordLaw_expect_prod P m (fun i s => c i s.1 * c i s.2)
    rw [← hprodT ρ]
    simp_rw [hc, ← Finset.prod_mul_distrib]
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hcT]
    split_ifs
    · rw [← hρ]; exact Finset.sum_congr rfl fun s _ => by rw [sgn_xor]
    · simp [P.sum_one]
  have e2 : ∑ t, (wordLaw P m).pmf t * χ t.1 = muX P ^ k := by
    have h := wordLaw_expect_prod P m (fun i s => c i s.1)
    rw [← hprodT (muX P)]
    simp_rw [hc]
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hcT]
    split_ifs
    · rfl
    · simp [P.sum_one]
  have e3 : ∑ t, (wordLaw P m).pmf t * χ t.2 = muY P ^ k := by
    have h := wordLaw_expect_prod P m (fun i s => c i s.2)
    rw [← hprodT (muY P)]
    simp_rw [hc]
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hcT]
    split_ifs
    · rfl
    · simp [P.sum_one]
  rw [e1, e2, e3, ← mul_pow]
  have h4 : |(muX P * muY P) ^ k| ≤ |ρ| ^ k / 2 := by
    rw [abs_pow]
    calc _ ≤ (|ρ| / 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) hprod k
      _ = |ρ| ^ k / 2 ^ k := div_pow _ _ _
      _ ≤ |ρ| ^ k / 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk1
  have h5 : |ρ| ^ m ≤ |ρ| ^ k := pow_le_pow_of_le_one (abs_nonneg _) hρ1 hkm
  have h6 := abs_sub_abs_le_abs_sub (ρ ^ k) ((muX P * muY P) ^ k)
  rw [abs_pow ρ] at h6
  linarith

/-! ### Main theorem -/

/-- **No gain near a symmetric source.** Let every cell of `P` be at least `l > 0`, `ρ ≠ 0`,
`m ≥ 1` and `μ_X² + μ_Y² ≤ 2^(-18) l² (l ρ² / 16)^m`. Then no pair of finite stochastic
descriptions of `X^m` and `Y^m` has Ahlswede–Han sum rate below `2 H(Z)`, and equality holds
exactly when both descriptions are independent of the source words. -/
theorem ahRate_ge_near_symmetric {l : ℝ} (hl : 0 < l) (hP : ∀ s, l ≤ P.pmf s)
    (hρ : rhoZ P ≠ 0) (hm : 1 ≤ m)
    (hnear : muX P ^ 2 + muY P ^ 2 ≤ l ^ 2 * (l * rhoZ P ^ 2 / 16) ^ m / 2 ^ 18)
    {U V : Type*} [Fintype U] [Fintype V]
    (L : (Fin m → Bool) → ProbDist U) (M : (Fin m → Bool) → ProbDist V) :
    2 * entZ P ≤ ahRate P L M ∧
      (ahRate P L M = 2 * entZ P ↔ (∀ x x', L x = L x') ∧ ∀ y y', M y = M y') := by
  set ρ := rhoZ P with hρdef
  obtain ⟨hx, hy, hz⟩ := cells_bounds P hP
  have hρ0 : 0 < |ρ| := abs_pos.2 hρ
  have hρ1 : |ρ| ≤ 1 := by linarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρ3 : ρ ^ 2 ≤ |ρ| := by rw [← sq_abs]; nlinarith
  have hl1 : l ≤ 1 := by linarith [abs_nonneg ρ]
  have hp0 : ∀ s, 0 < P.pmf s := fun s => hl.trans_le (hP s)
  have hq1 : l * ρ ^ 2 / 16 ≤ 1 := by nlinarith
  have hq0 : 0 < l * ρ ^ 2 / 16 := by positivity
  have hpow : (l * ρ ^ 2 / 16) ^ m ≤ l * ρ ^ 2 / 16 := by
    calc _ ≤ (l * ρ ^ 2 / 16) ^ 1 := pow_le_pow_of_le_one hq0.le hq1 hm
      _ = _ := pow_one _
  have hl2 : l ^ 2 ≤ 1 := by nlinarith
  have hs1 : muX P ^ 2 + muY P ^ 2 ≤ |ρ| := by
    have h1 : l ^ 2 * (l * ρ ^ 2 / 16) ^ m ≤ 1 * (l * ρ ^ 2 / 16) :=
      mul_le_mul hl2 hpow (by positivity) (by norm_num)
    have h3 : l * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have : l ^ 2 * (l * ρ ^ 2 / 16) ^ m / 2 ^ 18 ≤ l * ρ ^ 2 / 16 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  have hprod : |muX P * muY P| ≤ |ρ| / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|muX P| - |muY P|), sq_abs (muX P), sq_abs (muY P)]
  have hsep := sepChar_word P m rfl hρ1 hprod
  have hcellw : ∀ t, l ^ m ≤ (wordLaw P m).pmf t := fun t => by
    obtain ⟨x, y⟩ := t
    rw [wordLaw_pmf]
    calc l ^ m = ∏ _i : Fin m, l := by simp
      _ ≤ _ := by gcongr with i; exact hP _
  -- chi-square terms
  have hcs := chi_sum_le P hl hP
  have hc1 := chiXZ_nonneg P
  have hc2 := chiXZ_nonneg (pswap P)
  have hs2 : (muX P ^ 2 + muY P ^ 2) / (4 * l ^ 2) ≤ (l * ρ ^ 2 / 16) ^ m / 2 ^ 20 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hnear
      _ = _ := by ring
  have hs3 : (l * ρ ^ 2 / 16) ^ m / 2 ^ 20 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hw1 := pow_sub_one_le m hc1 (by linarith)
  have hw2 := pow_sub_one_le m hc2 (by linarith)
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
  have hsmall : chiXZ (wordLaw P m) + chiXZ (pswap (wordLaw P m)) <
      l ^ m * (|ρ| ^ m / 2) ^ 2 / (2 ^ 17 * (Fintype.card (Fin m → Bool) : ℝ) ^ 3) := by
    rw [wordLaw_pswap, chiXZ_word P m hp0, chiXZ_word (pswap P) m fun s => hp0 _, hcard]
    have e1 : l ^ m * (|ρ| ^ m / 2) ^ 2 / (2 ^ 17 * ((2 : ℝ) ^ m) ^ 3) =
        2 ^ m * ((l * ρ ^ 2 / 16) ^ m / 2 ^ 19) := by
      have h1 : (|ρ| ^ m / 2) ^ 2 = (ρ ^ 2) ^ m / 4 := by
        rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, sq_abs]; norm_num
      have h2 : (16 : ℝ) ^ m = (2 ^ m) ^ 4 := by
        rw [← pow_mul, mul_comm m 4, pow_mul]; norm_num
      rw [h1, div_pow, mul_pow, h2]
      field_simp; norm_num
    rw [e1]
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have hqm : 0 < (l * ρ ^ 2 / 16) ^ m := by positivity
    have h3 : 2 ^ m * chiXZ P + 2 ^ m * chiXZ (pswap P) ≤
        2 ^ m * ((l * ρ ^ 2 / 16) ^ m / 2 ^ 20) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hcs.trans hs2) h2m.le
    have h4 : 2 ^ m * ((l * ρ ^ 2 / 16) ^ m / 2 ^ 20) < 2 ^ m * ((l * ρ ^ 2 / 16) ^ m / 2 ^ 19) := by
      refine mul_lt_mul_of_pos_left ?_ h2m
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  have hκ1 : |ρ| ^ m / 2 ≤ 1 := by
    have := pow_le_one₀ (n := m) (abs_nonneg ρ) hρ1; linarith
  have hmain := no_gain_abstract word_add_self (wordLaw P m) (by positivity) hcellw
    (by positivity) hκ1 hsep hsmall L M
  rw [entropy_zLaw_word] at hmain
  have hobj : ahObj xorWord (wordLaw P m) L M = ahObj (· + ·) (wordLaw P m) L M := rfl
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold ahRate
  rw [hobj]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hm0]; linarith [hmain.1]
  · rw [← hmain.2, div_eq_iff hm0.ne']
    constructor <;> intro h <;> rw [h] <;> ring

/-- **Block length needed to beat `2 H(Z)`.** If some `m`-letter scheme is strictly better than
`2 H(Z)`, then `m log(16/(l ρ²)) > log(l² / (2^18 (μ_X² + μ_Y²)))`. -/
theorem blocklength_of_gain {l : ℝ} (hl : 0 < l) (hP : ∀ s, l ≤ P.pmf s)
    (hρ : rhoZ P ≠ 0) (hm : 1 ≤ m) {U V : Type*} [Fintype U] [Fintype V]
    (L : (Fin m → Bool) → ProbDist U) (M : (Fin m → Bool) → ProbDist V)
    (hgain : ahRate P L M < 2 * entZ P) :
    Real.log (l ^ 2 / (2 ^ 18 * (muX P ^ 2 + muY P ^ 2))) <
      m * Real.log (16 / (l * rhoZ P ^ 2)) := by
  have h : l ^ 2 * (l * rhoZ P ^ 2 / 16) ^ m / 2 ^ 18 < muX P ^ 2 + muY P ^ 2 := by
    by_contra hcon
    exact absurd (ahRate_ge_near_symmetric P m hl hP hρ hm (not_lt.1 hcon) L M).1 (not_le.2 hgain)
  have hq : 0 < l * rhoZ P ^ 2 := by positivity
  have hd : 0 < muX P ^ 2 + muY P ^ 2 := lt_of_le_of_lt (by positivity) h
  rw [← Real.log_pow]
  refine Real.log_lt_log (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  have e : (16 / (l * rhoZ P ^ 2)) ^ m * (l * rhoZ P ^ 2 / 16) ^ m = 1 := by
    rw [← mul_pow]
    have : 16 / (l * rhoZ P ^ 2) * (l * rhoZ P ^ 2 / 16) = 1 := by field_simp
    rw [this, one_pow]
  have hA : 0 < (16 / (l * rhoZ P ^ 2)) ^ m := by positivity
  have h3 := mul_lt_mul_of_pos_left h (show 0 < (16 / (l * rhoZ P ^ 2)) ^ m * 2 ^ 18 by positivity)
  have e2 : (16 / (l * rhoZ P ^ 2)) ^ m * 2 ^ 18 * (l ^ 2 * (l * rhoZ P ^ 2 / 16) ^ m / 2 ^ 18) =
      l ^ 2 * ((16 / (l * rhoZ P ^ 2)) ^ m * (l * rhoZ P ^ 2 / 16) ^ m) := by ring
  rw [e2, e, mul_one] at h3
  linarith

end InfoTheory.PaperProofs.KornerMartonModuloSum
