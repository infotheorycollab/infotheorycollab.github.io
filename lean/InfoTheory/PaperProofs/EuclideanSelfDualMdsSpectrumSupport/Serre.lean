module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Criterion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Polynomial Real

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Translation identifies the full derivative product at a with the product
of all nonzero elements. Its actual value is unnecessary. -/
theorem lag_complement {T : Finset K} {a : K} (ha : a ∈ T) :
    lagProd T a * (Lagrange.nodal Tᶜ id).eval a = lagProd univ (0 : K) := by
  have he : T.erase a ∪ Tᶜ = univ.erase a := by
    ext x
    simp only [mem_union,mem_compl,mem_erase,mem_univ]
    grind
  have hd : Disjoint (T.erase a) Tᶜ := disjoint_left.mpr fun _ hx hy =>
    (mem_compl.mp hy) (mem_erase.mp hx).2
  unfold lagProd
  rw [Lagrange.eval_nodal]
  simp only [id_eq]
  rw [← prod_union hd,he]
  apply prod_bij (fun x _ => x-a)
  · intro x hx
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_erase.mp hx).1,mem_univ _⟩
  · intro x _ y _ h
    exact sub_left_inj.mp h
  · intro y hy
    refine ⟨y+a,mem_erase.mpr ⟨?_,mem_univ _⟩,add_sub_cancel_right _ _⟩
    exact fun h => (mem_erase.mp hy).1 (add_right_cancel (h.trans (zero_add a).symm))
  · intro x _
    ring

theorem complement_char {T : Finset K} :
    (∀ a ∈ T, ∀ b ∈ T, quadraticChar K (lagProd T a) = quadraticChar K (lagProd T b)) ↔
    ∀ a ∈ T, ∀ b ∈ T, quadraticChar K ((Lagrange.nodal Tᶜ id).eval a) =
      quadraticChar K ((Lagrange.nodal Tᶜ id).eval b) := by
  have he (a) (ha : a ∈ T) :
      quadraticChar K (lagProd T a) * quadraticChar K ((Lagrange.nodal Tᶜ id).eval a) =
      quadraticChar K (lagProd univ (0 : K)) := by rw [← map_mul,lag_complement ha]
  constructor
  · intro h a ha b hb
    have hu := (he a ha).trans (he b hb).symm
    rw [h a ha b hb] at hu
    exact mul_left_cancel₀ (mt quadraticChar_eq_zero_iff.mp (lag_ne T b)) hu
  intro h a ha b hb
  have hu := (he a ha).trans (he b hb).symm
  rw [h a ha b hb] at hu
  apply mul_right_cancel₀ _ hu
  intro hz
  have ht := he b hb
  rw [hz,mul_zero] at ht
  exact lag_ne univ (0 : K) (quadraticChar_eq_zero_iff.mp ht.symm)

theorem complement_sum {T : Finset K} {k : ℕ} (ht : T.card = 2*k)
    (hc : ∃ v : K → K, (∀ a ∈ T, v a ≠ 0) ∧ SelfDualGRS T k v) :
    |∑ x : K, quadraticChar K ((Lagrange.nodal Tᶜ id).eval x)| = (T.card : ℤ) := by
  rw [← sum_add_sum_compl T]
  have hz : ∑ x ∈ Tᶜ, quadraticChar K ((Lagrange.nodal Tᶜ id).eval x) = 0 := by
    exact sum_eq_zero fun x hx => by
      rw [show (Lagrange.nodal Tᶜ id).eval x = 0 from Lagrange.eval_nodal_at_node (v := id) hx,
        quadraticChar_zero]
  rw [hz,add_zero]
  rcases T.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · simp [h]
  have h := complement_char.mp ((grs_criterion ht).mp hc)
  rw [sum_congr rfl (fun b hb => h b hb a ha),sum_const,nsmul_eq_mul,abs_mul]
  have hn : (Lagrange.nodal Tᶜ id).eval a ≠ 0 := by
    intro he
    have hh := lag_complement ha
    rw [he,mul_zero] at hh
    exact lag_ne univ (0 : K) hh.symm
  rcases quadraticChar_dichotomy hn with hh | hh <;> simp [hh]

/-- The special case of the external Serre curve bound needed here.
The degree is odd and the linear factors are distinct. This is an explicit
hypothesis, not a proved theorem of this development. -/
def SplitSerre (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∀ R : Finset K, Odd R.card →
    2 * |∑ x : K, quadraticChar K ((Lagrange.nodal R id).eval x)| ≤
      ((R.card : ℤ)-1) * (⌊2 * √(Fintype.card K)⌋₊ : ℤ)

/-- Theorem 2(1), finite evaluation sets, conditional on SplitSerre. -/
theorem serre_bound (hs : SplitSerre K) (hq : Odd (Fintype.card K))
    {T : Finset K} {k : ℕ} (ht : T.card = 2*k)
    (hc : ∃ v : K → K, (∀ a ∈ T, v a ≠ 0) ∧ SelfDualGRS T k v) :
    let q := Fintype.card K
    T.card * (2 + ⌊2 * √q⌋₊) ≤ (q-1) * ⌊2 * √q⌋₊ := by
  intro q
  obtain ⟨m,hm⟩ := hq
  have hle := card_le_univ T
  have ho : Odd Tᶜ.card := by rw [card_compl]; exact ⟨m-k,by omega⟩
  have h := hs Tᶜ ho
  rw [complement_sum ht hc,card_compl,Nat.cast_sub hle] at h
  have h' : (T.card : ℤ) * (2 + (⌊2 * √q⌋₊ : ℤ)) ≤
      ((q : ℤ)-1) * (⌊2 * √q⌋₊ : ℤ) := by unfold q; linarith
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (show 1 ≤ q from Fintype.card_pos)] at h'
  exact_mod_cast h'


section Squares
variable (F : Type*) [Field F] [Fintype F] [Algebra F K]

def basePoints (K : Type*) [Field K] [DecidableEq K] [Algebra F K] : Finset K :=
  univ.image (algebraMap F K)

omit [Fintype K] in
theorem base_card : (basePoints F K).card = Fintype.card F := by
  rw [basePoints,card_image_of_injective _ (algebraMap F K).injective,card_univ]

omit [Fintype K] in
theorem base_nodal :
    Lagrange.nodal (basePoints F K) id = (X : K[X]) ^ Fintype.card F - X := by
  apply Polynomial.eq_of_degree_le_of_eval_finset_eq (basePoints F K)
  · exact Lagrange.degree_nodal.le
  · rw [Lagrange.degree_nodal,base_card,degree_X_pow_sub_X Fintype.one_lt_card]
  · have hm : (X ^ Fintype.card F - X : K[X]).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (Fintype.one_lt_card (α := F)))
    exact Lagrange.nodal_monic.trans hm.symm
  intro x hx
  rw [show eval x (Lagrange.nodal (basePoints F K) id) = 0 from
    Lagrange.eval_nodal_at_node (v := id) hx]
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rw [eval_sub,eval_pow,eval_X,← map_pow,FiniteField.pow_card,sub_self]

omit [DecidableEq K] in
theorem conjugate_diff (hq : Fintype.card K = (Fintype.card F)^2) (x : K) :
    (x ^ (Fintype.card F) - x) ^ Fintype.card F = -(x ^ (Fintype.card F) - x) := by
  have h := map_sub (FiniteField.frobeniusAlgHom F K) (x ^ (Fintype.card F)) x
  simp only [FiniteField.coe_frobeniusAlgHom] at h
  rw [h, ← pow_mul, ← sq, ← hq, FiniteField.pow_card, neg_sub]

omit [DecidableEq K] in
omit [Algebra F K] in
theorem square_of_fixed (hq : Fintype.card K = (Fintype.card F)^2)
    (ho : Odd (Fintype.card F)) (h2 : ringChar K ≠ 2)
    {a : K} (ha : a ≠ 0) (he : a ^ Fintype.card F = a) : IsSquare a := by
  apply (FiniteField.isSquare_iff h2 ha).mpr
  have hp : a ^ (Fintype.card F - 1) = 1 := by
    apply mul_right_cancel₀ ha
    rw [← pow_succ,Nat.sub_add_cancel Fintype.card_pos,he,one_mul]
  obtain ⟨m,hm⟩ := ho
  have hh : Fintype.card K / 2 = (Fintype.card F - 1) * (m+1) := by
    rw [hq,hm,show 2*m+1-1 = 2*m by omega,
      show (2*m+1)^2 = 2 * (2*m*(m+1)) + 1 by ring]
    omega
  rw [hh,pow_mul,hp,one_pow]

/-- For a quadratic finite field extension the complementary set to the
base field supports self-dual GRS multipliers without any curve bound. -/
theorem square_grs (hq : Fintype.card K = (Fintype.card F)^2)
    (ho : Odd (Fintype.card F)) (h2 : ringChar K ≠ 2) :
    let T := (basePoints F K)ᶜ
    T.card = (Fintype.card F)^2 - Fintype.card F ∧ Even T.card ∧
      ∃ v : K → K, (∀ a ∈ T, v a ≠ 0) ∧ SelfDualGRS T (T.card/2) v := by
  intro T
  have ht : T.card = (Fintype.card F)^2 - Fintype.card F := by
    unfold T
    rw [card_compl,base_card,hq]
  have hev : Even T.card := by
    rw [ht]
    obtain ⟨m,hm⟩ := ho
    rw [hm,show (2*m+1)^2 = 2*m+1 + 2*(m*(2*m+1)) by ring]
    exact ⟨m*(2*m+1),by omega⟩
  refine ⟨ht,hev,(grs_criterion (by obtain ⟨t,he⟩ := hev; omega : T.card = 2*(T.card/2))).mpr
    (complement_char.mpr ?_)⟩
  have hd (x : K) (hx : x ∈ T) : x ^ Fintype.card F - x ≠ 0 := by
    have h : eval x (Lagrange.nodal (basePoints F K) id) ≠ 0 := by
      apply Lagrange.eval_nodal_not_at_node
      intro y hy
      exact fun he => mem_compl.mp hx (he.symm ▸ hy)
    rwa [base_nodal,eval_sub,eval_pow,eval_X] at h
  intro a ha b hb
  unfold T
  rw [compl_compl,base_nodal,eval_sub,eval_sub,eval_pow,eval_pow,eval_X,eval_X]
  have hs := square_of_fixed F hq ho h2 (mul_ne_zero (hd a ha) (hd b hb))
    (by rw [mul_pow,conjugate_diff F hq a,conjugate_diff F hq b,neg_mul_neg])
  have he := (quadraticChar_one_iff_isSquare (mul_ne_zero (hd a ha) (hd b hb))).mpr hs
  rw [map_mul] at he
  apply mul_right_cancel₀ (mt quadraticChar_eq_zero_iff.mp (hd b hb))
  rw [he,← sq,quadraticChar_sq_one (hd b hb)]

end Squares


/-- Attainment of the numerical ceiling when q is a square. -/
theorem square_value (r : ℕ) (hr : 1 ≤ r) :
    let q := r^2
    (q - r) * (2 + ⌊2 * √q⌋₊) = (q-1) * ⌊2 * √q⌋₊ := by
  intro q
  have hh : ⌊2 * √q⌋₊ = 2*r := by
    unfold q
    rw [Nat.cast_pow,Real.sqrt_sq (by positivity),← Nat.cast_ofNat (n := 2),← Nat.cast_mul,
      Nat.floor_natCast]
  have hqr : r ≤ q := by unfold q; nlinarith
  rw [hh]
  zify [hqr,hr.trans hqr]
  unfold q
  push_cast
  ring

/-- Algebraic strict improvement shared by both printed families. -/
theorem strict_serre {m q d : ℕ} (hd : 0 < d) (hm : 2*d+1 < m) (hq : q+d = m^2) :
    let n := q-m
    let s := ⌊2 * √q⌋₊
    (n : ℝ) < q - √q ∧ (q-1) * s < n * (2+s) := by
  intro n s
  have hmq : m ≤ q := by nlinarith
  have hmp : 1 ≤ m := by omega
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hmp
  have he : (q : ℝ) + d = (m : ℝ)^2 := by exact_mod_cast hq
  have hmd : 2*(d : ℝ)+1 < m := by exact_mod_cast hm
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : √q < m := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hfloor : s = 2*m-1 := by
    apply (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ 2*√q)).mpr
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    constructor
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow (2:ℝ) (√q), Real.sq_sqrt (by positivity)]
      nlinarith
    linarith
  constructor
  · unfold n
    rw [Nat.cast_sub hmq]
    linarith
  unfold n
  rw [hfloor]
  zify [hmq,hmp.trans hmq,show 1 ≤ 2*m by omega] at hq hm ⊢
  nlinarith

theorem strict_two {m q : ℕ} (hm : 7 ≤ m) (hr : m % 4 = 3) (hq : q+2 = m^2) :
    let n := q-m
    let s := ⌊2 * √q⌋₊
    q % 4 = 3 ∧ 4 ≤ n ∧ n % 4 = 0 ∧ (n : ℝ) < q-√q ∧ (q-1)*s < n*(2+s) := by
  have he := strict_serre (d := 2) (by decide) (by omega) hq
  have hq4 : (q+2) % 4 = 1 := by rw [hq,sq,Nat.mul_mod,hr]
  have hn : 4+m ≤ q := by nlinarith
  exact ⟨by omega,by omega,by omega,he⟩

theorem strict_eight {m q : ℕ} (hm : 19 ≤ m) (hr : Odd m) (hq : q+8 = m^2) :
    let n := q-m
    let s := ⌊2 * √q⌋₊
    q % 4 = 1 ∧ 2 ≤ n ∧ n % 2 = 0 ∧ (n : ℝ) < q-√q ∧ (q-1)*s < n*(2+s) := by
  have he := strict_serre (d := 8) (by decide) (by omega) hq
  have hn : 2+m ≤ q := by nlinarith
  obtain ⟨a,ha⟩ := hr
  have hq4 : (q+8) % 4 = 1 := by
    rw [hq,ha,show (2*a+1)^2 = 4*(a^2+a)+1 by ring]
    omega
  exact ⟨by omega,by omega,by omega,he⟩

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
