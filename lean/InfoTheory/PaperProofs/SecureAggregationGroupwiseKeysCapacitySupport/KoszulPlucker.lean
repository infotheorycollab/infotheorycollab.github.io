import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.LinearScheme
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Exterior-Algebra Koszul/Plücker Machinery (Lemmas 2–5 and Theorem 3 Part 1)

Formalizes the concrete characteristic-free exterior-algebra machinery and all four lemmas
behind **Theorem 3 Part 1** (`thm:koszul-scheme`):
- **Lemma 2** (`lem:cv-iso` / `lem_cv_iso`): Confluent-Vandermonde Isomorphism.
- **Lemma 3** (`lem:r1-rank` / `lem_r1_rank`): Full Round-1 Privacy Rank.
- **Lemma 4** (`lem:koszul` / `lem_koszul`): Koszul Cancellation Identity.
- **Lemma 5** (`lem:euler-pack` / `lem_euler_pack`): Invertibility of `d`-Copy Exterior Packing.
- **Theorem 3 Part 1** (`thm:koszul-scheme` / `thm_koszul_scheme_part1`): Optimal deterministic
  exterior-algebra scheme on `K_K^{(S)}` for `2 ≤ S ≤ K - U`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Concrete Exterior Powers over an Arbitrary Field `F` -/

section ExteriorAlgebra

variable {F : Type} [Field F]

/-- The `k`-th exterior power `⋀^k F^N` represented concretely as functions on `k`-subsets of `Fin N`. -/
abbrev ExtPow (F : Type) (N k : ℕ) := {I : Finset (Fin N) // I.card = k} → F

/-- Insertion sign `sgn(c, I) = (-1)^{|{x ∈ I : x < c}|}` in `F`. -/
def extSgn {N : ℕ} (c : Fin N) (I : Finset (Fin N)) : F :=
  if (I.filter (fun x => x < c)).card % 2 = 0 then 1 else -1

lemma extSgn_mul_self {N : ℕ} (c : Fin N) (I : Finset (Fin N)) :
    (extSgn (F := F) c I) * (extSgn (F := F) c I) = 1 := by
  unfold extSgn; split_ifs <;> ring

lemma extSgn_insert_of_lt {N : ℕ} {a b : Fin N} {I : Finset (Fin N)}
    (hab : a < b) (ha : a ∉ I) :
    extSgn (F := F) b (insert a I) = - extSgn (F := F) b I := by
  unfold extSgn
  have hf : (insert a I).filter (fun x => x < b) = insert a (I.filter (fun x => x < b)) := by
    rw [Finset.filter_insert, if_pos hab]
  have hnot : a ∉ I.filter (fun x => x < b) := fun h => ha (Finset.mem_filter.mp h).1
  rw [hf, Finset.card_insert_of_notMem hnot]
  by_cases h : (I.filter (fun x => x < b)).card % 2 = 0
  · have h1 : ((I.filter (fun x => x < b)).card + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : ((I.filter (fun x => x < b)).card + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, neg_neg]

lemma extSgn_insert_of_gt {N : ℕ} {a b : Fin N} {I : Finset (Fin N)}
    (hab : b < a) :
    extSgn (F := F) b (insert a I) = extSgn (F := F) b I := by
  unfold extSgn
  have hnotlt : ¬ (a < b) := not_lt.mpr (le_of_lt hab)
  rw [Finset.filter_insert, if_neg hnotlt]

/-- Wedge product by a standard basis vector `e_s ∧ α`. -/
def wedgeBasis {N k : ℕ} (s : Fin N) (α : ExtPow F N k) : ExtPow F N (k + 1) :=
  fun J =>
    if hs : s ∈ J.1 then
      extSgn (F := F) s (J.1.erase s) * α ⟨J.1.erase s, by rw [Finset.card_erase_of_mem hs, J.2]; simp⟩
    else 0

/-- Interior product by a dual basis vector `ι_{e_c*}(α)`. -/
def iotaBasis {N k : ℕ} (c : Fin N) (α : ExtPow F N (k + 1)) : ExtPow F N k :=
  fun I =>
    if hc : c ∉ I.1 then
      extSgn (F := F) c I.1 * α ⟨insert c I.1, by rw [Finset.card_insert_of_notMem hc, I.2]⟩
    else 0

/-- Wedge product by an arbitrary vector `v ∧ α = ∑_s v_s (e_s ∧ α)`. -/
def wedgeVec {N k : ℕ} (v : Fin N → F) (α : ExtPow F N k) : ExtPow F N (k + 1) :=
  fun J => ∑ s : Fin N, v s * wedgeBasis s α J

lemma wedgeBasis_add {N k : ℕ} (s : Fin N) (α β : ExtPow F N k) :
    wedgeBasis s (α + β) = wedgeBasis s α + wedgeBasis s β := by
  funext J; dsimp [wedgeBasis, Pi.add_apply]; split_ifs <;> ring

lemma wedgeBasis_smul {N k : ℕ} (s : Fin N) (c : F) (α : ExtPow F N k) :
    wedgeBasis s (c • α) = c • wedgeBasis s α := by
  funext J; dsimp [wedgeBasis, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma iotaBasis_add {N k : ℕ} (c : Fin N) (α β : ExtPow F N (k + 1)) :
    iotaBasis c (α + β) = iotaBasis c α + iotaBasis c β := by
  funext I; dsimp [iotaBasis, Pi.add_apply]; split_ifs <;> ring

lemma iotaBasis_smul {N k : ℕ} (c : Fin N) (a : F) (α : ExtPow F N (k + 1)) :
    iotaBasis c (a • α) = a • iotaBasis c α := by
  funext I; dsimp [iotaBasis, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma wedgeVec_add_left {N k : ℕ} (u v : Fin N → F) (α : ExtPow F N k) :
    wedgeVec (u + v) α = wedgeVec u α + wedgeVec v α := by
  funext J; simp only [wedgeVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma wedgeVec_add_right {N k : ℕ} (v : Fin N → F) (α β : ExtPow F N k) :
    wedgeVec v (α + β) = wedgeVec v α + wedgeVec v β := by
  funext J; simp only [wedgeVec, wedgeBasis_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma wedgeVec_smul_left {N k : ℕ} (c : F) (v : Fin N → F) (α : ExtPow F N k) :
    wedgeVec (c • v) α = c • wedgeVec v α := by
  funext J; simp only [wedgeVec, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma wedgeVec_smul_right {N k : ℕ} (c : F) (v : Fin N → F) (α : ExtPow F N k) :
    wedgeVec v (c • α) = c • wedgeVec v α := by
  funext J
  simp only [wedgeVec, wedgeBasis_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma wedgeVec_zero_left {N k : ℕ} (α : ExtPow F N k) :
    wedgeVec (0 : Fin N → F) α = 0 := by
  funext J; simp [wedgeVec]

lemma wedgeVec_zero_right {N k : ℕ} (v : Fin N → F) :
    wedgeVec v (0 : ExtPow F N k) = 0 := by
  funext J; simp [wedgeVec, wedgeBasis]

lemma wedgeVec_sum_left {N k : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin N → F)
    (α : ExtPow F N k) :
    wedgeVec (fun j => ∑ i ∈ s, v i j) α = ∑ i ∈ s, wedgeVec (v i) α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact wedgeVec_zero_left α
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hfun : (fun j => v a j + ∑ i ∈ t, v i j) = v a + (fun j => ∑ i ∈ t, v i j) := rfl
    rw [hfun, wedgeVec_add_left, ih]

/-- Standard basis element `e_s ∧ e_s ∧ α = 0` in every characteristic. -/
lemma wedgeBasis_wedgeBasis_self {N k : ℕ} (s : Fin N) (α : ExtPow F N k) :
    wedgeBasis s (wedgeBasis s α) = 0 := by
  funext J; dsimp [wedgeBasis]
  by_cases hs : s ∈ J.1
  · simp [hs]
  · simp [hs]

/-- Anticommutativity of basis wedges: `e_a ∧ e_b ∧ α = - (e_b ∧ e_a ∧ α)` for `a ≠ b`. -/
lemma wedgeBasis_anticomm {N k : ℕ} {a b : Fin N} (hab : a ≠ b) (α : ExtPow F N k) :
    wedgeBasis a (wedgeBasis b α) = - wedgeBasis b (wedgeBasis a α) := by
  funext J; dsimp [wedgeBasis, Pi.neg_apply]
  by_cases ha : a ∈ J.1
  · by_cases hb : b ∈ J.1
    · have hba : b ∈ J.1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hab' : a ∈ J.1.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      simp only [ha, hb, hba, hab', ↓reduceDIte]
      have her : (J.1.erase a).erase b = (J.1.erase b).erase a := Finset.erase_right_comm
      let K := (J.1.erase a).erase b
      have hKa : J.1.erase b = insert a K := by
        dsimp only [K]; rw [her]; exact (Finset.insert_erase hab').symm
      have hKb : J.1.erase a = insert b K := (Finset.insert_erase hba).symm
      have haK : a ∉ K := by simp [K]
      have hbK : b ∉ K := by simp [K]
      have hval : α ⟨(J.1.erase a).erase b, by rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha, J.2]; simp⟩ =
          α ⟨(J.1.erase b).erase a, by rw [Finset.card_erase_of_mem hab', Finset.card_erase_of_mem hb, J.2]; simp⟩ :=
        congrArg α (Subtype.ext her)
      have hKeq : (J.1.erase b).erase a = K := her.symm
      have hs_er : extSgn (F := F) a ((J.1.erase b).erase a) = extSgn (F := F) a K :=
        congrArg (extSgn a) hKeq
      rw [hval, hs_er]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hs1 : extSgn (F := F) a (J.1.erase a) = extSgn (F := F) a K := by
          rw [hKb]; exact extSgn_insert_of_gt hlt
        have hs2 : extSgn (F := F) b (J.1.erase b) = - extSgn (F := F) b K := by
          rw [hKa]; exact extSgn_insert_of_lt hlt haK
        rw [hs1, hs2]; change extSgn (F := F) a K * (extSgn (F := F) b K * _) = _; ring
      · have hs1 : extSgn (F := F) a (J.1.erase a) = - extSgn (F := F) a K := by
          rw [hKb]; exact extSgn_insert_of_lt hgt hbK
        have hs2 : extSgn (F := F) b (J.1.erase b) = extSgn (F := F) b K := by
          rw [hKa]; exact extSgn_insert_of_gt hgt
        rw [hs1, hs2]; change (-extSgn (F := F) a K) * (extSgn (F := F) b K * _) = _; ring
    · have hba : b ∉ J.1.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      simp [ha, hb, hba]
  · by_cases hb : b ∈ J.1
    · have hab' : a ∉ J.1.erase b := fun h => ha (Finset.mem_of_mem_erase h)
      simp [ha, hb, hab']
    · simp [ha, hb]

/-- Characteristic-free alternating property: `v ∧ (v ∧ α) = 0` over EVERY field `F` (including `char = 2`). -/
lemma wedgeVec_wedgeVec_self {N k : ℕ} (v : Fin N → F) (α : ExtPow F N k) :
    wedgeVec v (wedgeVec v α) = 0 := by
  funext J
  dsimp [wedgeVec]
  have h1 : ∀ a : Fin N, wedgeBasis a (fun J' => ∑ b : Fin N, v b * wedgeBasis b α J') J =
      ∑ b : Fin N, v b * wedgeBasis a (wedgeBasis b α) J := by
    intro a; dsimp [wedgeBasis]
    split_ifs with ha
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    · simp
  have h2 : (∑ a : Fin N, v a * wedgeBasis a (fun J' => ∑ b : Fin N, v b * wedgeBasis b α J') J) =
      ∑ a : Fin N, ∑ b : Fin N, v a * (v b * wedgeBasis a (wedgeBasis b α) J) :=
    Finset.sum_congr rfl fun a _ => by rw [h1 a, Finset.mul_sum]
  change (∑ a : Fin N, v a * wedgeBasis a (fun J' => ∑ b : Fin N, v b * wedgeBasis b α J') J) = 0
  rw [h2]
  -- Split into diagonal `a = b` (zero by `wedgeBasis_wedgeBasis_self`) and unordered pairs `{a, b}` (`a < b` + `b < a` cancel)
  have hdiag : ∀ a : Fin N, v a * (v a * wedgeBasis a (wedgeBasis a α) J) = 0 := fun a => by
    have h0 : wedgeBasis a (wedgeBasis a α) J = 0 := congrFun (wedgeBasis_wedgeBasis_self a α) J
    rw [h0]; ring
  have hpair : ∀ a b : Fin N, a ≠ b →
      v a * (v b * wedgeBasis a (wedgeBasis b α) J) +
      v b * (v a * wedgeBasis b (wedgeBasis a α) J) = 0 := fun a b hab => by
    rw [wedgeBasis_anticomm hab]; dsimp [Pi.neg_apply]; ring
  let g (a b : Fin N) : F := v a * (v b * wedgeBasis a (wedgeBasis b α) J)
  change ∑ a : Fin N, ∑ b : Fin N, g a b = 0
  have hsplit : (∑ a : Fin N, ∑ b : Fin N, g a b) =
      (∑ a : Fin N, g a a) +
      (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b), (g a b + g b a)) := by
    have h1 : ∀ a : Fin N, (∑ b : Fin N, g a b) =
        g a a + (∑ b ∈ Finset.univ.filter (fun b => a < b), g a b) +
        (∑ b ∈ Finset.univ.filter (fun b => b < a), g a b) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hpart : (Finset.univ.erase a : Finset (Fin N)) =
          Finset.univ.filter (fun b => a < b) ∪ Finset.univ.filter (fun b => b < a) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt.trans or_comm
      have hdisj : Disjoint (Finset.univ.filter (fun b => a < b)) (Finset.univ.filter (fun b => b < a)) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.sum_union hdisj]; ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => b < a), g a b) =
        ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b), g b a := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap]; ring
  rw [hsplit]
  have hz1 : (∑ a : Fin N, g a a) = 0 := Finset.sum_eq_zero fun a _ => hdiag a
  have hz2 : (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b), (g a b + g b a)) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb =>
      hpair a b (ne_of_lt (Finset.mem_filter.mp hb).2)
  rw [hz1, hz2, add_zero]

/-- Anticommutativity of vector wedges: `u ∧ (v ∧ α) = - (v ∧ (u ∧ α))`. -/
lemma wedgeVec_anticomm {N k : ℕ} (u v : Fin N → F) (α : ExtPow F N k) :
    wedgeVec u (wedgeVec v α) = - wedgeVec v (wedgeVec u α) := by
  have h := wedgeVec_wedgeVec_self (u + v) α
  rw [wedgeVec_add_left u v (wedgeVec (u + v) α),
      wedgeVec_add_left u v α,
      wedgeVec_add_right u (wedgeVec u α) (wedgeVec v α),
      wedgeVec_add_right v (wedgeVec u α) (wedgeVec v α),
      wedgeVec_wedgeVec_self u α, wedgeVec_wedgeVec_self v α, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Cartan/Leibniz identity for degree `0`: `ι_{e_c*}(e_s ∧ α) = δ_{c, s} α`. -/
lemma iotaBasis_wedgeBasis_zero {N : ℕ} (c s : Fin N) (α : ExtPow F N 0) :
    iotaBasis c (wedgeBasis s α) = if c = s then α else 0 := by
  funext I
  have hI : I.1 = ∅ := Finset.card_eq_zero.mp I.2
  dsimp [iotaBasis, wedgeBasis]
  have hc : c ∉ I.1 := by simp [hI]
  rw [dif_pos hc]
  by_cases hcs : c = s
  · subst hcs
    simp only [↓reduceIte, Finset.mem_insert_self, ↓reduceDIte]
    have her : (insert c I.1).erase c = I.1 := Finset.erase_insert hc
    have hsub : (⟨(insert c I.1).erase c, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _),
        Finset.card_insert_of_notMem hc, I.2]⟩ : {J : Finset (Fin N) // J.card = 0}) = I :=
      Subtype.ext her
    rw [hsub]
    rw [her, ← mul_assoc, extSgn_mul_self, one_mul]
  · have hs : s ∉ insert c I.1 := by simp [hI, Ne.symm hcs]
    simp [hcs, hs]

/-- Cartan/Leibniz identity for degree `k + 1`:
    `ι_{e_c*}(e_s ∧ α) = δ_{c, s} α - e_s ∧ ι_{e_c*}(α)`. -/
lemma iotaBasis_wedgeBasis_succ {N k : ℕ} (c s : Fin N) (α : ExtPow F N (k + 1)) :
    iotaBasis c (wedgeBasis s α) = (if c = s then α else 0) - wedgeBasis s (iotaBasis c α) := by
  funext I
  dsimp [iotaBasis, wedgeBasis, Pi.sub_apply]
  by_cases hcs : c = s
  · subst hcs
    simp only [↓reduceIte]
    by_cases hc : c ∈ I.1
    · have hce : c ∉ I.1.erase c := Finset.notMem_erase c I.1
      simp only [hc, hce, not_true_eq_false, not_false_eq_true, ↓reduceDIte]
      have hins : insert c (I.1.erase c) = I.1 := Finset.insert_erase hc
      have hsub : (⟨insert c (I.1.erase c), by
          rw [Finset.card_insert_of_notMem hce, Finset.card_erase_of_mem hc, I.2]; omega⟩ :
          {J : Finset (Fin N) // J.card = k + 1}) = I := Subtype.ext hins
      rw [hsub, ← mul_assoc, extSgn_mul_self, one_mul, sub_self]
    · simp only [hc, not_false_eq_true, ↓reduceDIte, Finset.mem_insert_self, sub_zero]
      have her : (insert c I.1).erase c = I.1 := Finset.erase_insert hc
      have hsub : (⟨(insert c I.1).erase c, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _),
              Finset.card_insert_of_notMem hc, I.2]; omega⟩ :
          {J : Finset (Fin N) // J.card = k + 1}) = I := Subtype.ext her
      rw [hsub, her, ← mul_assoc, extSgn_mul_self, one_mul]
  · simp only [hcs, ↓reduceIte, Pi.zero_apply, zero_sub]
    by_cases hc : c ∈ I.1
    · simp only [hc, not_true_eq_false, ↓reduceDIte]
      by_cases hs : s ∈ I.1
      · have hce : c ∈ I.1.erase s := Finset.mem_erase.mpr ⟨hcs, hc⟩
        simp [hs, hce]
      · simp [hs]
    · simp only [hc, not_false_eq_true, ↓reduceDIte]
      by_cases hs : s ∈ I.1
      · have hs' : s ∈ insert c I.1 := Finset.mem_insert_of_mem hs
        have hce : c ∉ I.1.erase s := fun h => hc (Finset.mem_of_mem_erase h)
        simp only [hs, hs', hce, not_false_eq_true, ↓reduceDIte]
        have heq : (insert c I.1).erase s = insert c (I.1.erase s) := Finset.erase_insert_of_ne hcs
        have hsub : (⟨(insert c I.1).erase s, by
            rw [Finset.card_erase_of_mem hs', Finset.card_insert_of_notMem hc, I.2]; omega⟩ :
            {J : Finset (Fin N) // J.card = k + 1}) =
            ⟨insert c (I.1.erase s), by
              rw [Finset.card_insert_of_notMem hce, Finset.card_erase_of_mem hs, I.2]; omega⟩ :=
          Subtype.ext heq
        rw [hsub]
        have hI_ins : I.1 = insert s (I.1.erase s) := (Finset.insert_erase hs).symm
        rcases lt_or_gt_of_ne hcs with hlt | hgt
        · have hs1 : extSgn (F := F) c I.1 = extSgn (F := F) c (I.1.erase s) := by
            conv_lhs => rw [hI_ins]
            exact extSgn_insert_of_gt hlt
          have hs2 : extSgn (F := F) s ((insert c I.1).erase s) = - extSgn (F := F) s (I.1.erase s) := by
            rw [heq]; exact extSgn_insert_of_lt hlt hce
          rw [hs1, hs2]; ring
        · have hs1 : extSgn (F := F) c I.1 = - extSgn (F := F) c (I.1.erase s) := by
            conv_lhs => rw [hI_ins]
            exact extSgn_insert_of_lt hgt (Finset.notMem_erase s I.1)
          have hs2 : extSgn (F := F) s ((insert c I.1).erase s) = extSgn (F := F) s (I.1.erase s) := by
            rw [heq]; exact extSgn_insert_of_gt hgt
          rw [hs1, hs2]; ring
      · have hs' : s ∉ insert c I.1 := by simp [hs, Ne.symm hcs]
        simp [hs, hs']

/-- Euler number-operator identity: `∑_c e_c ∧ ι_{e_c*}(α) = (k + 1) • α` over EVERY field `F`. -/
lemma sum_wedgeBasis_iotaBasis {N k : ℕ} (α : ExtPow F N (k + 1)) :
    (∑ c : Fin N, wedgeBasis c (iotaBasis c α)) = ((k + 1 : ℕ) : F) • α := by
  funext I
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ c : Fin N, wedgeBasis c (iotaBasis c α) I = if c ∈ I.1 then α I else 0 := by
    intro c; dsimp [wedgeBasis, iotaBasis]
    by_cases hc : c ∈ I.1
    · have hce : c ∉ I.1.erase c := Finset.notMem_erase c I.1
      simp only [hc, hce, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
      have hins : insert c (I.1.erase c) = I.1 := Finset.insert_erase hc
      have hsub : (⟨insert c (I.1.erase c), by
          rw [Finset.card_insert_of_notMem hce, Finset.card_erase_of_mem hc, I.2]; omega⟩ :
          {J : Finset (Fin N) // J.card = k + 1}) = I := Subtype.ext hins
      rw [hsub, ← mul_assoc, extSgn_mul_self, one_mul]
    · simp [hc]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, I.2]

/-- Wedge product of a list of vectors `v₁ ∧ ⋯ ∧ v_k ∈ ⋀^k F^N`. -/
def wedgeList {N : ℕ} : (vs : List (Fin N → F)) → ExtPow F N vs.length
  | [] => fun _ => 1
  | v :: vs => wedgeVec v (wedgeList vs)

/-- Wedging `u` with `v₁ ∧ ⋯ ∧ v_k` vanishes whenever `u` is one of the `v_j`. -/
lemma wedgeVec_wedgeList_mem {N : ℕ} (u : Fin N → F) :
    ∀ (vs : List (Fin N → F)), u ∈ vs → wedgeVec u (wedgeList vs) = 0
  | [], h => by simp at h
  | v :: vs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact wedgeVec_wedgeVec_self u (wedgeList vs)
    · dsimp [wedgeList]
      rw [wedgeVec_anticomm u v (wedgeList vs), wedgeVec_wedgeList_mem u vs hmem,
          wedgeVec_zero_right, neg_zero]

/-- Wedging `u` with `v₁ ∧ ⋯ ∧ v_k` vanishes whenever `u ∈ span {v₁, ..., v_k}`. -/
lemma wedgeVec_mem_span_wedgeList_eq_zero {N : ℕ} {vs : List (Fin N → F)} {u : Fin N → F}
    (hu : u ∈ Submodule.span F {v | v ∈ vs}) :
    wedgeVec u (wedgeList vs) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · intro x hx; exact wedgeVec_wedgeList_mem x vs hx
  · exact wedgeVec_zero_left (wedgeList vs)
  · intro x y _ _ hx hy; rw [wedgeVec_add_left, hx, hy, add_zero]
  · intro a x _ hx; rw [wedgeVec_smul_left, hx, smul_zero]

/-! ### 2. Lemma 5 (`lem:euler-pack`): Invertibility of `d`-Copy Exterior Packing -/

/-- The `d`-copy exterior packing linear map `Φ_ℓ : (⋀^ℓ F^d)^d → (⋀^ℓ F^d)^d`
    given by `(Φ_ℓ W)_s = ∑_c ι_{e_c*}(e_s ∧ W^{(c)})`. -/
def eulerPackMap (F : Type) [Field F] (d ℓ : ℕ) :
    (Fin d → ExtPow F d ℓ) →ₗ[F] (Fin d → ExtPow F d ℓ) where
  toFun W s := ∑ c : Fin d, iotaBasis c (wedgeBasis s (W c))
  map_add' W₁ W₂ := by
    funext s I
    simp only [Pi.add_apply, wedgeBasis_add, iotaBasis_add, Finset.sum_apply, Finset.sum_add_distrib]
  map_smul' a W := by
    funext s I
    simp only [Pi.smul_apply, wedgeBasis_smul, iotaBasis_smul, Finset.sum_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]

/-- **Lemma 5 (`lem:euler-pack`)**: Invertibility of `d`-Copy Exterior Packing.
    Whenever `ℓ = 0` or `((d - ℓ : ℕ) : F) ≠ 0` (i.e., `char(F) ∤ (d - ℓ)`),
    `Φ_ℓ : (⋀^ℓ F^d)^d → (⋀^ℓ F^d)^d` is a bijection. -/
theorem lem_euler_pack {d ℓ : ℕ} (hℓ : ℓ < d)
    (hchar : ℓ = 0 ∨ ((d - ℓ : ℕ) : F) ≠ 0) :
    Function.Bijective (eulerPackMap F d ℓ) := by
  have hinj : Function.Injective (eulerPackMap F d ℓ) := by
    rw [injective_iff_map_eq_zero]
    intro W hW
    cases ℓ with
    | zero =>
      funext s
      have hs := congrFun hW s
      dsimp [eulerPackMap] at hs
      simp_rw [iotaBasis_wedgeBasis_zero] at hs
      simp at hs
      exact hs
    | succ ℓ' =>
      have hchar' : ((d - (ℓ' + 1) : ℕ) : F) ≠ 0 := hchar.resolve_left (by omega)
      let Ω : ExtPow F d ℓ' := ∑ c : Fin d, iotaBasis c (W c)
      have hWs : ∀ s : Fin d, W s = wedgeBasis s Ω := by
        intro s
        have hs := congrFun hW s
        dsimp [eulerPackMap] at hs
        simp_rw [iotaBasis_wedgeBasis_succ] at hs
        rw [Finset.sum_sub_distrib] at hs
        have h1 : (∑ c : Fin d, if c = s then W c else 0) = W s := by simp
        have h2 : (∑ c : Fin d, wedgeBasis s (iotaBasis c (W c))) = wedgeBasis s Ω := by
          funext I
          rw [Finset.sum_apply]
          dsimp [wedgeBasis, Ω]
          split_ifs with hsI
          · rw [Finset.sum_apply, Finset.mul_sum]
          · simp
        rw [h1, h2] at hs
        exact sub_eq_zero.mp hs
      have hΩ_eq : Ω = ∑ c : Fin d, iotaBasis c (wedgeBasis c Ω) := by
        dsimp only [Ω]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hWs c]
      have hΩ_calc : (∑ c : Fin d, iotaBasis c (wedgeBasis c Ω)) =
          ((d : F) - (ℓ' : F)) • Ω := by
        cases ℓ' with
        | zero =>
          simp_rw [iotaBasis_wedgeBasis_zero, ite_true]
          funext I
          simp [Finset.sum_apply, Finset.sum_const, nsmul_eq_mul]
        | succ ℓ'' =>
          simp_rw [iotaBasis_wedgeBasis_succ, ite_true]
          rw [Finset.sum_sub_distrib, sum_wedgeBasis_iotaBasis]
          funext I
          simp [Finset.sum_apply, Finset.sum_const, nsmul_eq_mul, sub_mul]
      have hdiff : ((d - (ℓ' + 1) : ℕ) : F) • Ω = 0 := by
        have hcast : ((d - (ℓ' + 1) : ℕ) : F) = (d : F) - (ℓ' : F) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        funext I
        have hI := congrFun (hΩ_eq.trans hΩ_calc) I
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hI ⊢
        linear_combination -hI
      have hΩ0 : Ω = 0 := (smul_eq_zero.mp hdiff).resolve_left hchar'
      funext s
      rw [hWs s, hΩ0]
      funext I; simp [wedgeBasis]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end ExteriorAlgebra

/-! ### 3. Lemma 2 (`lem:cv-iso`): Confluent-Vandermonde Isomorphism -/

section ConfluentVandermonde

variable {F : Type} [Field F]

/-- The confluent Vandermonde matrix `CV_i` of size `U × (d + (K - 1))` on Taylor functionals
    `δ_0, ..., δ_{d-1}` and evaluation functionals `ev_k` (`k ≠ i`). -/
def cvMatrix {K U d : ℕ} (a : Fin K → F) (i : Fin K) :
    Matrix (Fin U) (Fin d ⊕ {k : Fin K // k ≠ i}) F
  | row, Sum.inl s => if row.1 = s.1 then 1 else 0
  | row, Sum.inr k => a k.1 ^ row.1

/-- The lifting matrix `V̂_i` of size `(d + m) × (d + (K - 1))` sending `δ_s ↦ e_s` and
    `ev_k ↦ v(a_k) = ∑_{j=0}^{m-1} a_k^{U+j} e_{d+j}`. -/
def vHatMatrix {K U d m : ℕ} (a : Fin K → F) (i : Fin K) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ {k : Fin K // k ≠ i}) F
  | Sum.inl s, Sum.inl s' => if s = s' then 1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr j, Sum.inr k => a k.1 ^ (U + j.1)

/-- **Lemma 2 (`lem:cv-iso`)**: Confluent-Vandermonde Isomorphism.
    For distinct evaluation points `a_1, ..., a_K ∈ F`, `U + m = K - 1`, and `d ≤ U`,
    the restriction of `V̂_i` to `ker(CV_i)` is a linear isomorphism onto `F^{d + m}`. -/
theorem lem_cv_iso {K U d m : ℕ} (hUm : U + m = K - 1) (_hdU : d ≤ U)
    (a : Fin K → F) (ha_inj : Function.Injective a) (i : Fin K) :
    Function.Bijective
      (fun x : LinearMap.ker (Matrix.mulVecLin (cvMatrix (U := U) (d := d) a i)) =>
        Matrix.mulVec (vHatMatrix (U := U) (d := d) (m := m) a i) x.1) := by
  have hcard_col : Fintype.card {k : Fin K // k ≠ i} = K - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {k : Fin K // k = i} = 1 := Fintype.card_unique
    rw [h1]
  have hstack_inj : ∀ x : Fin d ⊕ {k : Fin K // k ≠ i} → F,
      Matrix.mulVec (cvMatrix (U := U) a i) x = 0 →
      Matrix.mulVec (vHatMatrix (U := U) (m := m) a i) x = 0 → x = 0 := by
    intro x hcv hvhat
    -- First, the `Fin d` rows of `vHatMatrix` directly force `x (Sum.inl s) = 0`!
    have hx_inl : ∀ s : Fin d, x (Sum.inl s) = 0 := by
      intro s
      have hs := congrFun hvhat (Sum.inl s)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vHatMatrix,
        zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply] at hs
      simpa using hs
    -- Next, for the `{k // k ≠ i}` coordinates `y k := x (Sum.inr k)`, the `U` rows of `CV_i`
    -- and the `m` rows of `V̂_i` give `∑_k a_k^r y_k = 0` for all `0 ≤ r < U + m = K - 1`!
    let eqv : Fin (K - 1) ≃ {k : Fin K // k ≠ i} := (Fintype.equivFinOfCardEq hcard_col).symm
    let y : Fin (K - 1) → F := fun r => x (Sum.inr (eqv r))
    let a' : Fin (K - 1) → F := fun r => a (eqv r).1
    have hV_zero : Matrix.mulVec (Matrix.vandermonde a').transpose y = 0 := by
      funext r
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply]
      by_cases hr : r.1 < U
      · have hrow := congrFun hcv ⟨r.1, hr⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cvMatrix, Pi.zero_apply] at hrow
        have h1 : (∑ s : Fin d, (if r.1 = s.1 then (1 : F) else 0) * x (Sum.inl s)) = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [hx_inl s, mul_zero]
        rw [h1, zero_add] at hrow
        have h2 : (∑ j : Fin (K - 1), a' j ^ r.1 * y j) =
            ∑ k : {k : Fin K // k ≠ i}, a k.1 ^ r.1 * x (Sum.inr k) :=
          Fintype.sum_equiv eqv _ _ (fun _ => rfl)
        rw [h2]; exact hrow
      · have hrm : r.1 - U < m := by omega
        have hrow := congrFun hvhat (Sum.inr ⟨r.1 - U, hrm⟩)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vHatMatrix,
          zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply] at hrow
        have heq : U + (r.1 - U) = r.1 := by omega
        simp_rw [heq] at hrow
        have h2 : (∑ j : Fin (K - 1), a' j ^ r.1 * y j) =
            ∑ k : {k : Fin K // k ≠ i}, a k.1 ^ r.1 * x (Sum.inr k) :=
          Fintype.sum_equiv eqv _ _ (fun _ => rfl)
        rw [h2]; exact hrow
    have hdet : (Matrix.vandermonde a').transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun r1 _ => Finset.prod_ne_zero_iff.mpr fun r2 hr2 => ?_
      rw [Finset.mem_Ioi] at hr2
      exact sub_ne_zero.mpr fun h => ne_of_gt hr2 (eqv.injective (Subtype.ext (ha_inj h)))
    have hy0 : y = 0 := by
      have hmul := congrArg (Matrix.mulVec ((Matrix.vandermonde a').transpose)⁻¹) hV_zero
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    funext idx
    cases idx with
    | inl s => exact hx_inl s
    | inr k =>
      have hk := congrFun hy0 (eqv.symm k)
      simpa [y] using hk
  -- Hence the linear map `ker(CV_i) → F^{d+m}` is injective
  let φ : LinearMap.ker (Matrix.mulVecLin (cvMatrix (U := U) a i)) →ₗ[F] (Fin d ⊕ Fin m → F) :=
    (Matrix.mulVecLin (vHatMatrix (U := U) (m := m) a i)).comp (Submodule.subtype _)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨x, hx⟩ h0
    exact Subtype.ext (hstack_inj x hx h0)
  -- Check `finrank (ker CV_i) ≥ d + m` via rank-nullity (`finrank ker + finrank range = d + (K - 1)` and `finrank range ≤ U`)
  have hdim_ge : Module.finrank F (Fin d ⊕ Fin m → F) ≤
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin (cvMatrix (U := U) (d := d) a i))) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (cvMatrix (U := U) (d := d) a i))
    have hdom : Module.finrank F (Fin d ⊕ {k : Fin K // k ≠ i} → F) = d + (K - 1) := by
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, hcard_col]
    have hrng : Module.finrank F (LinearMap.range (Matrix.mulVecLin (cvMatrix (U := U) (d := d) a i))) ≤ U := by
      calc _ ≤ Module.finrank F (Fin U → F) := Submodule.finrank_le _
        _ = U := by rw [Module.finrank_pi, Fintype.card_fin]
    have hcod : Module.finrank F (Fin d ⊕ Fin m → F) = d + m := by
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hdim_le : Module.finrank F (LinearMap.ker (Matrix.mulVecLin (cvMatrix (U := U) (d := d) a i))) ≤
      Module.finrank F (Fin d ⊕ Fin m → F) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hdim_eq : Module.finrank F (LinearMap.ker (Matrix.mulVecLin (cvMatrix (U := U) (d := d) a i))) =
      Module.finrank F (Fin d ⊕ Fin m → F) := le_antisymm hdim_le hdim_ge
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

end ConfluentVandermonde

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
