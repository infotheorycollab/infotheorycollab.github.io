import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General-Alphabet Definitions for Locally Private Independence Testing

Core definitions on `Fin k × Fin k` for `k ≥ 2`:
- Scaled product overlap `L(P)` (`scaledOverlap`)
- Feasibility threshold `h(k)` (`hParam`), `F = k(1 - α)` (`FParam`), `g = 1 + (F - √k)_+` (`gParam`)
- Alternative set `ℱ(k, α)` (`AlternativeK`)
- Centered covariance Frobenius squared norm `‖P - p qᵀ‖_F²` (`frobeniusSqK`)
- Variational functional `R(k, α)` (`variationalK`)
- Diagonal law `diag(p)` (`diagDist`) and uniform diagonal witness `P_diag` (`uniformDiag`)
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-- Threshold `h(k) = ⌊√k⌋ + (√k - ⌊√k⌋)²`. -/
noncomputable def hParam (k : ℕ) : ℝ :=
  (⌊Real.sqrt k⌋₊ : ℝ) + (Real.sqrt k - (⌊Real.sqrt k⌋₊ : ℝ)) ^ 2

/-- Scaled feasibility parameter `F = k(1 - α)`. -/
def FParam (k : ℕ) (α : ℝ) : ℝ := (k : ℝ) * (1 - α)

/-- Excess parameter `g = 1 + (F - √k)_+`. -/
noncomputable def gParam (k : ℕ) (α : ℝ) : ℝ :=
  1 + max (FParam k α - Real.sqrt k) 0

/-- Overlap `ov(P, a ⊗ b) = ∑_{i,j} min(P_{ij}, a_i b_j)`. -/
def prodOverlap {k : ℕ} (P : ProbDist (Fin k × Fin k)) (a b : ProbDist (Fin k)) : ℝ :=
  ∑ x : Fin k × Fin k, min (P.pmf x) ((a.prod b).pmf x)

/-- Total-variation distance from `P` to the product manifold `Prod_k`. -/
noncomputable def tvToProd {k : ℕ} (P : ProbDist (Fin k × Fin k)) : ℝ :=
  sInf { r : ℝ | ∃ a b : ProbDist (Fin k), r = tvDistance P (a.prod b) }

/-- Scaled product overlap `L(P) = k (1 - TV(P, Prod_k))`. -/
noncomputable def scaledOverlap {k : ℕ} (P : ProbDist (Fin k × Fin k)) : ℝ :=
  (k : ℝ) * (1 - tvToProd P)

/-- Alternative hypothesis `P ∈ ℱ(k, α)`: `TV(P, a ⊗ b) ≥ α` for all `a, b ∈ Δ_k`. -/
def AlternativeK (k : ℕ) (α : ℝ) (P : ProbDist (Fin k × Fin k)) : Prop :=
  ∀ a b : ProbDist (Fin k), α ≤ tvDistance P (a.prod b)

/-- Centered covariance entry `D(P)_{ij} = P_{ij} - p_i q_j`. -/
def covMatrix {k : ℕ} (P : ProbDist (Fin k × Fin k)) (x : Fin k × Fin k) : ℝ :=
  P.pmf x - (P.fst.prod P.snd).pmf x

/-- Squared Frobenius norm `‖P - p qᵀ‖_F²`. -/
def frobeniusSqK {k : ℕ} (P : ProbDist (Fin k × Fin k)) : ℝ :=
  ∑ x : Fin k × Fin k, (covMatrix P x) ^ 2

/-- Variational functional `R(k, α) = inf_{P ∈ ℱ(k, α)} ‖P - p qᵀ‖_F²`. -/
noncomputable def variationalK (k : ℕ) (α : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ P : ProbDist (Fin k × Fin k), AlternativeK k α P ∧ r = frobeniusSqK P }

/-- Diagonal joint distribution `diag(p)` placing mass `p_i` on `(i, i)`. -/
def diagDist {k : ℕ} (p : ProbDist (Fin k)) : ProbDist (Fin k × Fin k) where
  pmf := fun x => if x.1 = x.2 then p.pmf x.1 else 0
  nonneg := fun x => by split_ifs; exact p.nonneg x.1; exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [p.sum_one]

/-- Uniform diagonal distribution `P_diag = diag(u_k)` for `k > 0`. -/
noncomputable def uniformDiag (k : ℕ) (hk : 0 < k) : ProbDist (Fin k × Fin k) :=
  diagDist (@ProbDist.uniform (Fin k) _ ⟨⟨0, hk⟩⟩)

lemma tvDistance_eq_one_sub_overlap {α : Type*} [Fintype α] (P Q : ProbDist α) :
    tvDistance P Q = 1 - ∑ a : α, min (P.pmf a) (Q.pmf a) := by
  have hpoint (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  unfold tvDistance
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.sum_one, Q.sum_one]
  ring

lemma tvDistance_eq_one_sub_prodOverlap {k : ℕ} (P : ProbDist (Fin k × Fin k))
    (a b : ProbDist (Fin k)) :
    tvDistance P (a.prod b) = 1 - prodOverlap P a b :=
  tvDistance_eq_one_sub_overlap P (a.prod b)

lemma tvDistance_nonneg {α : Type*} [Fintype α] (P Q : ProbDist α) :
    0 ≤ tvDistance P Q := by
  unfold tvDistance
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma tvDistance_le_one {α : Type*} [Fintype α] (P Q : ProbDist α) :
    tvDistance P Q ≤ 1 := by
  rw [tvDistance_eq_one_sub_overlap]
  have h0 : 0 ≤ ∑ a : α, min (P.pmf a) (Q.pmf a) :=
    Finset.sum_nonneg fun a _ => le_min (P.nonneg a) (Q.nonneg a)
  linarith

lemma prodOverlap_nonneg {k : ℕ} (P : ProbDist (Fin k × Fin k)) (a b : ProbDist (Fin k)) :
    0 ≤ prodOverlap P a b :=
  Finset.sum_nonneg fun x _ => le_min (P.nonneg x) ((a.prod b).nonneg x)

lemma prodOverlap_le_one {k : ℕ} (P : ProbDist (Fin k × Fin k)) (a b : ProbDist (Fin k)) :
    prodOverlap P a b ≤ 1 := by
  calc prodOverlap P a b
      ≤ ∑ x : Fin k × Fin k, P.pmf x := Finset.sum_le_sum fun x _ => min_le_left _ _
    _ = 1 := P.sum_one

lemma tvToProd_nonneg {k : ℕ} (hk : 0 < k) (P : ProbDist (Fin k × Fin k)) :
    0 ≤ tvToProd P := by
  unfold tvToProd
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_csInf ⟨_, ProbDist.uniform, ProbDist.uniform, rfl⟩ ?_
  rintro _ ⟨a, b, rfl⟩
  exact tvDistance_nonneg P (a.prod b)

lemma tvToProd_le {k : ℕ} (P : ProbDist (Fin k × Fin k)) (a b : ProbDist (Fin k)) :
    tvToProd P ≤ tvDistance P (a.prod b) := by
  unfold tvToProd
  refine csInf_le ⟨0, ?_⟩ ⟨a, b, rfl⟩
  rintro _ ⟨a', b', rfl⟩
  exact tvDistance_nonneg P (a'.prod b')

lemma le_tvToProd_iff {k : ℕ} (hk : 0 < k) (P : ProbDist (Fin k × Fin k)) (α : ℝ) :
    α ≤ tvToProd P ↔ AlternativeK k α P := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  constructor
  · intro h a b
    exact h.trans (tvToProd_le P a b)
  · intro h
    unfold tvToProd
    refine le_csInf ⟨_, ProbDist.uniform, ProbDist.uniform, rfl⟩ ?_
    rintro _ ⟨a, b, rfl⟩
    exact h a b

lemma scaledOverlap_eq_k_mul_sSup {k : ℕ} (hk : 0 < k) (P : ProbDist (Fin k × Fin k)) :
    scaledOverlap P = (k : ℝ) * sSup { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap P a b } := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold scaledOverlap tvToProd
  congr 1
  have hne_tv : { r : ℝ | ∃ a b : ProbDist (Fin k), r = tvDistance P (a.prod b) }.Nonempty :=
    ⟨_, ProbDist.uniform, ProbDist.uniform, rfl⟩
  have hne_ov : { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap P a b }.Nonempty :=
    ⟨_, ProbDist.uniform, ProbDist.uniform, rfl⟩
  have hbdd_tv : BddBelow { r : ℝ | ∃ a b : ProbDist (Fin k), r = tvDistance P (a.prod b) } := by
    refine ⟨0, ?_⟩; rintro _ ⟨a, b, rfl⟩; exact tvDistance_nonneg P (a.prod b)
  have hbdd_ov : BddAbove { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap P a b } := by
    refine ⟨1, ?_⟩; rintro _ ⟨a, b, rfl⟩; exact prodOverlap_le_one P a b
  apply le_antisymm
  · rw [sub_le_iff_le_add]
    have : 1 - sSup { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap P a b } ≤
        sInf { r : ℝ | ∃ a b : ProbDist (Fin k), r = tvDistance P (a.prod b) } := by
      refine le_csInf hne_tv ?_
      rintro _ ⟨a, b, rfl⟩
      rw [tvDistance_eq_one_sub_prodOverlap]
      linarith [le_csSup hbdd_ov ⟨a, b, rfl⟩]
    linarith
  · refine csSup_le hne_ov ?_
    rintro _ ⟨a, b, rfl⟩
    have := csInf_le hbdd_tv ⟨a, b, rfl⟩
    rw [tvDistance_eq_one_sub_prodOverlap] at this
    linarith

lemma scaledOverlap_le_FParam_iff {k : ℕ} (hk : 0 < k) (P : ProbDist (Fin k × Fin k)) (α : ℝ) :
    scaledOverlap P ≤ FParam k α ↔ AlternativeK k α P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← le_tvToProd_iff hk P α, scaledOverlap, FParam]
  constructor <;> intro h
  · have h' : 1 - tvToProd P ≤ 1 - α := le_of_mul_le_mul_left h hk_pos
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) hk_pos.le

lemma scaledOverlap_ge_k_mul_prodOverlap {k : ℕ} (P : ProbDist (Fin k × Fin k))
    (a b : ProbDist (Fin k)) :
    (k : ℝ) * prodOverlap P a b ≤ scaledOverlap P := by
  unfold scaledOverlap
  have h := tvToProd_le P a b
  rw [tvDistance_eq_one_sub_prodOverlap] at h
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact mul_le_mul_of_nonneg_left (by linarith) hk

lemma hParam_le_sqrt (k : ℕ) : hParam k ≤ Real.sqrt k := by
  unfold hParam
  set s := Real.sqrt k
  set m := (⌊s⌋₊ : ℝ)
  have hm0 : 0 ≤ s - m := sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg k))
  have hm1 : s - m ≤ 1 := by
    have := Nat.lt_floor_add_one s
    linarith
  nlinarith

lemma hParam_ge_sqrt_sub_quarter (k : ℕ) : Real.sqrt k - 1 / 4 ≤ hParam k := by
  unfold hParam
  set s := Real.sqrt k
  set m := (⌊s⌋₊ : ℝ)
  nlinarith [sq_nonneg (s - m - 1 / 2)]

lemma frobeniusSqK_nonneg {k : ℕ} (P : ProbDist (Fin k × Fin k)) : 0 ≤ frobeniusSqK P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma diagDist_fst {k : ℕ} (p : ProbDist (Fin k)) : (diagDist p).fst = p := by
  cases p
  simp only [ProbDist.fst, diagDist, ProbDist.mk.injEq]
  funext i
  simp

lemma diagDist_snd {k : ℕ} (p : ProbDist (Fin k)) : (diagDist p).snd = p := by
  cases p
  simp only [ProbDist.snd, diagDist, ProbDist.mk.injEq]
  funext j
  simp

lemma frobeniusSqK_uniformDiag (k : ℕ) (hk : 0 < k) :
    frobeniusSqK (uniformDiag k hk) = (1 : ℝ) / k - 1 / (k : ℝ) ^ 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold frobeniusSqK covMatrix uniformDiag
  rw [diagDist_fst, diagDist_snd]
  simp only [diagDist, ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
  rw [Fintype.sum_prod_type]
  have hrow (i : Fin k) :
      ∑ j : Fin k, ((if i = j then (1 : ℝ) / k else 0) - 1 / k * (1 / k)) ^ 2 =
        (1 / (k : ℝ) - 1 / (k : ℝ) ^ 2) ^ 2 + ((k : ℝ) - 1) * (1 / (k : ℝ) ^ 2) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ((if i = i then (1 : ℝ) / k else 0) - 1 / k * (1 / k)) ^ 2 =
        (1 / (k : ℝ) - 1 / (k : ℝ) ^ 2) ^ 2 := by simp; ring
    rw [hdiag]
    congr 1
    have hoff : ∀ j ∈ Finset.univ.erase i,
        ((if i = j then (1 : ℝ) / k else 0) - 1 / k * (1 / k)) ^ 2 = (1 / (k : ℝ) ^ 2) ^ 2 := by
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hne]; ring
    rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub hk]; simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hk0]
  ring

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
