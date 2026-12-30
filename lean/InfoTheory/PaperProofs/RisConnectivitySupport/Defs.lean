import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Core definitions for Connectivity and Rigidity Thresholds for Beyond-Diagonal RIS

Defines the physical susceptance parameterization, resolvent `R(B) = (I + i B)⁻¹`,
scattering matrix `T(B) = 2 R(B) - I`, Gaussian MAC sum capacity under continuous and
binary tuning, vertex-cut prelog `δ(G, D)`, infinitesimal rigidity matrix `R(p)`, and
tree decompositions / treewidth.
-/

namespace InfoTheory.PaperProofs.RisConnectivity

open Matrix Complex SimpleGraph
open scoped BigOperators
open scoped ComplexOrder
attribute [local instance] Complex.partialOrder

/-- Spectral (Euclidean) operator norm of a complex matrix. -/
noncomputable def opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

lemma toEuclideanLin_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]

lemma inner_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin m)) (v : EuclideanSpace ℂ (Fin n)) :
    inner ℂ u (A.toEuclideanLin v) = inner ℂ (Aᴴ.toEuclideanLin u) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct,
    Matrix.mulVec, Pi.star_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
    star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma opNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ opNorm A :=
  norm_nonneg _

lemma opNorm_zero {m n : ℕ} : opNorm (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  simp [opNorm]

lemma opNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  have h : (A + B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap + B.toEuclideanLin.toContinuousLinearMap := by
    ext v i
    have := congrFun (toEuclideanLin_ofLp (A + B) v) i
    simpa [toEuclideanLin_ofLp, Matrix.add_mulVec] using this
  rw [h]
  exact norm_add_le _ _

lemma opNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    opNorm (-A) = opNorm A := by
  unfold opNorm
  have h : (-A).toEuclideanLin.toContinuousLinearMap =
      -A.toEuclideanLin.toContinuousLinearMap := by
    ext v i
    have := congrFun (toEuclideanLin_ofLp (-A) v) i
    simpa [toEuclideanLin_ofLp, Matrix.neg_mulVec] using this
  rw [h, norm_neg]

lemma opNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  rw [sub_eq_add_neg, ← opNorm_neg B]
  exact opNorm_add_le A (-B)

lemma opNorm_smul {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm
  have h : (c • A).toEuclideanLin.toContinuousLinearMap =
      c • A.toEuclideanLin.toContinuousLinearMap := by
    ext v i
    have := congrFun (toEuclideanLin_ofLp (c • A) v) i
    simpa [toEuclideanLin_ofLp, Matrix.smul_mulVec] using this
  rw [h, norm_smul]

lemma opNorm_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin n) ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  have h : (A * B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
    ext v i
    have := congrFun (toEuclideanLin_ofLp (A * B) v) i
    simpa [toEuclideanLin_ofLp, Matrix.mulVec_mulVec] using this
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

lemma opNorm_one_le {n : ℕ} : opNorm (1 : Matrix (Fin n) (Fin n) ℂ) ≤ 1 := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  have h : (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v = v := by
    ext i
    have := congrFun (toEuclideanLin_ofLp (1 : Matrix (Fin n) (Fin n) ℂ) v) i
    simpa using this
  simp [h]

lemma opNorm_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {C : ℝ} (hC : 0 ≤ C) :
    opNorm A ≤ C ↔ ∀ v : EuclideanSpace ℂ (Fin n), ‖A.toEuclideanLin v‖ ≤ C * ‖v‖ := by
  unfold opNorm
  exact ⟨fun h v => (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg v)),
    fun h => ContinuousLinearMap.opNorm_le_bound A.toEuclideanLin.toContinuousLinearMap hC h⟩

lemma opNorm_apply_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ opNorm A * ‖v‖ :=
  ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap v

/-! ### Graph and physical susceptance model -/

/-- Oriented edges `(a, b)` with `a < b` and `G.Adj a b`. -/
abbrev OrientedEdge {N : ℕ} (G : SimpleGraph (Fin N)) :=
  { e : Fin N × Fin N // e.1 < e.2 ∧ G.Adj e.1 e.2 }

/-- Physical element index set: shunts (`Sum.inl a`) and branches (`Sum.inr e`). -/
abbrev PhysicalIndex {N : ℕ} (G : SimpleGraph (Fin N)) :=
  Fin N ⊕ OrientedEdge G

/-- Physical coordinate vector `w_j ∈ ℝ^N`: `e_a` for shunt `a`, `e_a - e_b` for branch `ab`. -/
def physicalVec {N : ℕ} {G : SimpleGraph (Fin N)} : PhysicalIndex G → Fin N → ℝ
  | Sum.inl a => Pi.single a 1
  | Sum.inr e => Pi.single e.1.1 1 - Pi.single e.1.2 1

/-- Real symmetric susceptance matrix `B(t) = ∑_j t_j w_j w_jᵀ`. -/
noncomputable def physicalB {N : ℕ} {G : SimpleGraph (Fin N)} (t : PhysicalIndex G → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  letI := Classical.decRel G.Adj
  ∑ j : PhysicalIndex G, t j • Matrix.vecMulVec (physicalVec j) (physicalVec j)

/-- A real matrix is real-symmetric and off-diagonally supported on `G`. -/
def IsGraphSymm {N : ℕ} (G : SimpleGraph (Fin N)) (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  B.IsSymm ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → B i j = 0

/-- The set of real symmetric matrices supported off-diagonally on `G`. -/
def GraphSymmSet {N : ℕ} (G : SimpleGraph (Fin N)) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  { B | IsGraphSymm G B }

/-- Binary choices: a pair of distinct real numbers for each shunt and branch. -/
structure BinaryChoices {N : ℕ} (G : SimpleGraph (Fin N)) where
  val0 : PhysicalIndex G → ℝ
  val1 : PhysicalIndex G → ℝ
  distinct : ∀ j, val0 j ≠ val1 j

/-- A tuning parameter vector `t` respects the binary choices. -/
def IsBinarySetting {N : ℕ} {G : SimpleGraph (Fin N)} (ch : BinaryChoices G)
    (t : PhysicalIndex G → ℝ) : Prop :=
  ∀ j, t j = ch.val0 j ∨ t j = ch.val1 j

/-- The finite set of susceptance matrices realizable under binary tuning. -/
def BinaryBSet {N : ℕ} (G : SimpleGraph (Fin N)) (ch : BinaryChoices G) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  { B | ∃ t, IsBinarySetting ch t ∧ B = physicalB t }

/-- The set of susceptance matrices realizable under continuous physical tuning. -/
def ContinuousBSet {N : ℕ} (G : SimpleGraph (Fin N)) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  { B | ∃ t : PhysicalIndex G → ℝ, B = physicalB t }

lemma physicalB_isGraphSymm {N : ℕ} {G : SimpleGraph (Fin N)} (t : PhysicalIndex G → ℝ) :
    IsGraphSymm G (physicalB t) := by
  classical
  constructor
  · ext i j
    simp only [physicalB, transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro i j hij hnotadj
    simp only [physicalB, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    cases k with
    | inl a =>
      simp only [physicalVec, Pi.single_apply]
      by_cases hi : i = a
      · subst hi
        simp [Ne.symm hij]
      · simp [hi]
    | inr e =>
      simp only [physicalVec, Pi.sub_apply, Pi.single_apply]
      rcases e with ⟨⟨a, b⟩, hab, hadj⟩
      by_cases hi : i = a
      · subst hi
        have hjb : j ≠ b := fun h => hnotadj (h ▸ hadj)
        simp [Ne.symm hij, hjb]
      · by_cases hi' : i = b
        · subst hi'
          have hja : j ≠ a := fun h => hnotadj (h ▸ hadj.symm)
          simp [Ne.symm hij, hja]
        · simp [hi, hi']

/-- Continuous physical tuning realizes every real symmetric matrix supported on `G`. -/
lemma continuousBSet_eq_graphSymmSet {N : ℕ} (G : SimpleGraph (Fin N)) :
    ContinuousBSet G = GraphSymmSet G := by
  classical
  ext B
  simp only [ContinuousBSet, GraphSymmSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact physicalB_isGraphSymm t
  · rintro ⟨hSymm, hSupp⟩
    let t : PhysicalIndex G → ℝ := fun k =>
      match k with
      | Sum.inl a => B a a + ∑ b ∈ Finset.univ.filter (G.Adj a), B a b
      | Sum.inr e => -B e.1.1 e.1.2
    refine ⟨t, ?_⟩
    ext i j
    simp only [physicalB, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Fintype.sum_sum_type]
    have hshunt : ∑ a : Fin N, t (Sum.inl a) * (physicalVec (G := G) (Sum.inl a) i *
        physicalVec (G := G) (Sum.inl a) j) = if i = j then t (Sum.inl i) else 0 := by
      simp only [physicalVec, Pi.single_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hia : i = a
        · subst hia; simp [Ne.symm hij]
        · simp [hia]
    rw [hshunt]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hedge : ∑ e : OrientedEdge G, t (Sum.inr e) *
          (physicalVec (Sum.inr e) i * physicalVec (Sum.inr e) i) =
          - ∑ b ∈ Finset.univ.filter (G.Adj i), B i b := by
        have hterm : ∀ e : OrientedEdge G,
            t (Sum.inr e) * (physicalVec (Sum.inr e) i * physicalVec (Sum.inr e) i) =
            if e.1.1 = i ∨ e.1.2 = i then -B e.1.1 e.1.2 else 0 := by
          intro ⟨⟨a, b⟩, hab, hadj⟩
          simp only [t, physicalVec, Pi.sub_apply, Pi.single_apply]
          by_cases hia : i = a
          · subst hia
            have hne : i ≠ b := ne_of_lt hab
            simp [hne]
          · by_cases hib : i = b
            · subst hib
              have hne : i ≠ a := ne_of_gt hab
              simp [hne]
            · simp [hia, hib, Ne.symm hia, Ne.symm hib]
        simp_rw [hterm]
        rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun e _ => if e.1.1 = i then e.1.2 else e.1.1) ?_ ?_ ?_ ?_
        · intro ⟨⟨a, b⟩, hab, hadj⟩ he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rcases he with rfl | rfl
          · simp [hadj]
          · simp [ne_of_lt hab, hadj.symm]
        · intro ⟨⟨a₁, b₁⟩, h₁, hadj₁⟩ he₁ ⟨⟨a₂, b₂⟩, h₂, hadj₂⟩ he₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          apply Subtype.ext
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
            simp only [ite_true, ite_false, ne_of_lt h₁, ne_of_lt h₂] at heq
          · exact Prod.ext rfl heq
          · exfalso; exact absurd heq (ne_of_gt (lt_trans h₂ h₁))
          · exfalso; exact absurd heq (ne_of_lt (lt_trans h₁ h₂))
          · exact Prod.ext heq rfl
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          by_cases hib : i < b
          · refine ⟨⟨(i, b), hib, hb⟩, ?_, by simp⟩
            simp
          · have hbi : b < i := lt_of_le_of_ne (le_of_not_gt hib) (G.ne_of_adj hb).symm
            refine ⟨⟨(b, i), hbi, hb.symm⟩, ?_, by simp [ne_of_lt hbi]⟩
            simp
        · intro ⟨⟨a, b⟩, hab, hadj⟩ he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases he with rfl | rfl
          · simp
          · simp [ne_of_lt hab, hSymm.apply]
      rw [hedge]
      simp [t]
    · rw [if_neg hij, zero_add]
      by_cases hadj : G.Adj i j
      · have hterm : ∀ e : OrientedEdge G,
            t (Sum.inr e) * (physicalVec (Sum.inr e) i * physicalVec (Sum.inr e) j) =
            if (e.1.1 = i ∧ e.1.2 = j) ∨ (e.1.1 = j ∧ e.1.2 = i) then B i j else 0 := by
          intro ⟨⟨a, b⟩, hab, _⟩
          simp only [t, physicalVec, Pi.sub_apply, Pi.single_apply]
          by_cases h1 : a = i ∧ b = j
          · rcases h1 with ⟨rfl, rfl⟩
            simp [hij, Ne.symm hij]
          · by_cases h2 : a = j ∧ b = i
            · rcases h2 with ⟨rfl, rfl⟩
              simp [hij, Ne.symm hij, hSymm.apply]
            · have hrhs : (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then B i j else 0) = 0 :=
                if_neg (by tauto)
              rw [hrhs]
              have : (if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0) = 0 ∨
                     (if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0) = 0 := by
                by_cases hia : i = a
                · subst hia
                  have hjb : j ≠ b := fun h => h1 ⟨rfl, h.symm⟩
                  right; simp [Ne.symm hij, hjb]
                · by_cases hib : i = b
                  · subst hib
                    have hja : j ≠ a := fun h => h2 ⟨h.symm, rfl⟩
                    right; simp [hja, Ne.symm hij]
                  · left; simp [hia, hib]
              rcases this with h | h <;> simp [h]
        simp_rw [hterm]
        by_cases hlt : i < j
        · let e₀ : OrientedEdge G := ⟨(i, j), hlt, hadj⟩
          rw [Finset.sum_eq_single e₀]
          · simp [e₀]
          · intro e _ hne
            rw [if_neg]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hne (Subtype.ext (Prod.ext h1 h2))
            · exact absurd (h1 ▸ h2 ▸ e.2.1) (not_lt_of_gt hlt)
          · intro h; exact absurd (Finset.mem_univ e₀) h
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
          let e₀ : OrientedEdge G := ⟨(j, i), hgt, hadj.symm⟩
          rw [Finset.sum_eq_single e₀]
          · simp [e₀]
          · intro e _ hne
            rw [if_neg]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact absurd (h1 ▸ h2 ▸ e.2.1) (not_lt_of_gt hgt)
            · exact hne (Subtype.ext (Prod.ext h1 h2))
          · intro h; exact absurd (Finset.mem_univ e₀) h
      · rw [hSupp i j hij hadj]
        refine (Finset.sum_eq_zero fun e _ => ?_).symm
        rcases e with ⟨⟨a, b⟩, hab, he⟩
        simp only [physicalVec, Pi.sub_apply, Pi.single_apply]
        by_cases hia : i = a
        · subst hia
          have hjb : j ≠ b := fun h => hadj (h ▸ he)
          simp [Ne.symm hij, hjb]
        · by_cases hib : i = b
          · subst hib
            have hja : j ≠ a := fun h => hadj (h ▸ he.symm)
            simp [Ne.symm hij, hja]
          · simp [hia, hib]

/-! ### Resolvent `R(B) = (I + i B)⁻¹` and scattering matrix `T(B) = 2 R(B) - I` -/

/-- Lift a real matrix to a complex matrix. -/
def ofRealMat {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  B.map Complex.ofReal

lemma ofRealMat_conjTranspose {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (ofRealMat B)ᴴ = ofRealMat Bᵀ := by
  ext i j
  simp [ofRealMat, conjTranspose_apply, transpose_apply]

lemma ofRealMat_isHermitian {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    (ofRealMat B).IsHermitian := by
  rw [Matrix.IsHermitian, ofRealMat_conjTranspose, hB.eq]

/-- For real symmetric `B`, `‖(I + i B) v‖² = ‖v‖² + ‖B v‖²`. -/
lemma norm_sq_one_add_I_smul_mulVec {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm)
    (v : EuclideanSpace ℂ (Fin N)) :
    ‖((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B).toEuclideanLin v‖ ^ 2 =
      ‖v‖ ^ 2 + ‖(ofRealMat B).toEuclideanLin v‖ ^ 2 := by
  have hHerm : (ofRealMat B).IsHermitian := ofRealMat_isHermitian hB
  set w := (ofRealMat B).toEuclideanLin v
  have hlin : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B).toEuclideanLin v =
      v + Complex.I • w := by
    ext j
    have := congrFun (toEuclideanLin_ofLp ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B) v) j
    have hw := congrFun (toEuclideanLin_ofLp (ofRealMat B) v) j
    simpa [w, Matrix.add_mulVec, Matrix.smul_mulVec, hw] using this
  rw [hlin, @norm_add_sq ℂ, norm_smul, Complex.norm_I, one_mul]
  have hinner_real : (inner ℂ v w).im = 0 := by
    have hself : inner ℂ v w = inner ℂ w v := by
      have h1 := inner_toEuclideanLin (ofRealMat B) v v
      rw [hHerm.eq] at h1
      exact h1
    have hconj : starRingEnd ℂ (inner ℂ v w) = inner ℂ v w := by
      rw [inner_conj_symm]; exact hself.symm
    exact Complex.conj_eq_iff_im.mp hconj
  have hre : RCLike.re (inner ℂ v (Complex.I • w)) = 0 := by
    rw [inner_smul_right]
    simp [hinner_real]
  rw [hre]
  ring

/-- For real symmetric `B`, `I + i B` is invertible. -/
lemma isUnit_one_add_I_smul {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let vE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hvE : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B).toEuclideanLin vE = 0 := by
    ext j
    have := congrFun (toEuclideanLin_ofLp ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B) vE) j
    simpa [vE, hv_zero] using this
  have hsq := norm_sq_one_add_I_smul_mulVec hB vE
  rw [hvE, norm_zero, zero_pow two_ne_zero] at hsq
  have hv_norm : ‖vE‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖vE‖, sq_nonneg ‖(ofRealMat B).toEuclideanLin vE‖]
  have hvE_zero : vE = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm)
  apply hv_ne
  ext j
  exact congrFun (congrArg WithLp.ofLp hvE_zero) j

/-- Resolvent `R(B) = (I + i B)⁻¹`. -/
noncomputable def resolvent {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B)⁻¹

/-- Scattering matrix `T(B) = 2 R(B) - I`. -/
noncomputable def scattering {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (2 : ℂ) • resolvent B - 1

lemma one_add_I_mul_resolvent {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B) * resolvent B = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_one_add_I_smul hB)

lemma resolvent_mul_one_add_I {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    resolvent B * ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_one_add_I_smul hB)

lemma resolvent_opNorm_le_one {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    opNorm (resolvent B) ≤ 1 := by
  rw [opNorm_le_iff _ zero_le_one]
  intro v
  rw [one_mul]
  set u := (resolvent B).toEuclideanLin v
  have hvu : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B).toEuclideanLin u = v := by
    ext j
    have h1 := congrFun (toEuclideanLin_ofLp ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B) u) j
    have h2 := toEuclideanLin_ofLp (resolvent B) v
    have h3 := congrFun (congrArg (fun M => M.mulVec v.ofLp) (one_add_I_mul_resolvent hB)) j
    rw [h1, show u.ofLp = (resolvent B).mulVec v.ofLp from h2, Matrix.mulVec_mulVec]
    simpa using h3
  have hsq := norm_sq_one_add_I_smul_mulVec hB u
  rw [hvu] at hsq
  have hle : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [sq_nonneg ‖(ofRealMat B).toEuclideanLin u‖]
  nlinarith [norm_nonneg u, norm_nonneg v]

lemma scattering_eq_cayley {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    scattering B = ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • ofRealMat B) * resolvent B := by
  unfold scattering
  have h := one_add_I_mul_resolvent hB
  calc (2 : ℂ) • resolvent B - 1
      = (2 : ℂ) • resolvent B - (1 + Complex.I • ofRealMat B) * resolvent B := by rw [h]
    _ = ((2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (1 + Complex.I • ofRealMat B)) * resolvent B := by
        rw [sub_mul, smul_mul_assoc, one_mul]
    _ = (1 - Complex.I • ofRealMat B) * resolvent B := by
        congr 1; ext i j; simp [two_smul, sub_eq_add_neg]; ring

lemma scattering_transpose {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    (scattering B)ᵀ = scattering B := by
  have hsym : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B)ᵀ =
      1 + Complex.I • ofRealMat B := by
    rw [transpose_add, transpose_one, transpose_smul]
    congr 2
    ext i j
    simp [ofRealMat, hB.apply]
  have hR : (resolvent B)ᵀ = resolvent B := by
    unfold resolvent
    rw [Matrix.transpose_nonsing_inv, hsym]
  simp [scattering, hR]

lemma scattering_conjTranspose_mul {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    (scattering B)ᴴ * scattering B = 1 := by
  have hHerm : (ofRealMat B)ᴴ = ofRealMat B := ofRealMat_isHermitian hB
  have h1 : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat B)ᴴ =
      1 - Complex.I • ofRealMat B := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_def, Complex.conj_I,
      hHerm, neg_smul, sub_eq_add_neg]
  have h2 : ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • ofRealMat B)ᴴ =
      1 + Complex.I • ofRealMat B := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_def, Complex.conj_I,
      hHerm, neg_smul, sub_neg_eq_add]
  have hR : (resolvent B)ᴴ * (1 - Complex.I • ofRealMat B) = 1 := by
    have := congrArg Matrix.conjTranspose (one_add_I_mul_resolvent hB)
    rwa [conjTranspose_mul, conjTranspose_one, h1] at this
  have hcomm : (1 - Complex.I • ofRealMat B) * (1 + Complex.I • ofRealMat B) =
      (1 + Complex.I • ofRealMat B) * (1 - Complex.I • ofRealMat B) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    abel
  rw [scattering_eq_cayley hB, conjTranspose_mul, h2]
  calc (resolvent B)ᴴ * (1 + Complex.I • ofRealMat B) *
          ((1 - Complex.I • ofRealMat B) * resolvent B)
      = (resolvent B)ᴴ * ((1 + Complex.I • ofRealMat B) * (1 - Complex.I • ofRealMat B)) *
          resolvent B := by simp only [Matrix.mul_assoc]
    _ = (resolvent B)ᴴ * ((1 - Complex.I • ofRealMat B) * (1 + Complex.I • ofRealMat B)) *
          resolvent B := by rw [hcomm]
    _ = ((resolvent B)ᴴ * (1 - Complex.I • ofRealMat B)) *
          ((1 + Complex.I • ofRealMat B) * resolvent B) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hR, one_add_I_mul_resolvent hB, mul_one]

lemma scattering_opNorm_le_one {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    opNorm (scattering B) ≤ 1 := by
  rw [opNorm_le_iff _ zero_le_one]
  intro v
  rw [one_mul]
  have hinner : inner ℂ ((scattering B).toEuclideanLin v) ((scattering B).toEuclideanLin v) =
      inner ℂ v v := by
    rw [inner_toEuclideanLin]
    have hmul : ((scattering B)ᴴ).toEuclideanLin ((scattering B).toEuclideanLin v) = v := by
      ext j
      have h1 := congrFun (toEuclideanLin_ofLp (scattering B)ᴴ ((scattering B).toEuclideanLin v)) j
      have h2 := toEuclideanLin_ofLp (scattering B) v
      have h3 := congrFun (congrArg (fun M => M.mulVec v.ofLp) (scattering_conjTranspose_mul hB)) j
      rw [h1, h2, Matrix.mulVec_mulVec]
      simpa using h3
    rw [hmul]
  have hnorm : ‖(scattering B).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    have := congrArg Complex.re hinner
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, Complex.ofReal_re] at this
    exact this
  nlinarith [norm_nonneg ((scattering B).toEuclideanLin v), norm_nonneg v]

/-! ### Gaussian MAC capacity and loss -/

/-- Effective channel `H = H₀ + F T(B) G`. -/
noncomputable def effChannel {N M N_R : ℕ}
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N_R) (Fin M) ℂ :=
  H0 + F * scattering B * Gmat

/-- Admissible user block-diagonal covariance matrix with sum power `≤ P`. -/
def IsAdmissibleCov {N_R : ℕ} {ι : Type*} (user : Fin N_R → ι) (P : ℝ)
    (Q : Matrix (Fin N_R) (Fin N_R) ℂ) : Prop :=
  Q.PosSemidef ∧ (∀ i j, user i ≠ user j → Q i j = 0) ∧ (Q.trace).re ≤ P

/-- Capacity objective `log det(I_M + H^* Q H)` in nats. -/
noncomputable def capObj {M N_R : ℕ} (H : Matrix (Fin N_R) (Fin M) ℂ)
    (Q : Matrix (Fin N_R) (Fin N_R) ℂ) : ℝ :=
  Real.log ((1 + Hᴴ * Q * H).det.re)

/-- Sum capacity over a set `S` of allowed susceptance matrices. -/
noncomputable def capacity {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ)
    (P : ℝ) (S : Set (Matrix (Fin N) (Fin N) ℝ)) : ℝ :=
  sSup { r : ℝ | ∃ B ∈ S, ∃ Q, IsAdmissibleCov user P Q ∧ r = capObj (effChannel H0 F Gmat B) Q }

/-- Continuously tuned capacity on graph `G`. -/
noncomputable def C_cont {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N))
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ) (P : ℝ) : ℝ :=
  capacity user H0 F Gmat P (ContinuousBSet G)

/-- Binary-tuned capacity on graph `G` with fixed distinct choices `ch`. -/
noncomputable def C_bin {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) (ch : BinaryChoices G)
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ) (P : ℝ) : ℝ :=
  capacity user H0 F Gmat P (BinaryBSet G ch)

/-- Complete continuously tuned benchmark capacity `C_*(P)`. -/
noncomputable def C_star {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ) (P : ℝ) : ℝ :=
  C_cont user (⊤ : SimpleGraph (Fin N)) H0 F Gmat P

/-- Capacity loss under continuous tuning. -/
noncomputable def L_cont {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N))
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ) (P : ℝ) : ℝ :=
  C_star user H0 F Gmat P - C_cont user G H0 F Gmat P

/-- Capacity loss under binary tuning. -/
noncomputable def L_bin {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) (ch : BinaryChoices G)
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ) (P : ℝ) : ℝ :=
  C_star user H0 F Gmat P - C_bin user G ch H0 F Gmat P

/-! ### Dimension parameters and vertex-cut prelog `δ` -/

/-- `D = min(M, N_R)`. -/
def D_dim (M N_R : ℕ) : ℕ := min M N_R

/-- `d = min(D, N - 1)`. -/
def d_conn (N M N_R : ℕ) : ℕ := min (D_dim M N_R) (N - 1)

/-- `q = min(2 D - 1, N - 1)`. -/
def q_rig (N M N_R : ℕ) : ℕ := min (2 * D_dim M N_R - 1) (N - 1)

/-- A valid vertex-cut partition `(A, S, C)` of `Fin N` with no `G`-edge between `A` and `C`. -/
def IsCutPartition {N : ℕ} (G : SimpleGraph (Fin N))
    (A S C : Finset (Fin N)) : Prop :=
  Disjoint A S ∧ Disjoint A C ∧ Disjoint S C ∧
  A ∪ S ∪ C = Finset.univ ∧
  ∀ a ∈ A, ∀ c ∈ C, ¬ G.Adj a c

/-- Cut value `min(|A|, |C|, (D - |S|)_+)` for a triple `(A, S, C)`. -/
def cutVal {N : ℕ} (D : ℕ) (A S C : Finset (Fin N)) : ℕ :=
  min A.card (min C.card (D - S.card))

/-- Worst-case prelog `δ(G, D) = max_{A, S, C} min(|A|, |C|, (D - |S|)_+)`. -/
noncomputable def cutPrelog {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ A S C, IsCutPartition G A S C ∧ k = cutVal D A S C }

/-- Deleting fewer than `k` vertices always leaves a connected graph. -/
def IsVertexConnected {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin N), S.card < k → (G.induce { v : Fin N | v ∉ S }).Connected

/-! ### Generic infinitesimal rigidity in `ℝ^q` -/

/-- Rigidity matrix `R(p)` with one row per oriented edge `ab` and `N × q` columns. -/
def rigidityMatrix {N : ℕ} (G : SimpleGraph (Fin N)) (q : ℕ)
    (p : Fin N → Fin q → ℝ) : Matrix (OrientedEdge G) (Fin N × Fin q) ℝ :=
  fun e vk =>
    if vk.1 = e.1.1 then p e.1.1 vk.2 - p e.1.2 vk.2
    else if vk.1 = e.1.2 then p e.1.2 vk.2 - p e.1.1 vk.2
    else 0

/-- Generic rank of the rigidity matrix `R(p)` in `ℝ^q`. -/
noncomputable def genericRigidityRank {N : ℕ} (G : SimpleGraph (Fin N)) (q : ℕ) : ℕ :=
  sSup { r : ℕ | ∃ p : Fin N → Fin q → ℝ, (rigidityMatrix G q p).rank = r }

/-- `G` is generically infinitesimally rigid in `ℝ^q` iff its generic rigidity rank is
`q N - q(q+1)/2`. -/
def IsGenericallyRigid {N : ℕ} (G : SimpleGraph (Fin N)) (q : ℕ) : Prop :=
  genericRigidityRank G q = q * N - q * (q + 1) / 2

/-! ### Tree decompositions and treewidth -/

/-- A tree decomposition of `G` on a finite tree `T` with bags `bag : ι → Finset (Fin N)`. -/
structure TreeDecomposition {N : ℕ} (G : SimpleGraph (Fin N)) where
  ι : Type
  fintypeι : Fintype ι
  decEqι : DecidableEq ι
  T : SimpleGraph ι
  isTree : T.IsTree
  bag : ι → Finset (Fin N)
  cover_vert : ∀ v : Fin N, ∃ t : ι, v ∈ bag t
  cover_edge : ∀ u v : Fin N, G.Adj u v → ∃ t : ι, u ∈ bag t ∧ v ∈ bag t
  connected_bags : ∀ v : Fin N, (T.induce { t : ι | v ∈ bag t }).Connected

attribute [instance] TreeDecomposition.fintypeι TreeDecomposition.decEqι

/-- Width of a tree decomposition: `max_t (|bag t| - 1)`. -/
def TreeDecomposition.width {N : ℕ} {G : SimpleGraph (Fin N)}
    (td : TreeDecomposition G) : ℕ :=
  Finset.univ.sup (fun t => (td.bag t).card - 1)

/-- `G` has treewidth at most `w`. -/
def HasTreewidthLe {N : ℕ} (G : SimpleGraph (Fin N)) (w : ℕ) : Prop :=
  ∃ td : TreeDecomposition G, td.width ≤ w

end InfoTheory.PaperProofs.RisConnectivity
