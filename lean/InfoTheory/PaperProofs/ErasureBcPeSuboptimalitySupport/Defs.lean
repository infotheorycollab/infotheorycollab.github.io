import InfoTheory.Core
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Broadcast Erasure Channel with Feedback: Model, Outer Bound, and Packet-Evolution Regions

Core definitions and Lemma 1 (`lem:relax`) for
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*:

- Memoryless reception law `ReceptionLaw K` (`ProbDist (Finset (Fin K))`)
- Reception probabilities `pRec P S` (`p(S)`) and `fRec P S B` (`f(S; B)`)
- Permutation outer bound `outerBound P` (`𝒞_out`)
- Wang's relaxed packet-evolution LP region `peRelaxed P` (`Λ^rel`) and PE inner bound
  `peInnerBound P extraFamily`
- **Lemma 1** (`peRelaxed_convex`, `peRelaxed_isClosed`, `peInnerBound_subset_peRelaxed`)
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

section ReceptionLawDefs

variable {K : ℕ}

/-- A memoryless reception law on `K` receivers is a probability distribution on subsets of
`Fin K` (the random set `E_t` of receivers that obtain the transmitted packet). -/
abbrev ReceptionLaw (K : ℕ) := ProbDist (Finset (Fin K))

/-- `pRec P S = Pr[E ∩ S ≠ ∅]`, denoted `p(S)` in the paper. -/
noncomputable def pRec (P : ReceptionLaw K) (S : Finset (Fin K)) : ℝ :=
  ∑ E : Finset (Fin K), if (E ∩ S).Nonempty then P.pmf E else 0

/-- `fRec P S B = Pr[S ⊆ E ∧ E ∩ B = ∅]`, denoted `f(S; B)` in the paper. -/
noncomputable def fRec (P : ReceptionLaw K) (S B : Finset (Fin K)) : ℝ :=
  ∑ E : Finset (Fin K), if S ⊆ E ∧ Disjoint E B then P.pmf E else 0

lemma pRec_nonneg (P : ReceptionLaw K) (S : Finset (Fin K)) : 0 ≤ pRec P S := by
  unfold pRec
  exact Finset.sum_nonneg fun E _ => by split_ifs; exact P.nonneg E; exact le_rfl

lemma pRec_le_one (P : ReceptionLaw K) (S : Finset (Fin K)) : pRec P S ≤ 1 := by
  unfold pRec
  calc ∑ E : Finset (Fin K), (if (E ∩ S).Nonempty then P.pmf E else 0)
      ≤ ∑ E : Finset (Fin K), P.pmf E :=
        Finset.sum_le_sum fun E _ => by split_ifs; exact le_rfl; exact P.nonneg E
    _ = 1 := P.sum_one

lemma pRec_empty (P : ReceptionLaw K) : pRec P ∅ = 0 := by
  simp [pRec]

lemma pRec_mono (P : ReceptionLaw K) {S T : Finset (Fin K)} (hST : S ⊆ T) :
    pRec P S ≤ pRec P T := by
  unfold pRec
  refine Finset.sum_le_sum fun E _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 (h1.mono (Finset.inter_subset_inter_left hST))
  · exact P.nonneg E
  · exact le_rfl

lemma pRec_univ_eq (P : ReceptionLaw K) :
    pRec P Finset.univ = ∑ E : Finset (Fin K), if E.Nonempty then P.pmf E else 0 := by
  simp [pRec]

lemma pRec_univ_sub_pRec_eq (P : ReceptionLaw K) (S : Finset (Fin K)) :
    pRec P Finset.univ - pRec P S =
      ∑ E : Finset (Fin K), if E.Nonempty ∧ Disjoint E S then P.pmf E else 0 := by
  unfold pRec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hE : E.Nonempty
  · by_cases hES : (E ∩ S).Nonempty
    · have hnd : ¬ Disjoint E S := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact hES.ne_empty
      simp [hE, hES, hnd]
    · have hd : Disjoint E S := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hES
      simp [hE, hES, hd]
  · have hE' : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    subst hE'
    simp

lemma fRec_nonneg (P : ReceptionLaw K) (S B : Finset (Fin K)) : 0 ≤ fRec P S B := by
  unfold fRec
  exact Finset.sum_nonneg fun E _ => by split_ifs; exact P.nonneg E; exact le_rfl

lemma fRec_sdiff_univ_eq (P : ReceptionLaw K) {S T' : Finset (Fin K)} (hTS : T' ⊆ S) :
    fRec P (S \ T') (Finset.univ \ S) =
      ∑ E : Finset (Fin K), if T' ∪ E = S then P.pmf E else 0 := by
  unfold fRec
  refine Finset.sum_congr rfl fun E _ => ?_
  have hiff : (S \ T' ⊆ E ∧ Disjoint E (Finset.univ \ S)) ↔ T' ∪ E = S := by
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      simp only [Finset.mem_union]
      constructor
      · rintro (hx | hx)
        · exact hTS hx
        · by_contra hxS
          exact Finset.disjoint_left.mp h2 hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩)
      · intro hxS
        by_cases hxT : x ∈ T'
        · exact Or.inl hxT
        · exact Or.inr (h1 (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩))
    · intro hEq
      constructor
      · intro x hx
        have ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
        rw [← hEq, Finset.mem_union] at hxS
        exact hxS.resolve_left hxT
      · rw [Finset.disjoint_left]
        intro x hxE hxC
        have hxS : x ∈ S := by rw [← hEq]; exact Finset.mem_union_right T' hxE
        exact (Finset.mem_sdiff.mp hxC).2 hxS
  exact if_congr hiff rfl rfl

lemma fRec_empty_sdiff_univ (P : ReceptionLaw K) (S : Finset (Fin K)) :
    fRec P S (Finset.univ \ S) = P.pmf S := by
  have h := fRec_sdiff_univ_eq P (Finset.empty_subset S)
  simp only [Finset.sdiff_empty, Finset.empty_union] at h
  rw [h, Finset.sum_eq_single S]
  · simp
  · intro E _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ S) hmem

lemma pRec_compl_eq_split (P : ReceptionLaw K) (k : Fin K) (S' : Finset (Fin K)) (hk : k ∉ S') :
    pRec P (Finset.univ \ S') =
      pRec P {k} +
      ∑ E : Finset (Fin K), if k ∉ E ∧ ¬(E ⊆ S') then P.pmf E else 0 := by
  unfold pRec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hkE : k ∈ E
  · have h1 : (E ∩ (Finset.univ \ S')).Nonempty :=
      ⟨k, Finset.mem_inter.mpr ⟨hkE, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩⟩
    have h2 : (E ∩ {k}).Nonempty := ⟨k, Finset.mem_inter.mpr ⟨hkE, Finset.mem_singleton_self k⟩⟩
    simp [h1, hkE]
  · have h2 : ¬ (E ∩ {k}).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty]
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hxE, rfl⟩; exact hkE hxE
    have h1 : (E ∩ (Finset.univ \ S')).Nonempty ↔ ¬(E ⊆ S') := by
      constructor
      · rintro ⟨x, hx⟩ hsub
        have ⟨hxE, hxC⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_sdiff.mp hxC).2 (hsub hxE)
      · intro hnsub
        obtain ⟨x, hxE, hxS⟩ := Finset.not_subset.mp hnsub
        exact ⟨x, Finset.mem_inter.mpr ⟨hxE, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩⟩⟩
    by_cases hsub : E ⊆ S'
    · have h1' : ¬ (E ∩ (Finset.univ \ S')).Nonempty := by rw [h1]; exact not_not.mpr hsub
      simp [h1', hkE, hsub]
    · have h1' : (E ∩ (Finset.univ \ S')).Nonempty := h1.mpr hsub
      simp [h1', hkE, hsub]

end ReceptionLawDefs

section OuterAndPeRegions

variable {K : ℕ}

/-- Linear functional `a_π · R = ∑_{j=0}^{K-1} R_{π(j)} / p({π(0), ..., π(j)})`
for a permutation `π` of `Fin K`. -/
noncomputable def permDot (P : ReceptionLaw K) (π : Equiv.Perm (Fin K)) (R : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, R (π j) / pRec P ((Finset.Iic j).image π)

/-- The permutation outer bound `𝒞_out = { R ≥ 0 : ∀ π, a_π · R ≤ 1 }`. -/
def outerBound (P : ReceptionLaw K) : Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧ ∀ π : Equiv.Perm (Fin K), permDot P π R ≤ 1 }

/-- Feasibility predicate for Wang's relaxed packet-evolution LP constraints (P2)-(P4)
together with `∑_T x_T ≤ 1` and nonnegativity (with `w` zero outside its valid domain
`T ⊆ S ∧ k ∉ S`). -/
def PeRelaxedFeasible (P : ReceptionLaw K) (R : Fin K → ℝ)
    (x : Finset (Fin K) → ℝ) (w : Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) : Prop :=
  (∀ T, 0 ≤ x T) ∧
  (∀ k S T, 0 ≤ w k S T) ∧
  (∀ k S T, ¬(T ⊆ S ∧ k ∉ S) → w k S T = 0) ∧
  (∑ T : Finset (Fin K), x T ≤ 1) ∧
  (∀ T : Finset (Fin K), T.Nonempty → ∀ k ∈ T,
    ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S), w k S (T.erase k) ≤ x T) ∧
  (∀ k : Fin K, R k ≤ pRec P Finset.univ * w k ∅ ∅) ∧
  (∀ k : Fin K, ∀ S : Finset (Fin K), S.Nonempty → k ∉ S →
    ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
      ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * w k S1 T1 ≤
    pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, w k S T1)

/-- Definition 1: The relaxed packet-evolution region `Λ^rel`. -/
def peRelaxed (P : ReceptionLaw K) : Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧ ∃ x w, PeRelaxedFeasible P R x w }

/-- For a given ordering-dependent extra constraint `extra` (Wang's eq. (12) for a fixed
cardinality-compatible order `≺`), the region `Λ_≺` with strict time constraint `∑ x_T < 1`. -/
def peOrderRegion (P : ReceptionLaw K)
    (extra : (Finset (Fin K) → ℝ) → (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) → Prop) :
    Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧
        ∃ x w, PeRelaxedFeasible P R x w ∧ (∑ T : Finset (Fin K), x T < 1) ∧ extra x w }

/-- The PE inner bound: closure of the convex hull of `⋃_ι Λ_{≺_ι}`. -/
def peInnerBound {ι : Sort*} (P : ReceptionLaw K)
    (extraFamily : ι → (Finset (Fin K) → ℝ) →
      (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) → Prop) : Set (Fin K → ℝ) :=
  closure (convexHull ℝ (⋃ i : ι, peOrderRegion P (extraFamily i)))

/-- Directional scaling `t_𝒳(R) = sup { t : t R ∈ 𝒳 }`. -/
noncomputable def supScale (X : Set (Fin K → ℝ)) (R : Fin K → ℝ) : ℝ :=
  sSup { t : ℝ | (t • R) ∈ X }

/-! ### Lemma 1: `Λ^rel` is closed, convex, and contains the PE inner bound -/

lemma peRelaxed_convex (P : ReceptionLaw K) : Convex ℝ (peRelaxed P) := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  rcases hR₁ with ⟨hR₁0, x₁, w₁, hx₁, hw₁, hw₁0, hP1₁, hP2₁, hP3₁, hP4₁⟩
  rcases hR₂ with ⟨hR₂0, x₂, w₂, hx₂, hw₂, hw₂0, hP1₂, hP2₂, hP3₂, hP4₂⟩
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hR₁0 k)) (mul_nonneg hb (hR₂0 k)),
    fun T => a * x₁ T + b * x₂ T,
    fun k S T => a * w₁ k S T + b * w₂ k S T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T; exact add_nonneg (mul_nonneg ha (hx₁ T)) (mul_nonneg hb (hx₂ T))
  · intro k S T; exact add_nonneg (mul_nonneg ha (hw₁ k S T)) (mul_nonneg hb (hw₂ k S T))
  · intro k S T h; simp [hw₁0 k S T h, hw₂0 k S T h]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  · intro T hT k hk
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hP2₁ T hT k hk) ha)
      (mul_le_mul_of_nonneg_left (hP2₂ T hT k hk) hb)
  · intro k
    have h1 := mul_le_mul_of_nonneg_left (hP3₁ k) ha
    have h2 := mul_le_mul_of_nonneg_left (hP3₂ k) hb
    change a * R₁ k + b * R₂ k ≤ pRec P Finset.univ * (a * w₁ k ∅ ∅ + b * w₂ k ∅ ∅)
    linarith
  · intro k S hS hkS
    have h1 := mul_le_mul_of_nonneg_left (hP4₁ k S hS hkS) ha
    have h2 := mul_le_mul_of_nonneg_left (hP4₂ k S hS hkS) hb
    have hL :
        ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬S ⊆ S1),
          ∑ T1 ∈ (S1 ∩ S).powerset,
            fRec P (S \ T1) (Finset.univ \ S) * (a * w₁ k S1 T1 + b * w₂ k S1 T1) =
        a * (∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬S ⊆ S1),
          ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * w₁ k S1 T1) +
        b * (∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬S ⊆ S1),
          ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * w₂ k S1 T1) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun T1 _ => by ring
    have hR :
        pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, (a * w₁ k S T1 + b * w₂ k S T1) =
        a * (pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, w₁ k S T1) +
        b * (pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, w₂ k S T1) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hL, hR]
    exact add_le_add h1 h2

lemma peRelaxed_isClosed (P : ReceptionLaw K) : IsClosed (peRelaxed P) := by
  -- The joint feasible set `F` of `(R, x, w)` is a closed subset of a compact box,
  -- hence compact; its projection onto `R` is compact, hence closed.
  let X := (Fin K → ℝ) × (Finset (Fin K) → ℝ) ×
    (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ)
  let F : Set X := { p | (∀ k, 0 ≤ p.1 k) ∧ PeRelaxedFeasible P p.1 p.2.1 p.2.2 }
  have hF_closed : IsClosed F := by
    have h0 : IsClosed { p : X | ∀ k, 0 ≤ p.1 k } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const
        ((continuous_apply k).comp continuous_fst)
    have h1 : IsClosed { p : X | ∀ T, 0 ≤ p.2.1 T } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun T => isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed { p : X | ∀ k S T, 0 ≤ p.2.2 k S T } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun S => isClosed_iInter fun T =>
        isClosed_le continuous_const (by fun_prop)
    have h3 : IsClosed { p : X | ∀ k S T, ¬(T ⊆ S ∧ k ∉ S) → p.2.2 k S T = 0 } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun S => isClosed_iInter fun T =>
        isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    have h4 : IsClosed { p : X | ∑ T : Finset (Fin K), p.2.1 T ≤ 1 } :=
      isClosed_le (by dsimp only [X]; fun_prop) continuous_const
    have h5 : IsClosed { p : X | ∀ T : Finset (Fin K), T.Nonempty → ∀ k ∈ T,
        ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
          p.2.2 k S (T.erase k) ≤ p.2.1 T } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun k =>
        isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
    have h6 : IsClosed { p : X | ∀ k : Fin K, p.1 k ≤ pRec P Finset.univ * p.2.2 k ∅ ∅ } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le
        ((continuous_apply k).comp continuous_fst) (by fun_prop)
    have h7 : IsClosed { p : X | ∀ k : Fin K, ∀ S : Finset (Fin K), S.Nonempty → k ∉ S →
        ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
          ∑ T1 ∈ (S1 ∩ S).powerset,
            fRec P (S \ T1) (Finset.univ \ S) * p.2.2 k S1 T1 ≤
        pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, p.2.2 k S T1 } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
    have hEq : F =
        { p : X | ∀ k, 0 ≤ p.1 k } ∩
        ({ p : X | ∀ T, 0 ≤ p.2.1 T } ∩
        ({ p : X | ∀ k S T, 0 ≤ p.2.2 k S T } ∩
        ({ p : X | ∀ k S T, ¬(T ⊆ S ∧ k ∉ S) → p.2.2 k S T = 0 } ∩
        ({ p : X | ∑ T : Finset (Fin K), p.2.1 T ≤ 1 } ∩
        ({ p : X | ∀ T : Finset (Fin K), T.Nonempty → ∀ k ∈ T,
            ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
              p.2.2 k S (T.erase k) ≤ p.2.1 T } ∩
        ({ p : X | ∀ k : Fin K, p.1 k ≤ pRec P Finset.univ * p.2.2 k ∅ ∅ } ∩
         { p : X | ∀ k : Fin K, ∀ S : Finset (Fin K), S.Nonempty → k ∉ S →
            ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
              ∑ T1 ∈ (S1 ∩ S).powerset,
                fRec P (S \ T1) (Finset.univ \ S) * p.2.2 k S1 T1 ≤
            pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, p.2.2 k S T1 })))))) := by
      ext p; simp [F, PeRelaxedFeasible]
    rw [hEq]
    exact h0.inter (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7))))))
  let B : Set X :=
    (Set.univ.pi fun _ : Fin K => Set.Icc (0 : ℝ) 1) ×ˢ
    ((Set.univ.pi fun _ : Finset (Fin K) => Set.Icc (0 : ℝ) 1) ×ˢ
     (Set.univ.pi fun _ : Fin K => Set.univ.pi fun _ : Finset (Fin K) =>
        Set.univ.pi fun _ : Finset (Fin K) => Set.Icc (0 : ℝ) 1))
  have hB_compact : IsCompact B :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          isCompact_univ_pi fun _ => isCompact_Icc))
  have hFB : F ⊆ B := by
    intro ⟨R, x, w⟩ ⟨hR0, hx0, hw0, hw_out, hP1, hP2, hP3, _⟩
    have hx_le : ∀ T, x T ≤ 1 := fun T =>
      (Finset.single_le_sum (fun T' _ => hx0 T') (Finset.mem_univ T)).trans hP1
    have hw_le : ∀ k S T', w k S T' ≤ 1 := by
      intro k S T'
      by_cases hvalid : T' ⊆ S ∧ k ∉ S
      · rcases hvalid with ⟨hTS, hkS⟩
        have hkT' : k ∉ T' := fun h => hkS (hTS h)
        let T := insert k T'
        have hTne : T.Nonempty := ⟨k, Finset.mem_insert_self k T'⟩
        have hkT : k ∈ T := Finset.mem_insert_self k T'
        have hTerase : T.erase k = T' := Finset.erase_insert hkT'
        have hSmem : S ∈ Finset.univ.filter (fun S' => T.erase k ⊆ S' ∧ k ∉ S') := by
          simp [hTerase, hTS, hkS]
        have h1 : w k S T' ≤ ∑ S' ∈ Finset.univ.filter (fun S' => T.erase k ⊆ S' ∧ k ∉ S'),
            w k S' (T.erase k) := by
          rw [← hTerase]
          exact Finset.single_le_sum (fun S' _ => hw0 k S' (T.erase k)) hSmem
        exact (h1.trans (hP2 T hTne k hkT)).trans (hx_le T)
      · dsimp only at hw_out
        rw [hw_out k S T' hvalid]; norm_num
    have hR_le : ∀ k, R k ≤ 1 := fun k => by
      have h1 := hP3 k
      have h2 : pRec P Finset.univ * w k ∅ ∅ ≤ 1 * 1 :=
        mul_le_mul (pRec_le_one P Finset.univ) (hw_le k ∅ ∅) (hw0 k ∅ ∅) zero_le_one
      linarith
    exact ⟨fun k _ => ⟨hR0 k, hR_le k⟩,
      ⟨fun T _ => ⟨hx0 T, hx_le T⟩,
       fun k _ S _ T' _ => ⟨hw0 k S T', hw_le k S T'⟩⟩⟩
  have hF_compact : IsCompact F := hB_compact.of_isClosed_subset hF_closed hFB
  have hproj : Prod.fst '' F = peRelaxed P := by
    ext R
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, F, peRelaxed,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, b, h1, h2⟩ => ⟨h1, a, b, h2⟩, fun ⟨h1, a, b, h2⟩ => ⟨a, b, h1, h2⟩⟩
  rw [← hproj]
  exact (hF_compact.image continuous_fst).isClosed

/-- **Lemma 1 (`lem:relax`)**: `Λ^rel` is closed, convex, and contains the PE inner bound
for any family of ordering-dependent extra constraints. -/
theorem peInnerBound_subset_peRelaxed {ι : Sort*} (P : ReceptionLaw K)
    (extraFamily : ι → (Finset (Fin K) → ℝ) →
      (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) → Prop) :
    peInnerBound P extraFamily ⊆ peRelaxed P := by
  unfold peInnerBound
  refine closure_minimal ?_ (peRelaxed_isClosed P)
  refine convexHull_min ?_ (peRelaxed_convex P)
  refine Set.iUnion_subset fun i R hR => ?_
  rcases hR with ⟨hR0, x, w, hfeas, _, _⟩
  exact ⟨hR0, x, w, hfeas⟩

/-! ### Polyhedrality of `Λ^rel` (Lemma 1) via Fourier–Motzkin Elimination -/

/-- A subset `S ⊆ (ι → ℝ)` is a convex polyhedron (H-representation) if it is a finite
intersection of closed linear half-spaces `{ x | ∑ j, a j * x j ≤ b }`. -/
def IsPolyhedron {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) : Prop :=
  ∃ F : Finset ((ι → ℝ) × ℝ), S = { x | ∀ p ∈ F, ∑ j, p.1 j * x j ≤ p.2 }

private lemma isPolyhedron_univ {ι : Type*} [Fintype ι] :
    IsPolyhedron (Set.univ : Set (ι → ℝ)) :=
  ⟨∅, by ext x; simp⟩

private lemma isPolyhedron_halfspace {ι : Type*} [Fintype ι] (a : ι → ℝ) (b : ℝ) :
    IsPolyhedron { x : ι → ℝ | ∑ j, a j * x j ≤ b } :=
  ⟨{(a, b)}, by ext x; simp⟩

private lemma isPolyhedron_inter {ι : Type*} [Fintype ι] {S₁ S₂ : Set (ι → ℝ)}
    (h₁ : IsPolyhedron S₁) (h₂ : IsPolyhedron S₂) : IsPolyhedron (S₁ ∩ S₂) := by
  classical
  rcases h₁ with ⟨F₁, rfl⟩
  rcases h₂ with ⟨F₂, rfl⟩
  refine ⟨F₁ ∪ F₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
  exact ⟨fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p),
    fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩⟩

private lemma isPolyhedron_iInter {ι α : Type*} [Fintype ι] [Fintype α]
    {S : α → Set (ι → ℝ)} (hS : ∀ a, IsPolyhedron (S a)) :
    IsPolyhedron (⋂ a, S a) := by
  classical
  choose F hF using hS
  refine ⟨Finset.univ.biUnion F, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
    forall_exists_index]
  constructor
  · intro hx p a hp
    have hxa := hx a
    rw [hF a] at hxa
    exact hxa p hp
  · intro hx a
    rw [hF a]
    exact fun p hp => hx p a hp

private lemma isPolyhedron_imp {ι : Type*} [Fintype ι] (Q : Prop) {S : Set (ι → ℝ)}
    (hS : Q → IsPolyhedron S) : IsPolyhedron { x : ι → ℝ | Q → x ∈ S } := by
  by_cases hQ : Q
  · convert hS hQ using 1; ext x; simp [hQ]
  · convert isPolyhedron_univ (ι := ι) using 1; ext x; simp [hQ]

private lemma isPolyhedron_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {S : Set (α → ℝ)} (hS : IsPolyhedron S) :
    IsPolyhedron { y : β → ℝ | (y ∘ e) ∈ S } := by
  classical
  rcases hS with ⟨F, rfl⟩
  refine ⟨F.image (fun p => (fun b => p.1 (e.symm b), p.2)), ?_⟩
  ext y
  simp only [Set.mem_setOf_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ => ?_
  have hsum : ∑ b : β, p.1 (e.symm b) * y b = ∑ a : α, p.1 a * (y ∘ e) a :=
    Fintype.sum_equiv e.symm _ _ fun b => by simp
  rw [hsum]

/-- Single-variable Fourier–Motzkin elimination: projecting a finite-halfspace polyhedron
in `Option α → ℝ` onto `α → ℝ` yields a finite-halfspace polyhedron. -/
private lemma isPolyhedron_proj_option {α : Type*} [Fintype α] {S : Set (Option α → ℝ)}
    (hS : IsPolyhedron S) :
    IsPolyhedron { x : α → ℝ | ∃ t : ℝ, Option.elim' t x ∈ S } := by
  classical
  rcases hS with ⟨F, rfl⟩
  let F₀ := F.filter (fun p => p.1 none = 0)
  let Fpos := F.filter (fun p => 0 < p.1 none)
  let Fneg := F.filter (fun p => p.1 none < 0)
  let F' : Finset ((α → ℝ) × ℝ) :=
    F₀.image (fun p => (fun j => p.1 (some j), p.2)) ∪
    (Fpos ×ˢ Fneg).image (fun pq =>
      (fun j => (-pq.2.1 none) * pq.1.1 (some j) + pq.1.1 none * pq.2.1 (some j),
       (-pq.2.1 none) * pq.1.2 + pq.1.1 none * pq.2.2))
  refine ⟨F', ?_⟩
  ext x
  simp only [Set.mem_setOf_eq]
  have hsplit : ∀ (p : (Option α → ℝ) × ℝ) (t : ℝ),
      ∑ o : Option α, p.1 o * Option.elim' t x o =
        p.1 none * t + ∑ j : α, p.1 (some j) * x j := fun p t => by
    rw [Fintype.sum_option]; rfl
  constructor
  · rintro ⟨t, ht⟩ q hq
    simp only [F', Finset.mem_union, Finset.mem_image, Finset.mem_product] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨⟨p, r⟩, ⟨hp, hr⟩, rfl⟩
    · have hpF := (Finset.mem_filter.mp hp).1
      have hp0 := (Finset.mem_filter.mp hp).2
      have h1 := ht p hpF
      rw [hsplit, hp0, zero_mul, zero_add] at h1
      exact h1
    · have hpF := (Finset.mem_filter.mp hp).1
      have hppos : 0 < p.1 none := (Finset.mem_filter.mp hp).2
      have hrF := (Finset.mem_filter.mp hr).1
      have hrneg : r.1 none < 0 := (Finset.mem_filter.mp hr).2
      have h1 := ht p hpF
      have h2 := ht r hrF
      rw [hsplit] at h1 h2
      have hsum_eq :
          ∑ j : α, ((-r.1 none) * p.1 (some j) + p.1 none * r.1 (some j)) * x j =
          (-r.1 none) * (∑ j : α, p.1 (some j) * x j) +
            p.1 none * (∑ j : α, r.1 (some j) * x j) := by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum_eq]
      nlinarith
  · intro hq
    have h0_ok : ∀ p ∈ F₀, ∑ j : α, p.1 (some j) * x j ≤ p.2 := fun p hp =>
      hq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    have hpair_ok : ∀ p ∈ Fpos, ∀ r ∈ Fneg,
        (∑ j : α, r.1 (some j) * x j - r.2) / (-r.1 none) ≤
        (p.2 - ∑ j : α, p.1 (some j) * x j) / p.1 none := by
      intro p hp r hr
      have hppos : 0 < p.1 none := (Finset.mem_filter.mp hp).2
      have hrneg : r.1 none < 0 := (Finset.mem_filter.mp hr).2
      have hmrpos : 0 < -r.1 none := neg_pos.mpr hrneg
      have hmem : ((fun j => (-r.1 none) * p.1 (some j) + p.1 none * r.1 (some j)),
          (-r.1 none) * p.2 + p.1 none * r.2) ∈ F' :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, r), Finset.mem_product.mpr ⟨hp, hr⟩, rfl⟩)
      have h1 := hq _ hmem
      have hsum_eq :
          ∑ j : α, ((-r.1 none) * p.1 (some j) + p.1 none * r.1 (some j)) * x j =
          (-r.1 none) * (∑ j : α, p.1 (some j) * x j) +
            p.1 none * (∑ j : α, r.1 (some j) * x j) := by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum_eq] at h1
      rw [div_le_div_iff₀ hmrpos hppos]
      linarith
    let lb : (Option α → ℝ) × ℝ → ℝ := fun r => (∑ j : α, r.1 (some j) * x j - r.2) / (-r.1 none)
    let ub : (Option α → ℝ) × ℝ → ℝ := fun p => (p.2 - ∑ j : α, p.1 (some j) * x j) / p.1 none
    have hex_t : ∃ t : ℝ, (∀ r ∈ Fneg, lb r ≤ t) ∧ (∀ p ∈ Fpos, t ≤ ub p) := by
      by_cases hneg : Fneg.Nonempty
      · refine ⟨Fneg.sup' hneg lb, fun r hr => Finset.le_sup' lb hr, fun p hp => ?_⟩
        exact Finset.sup'_le hneg lb fun r hr => hpair_ok p hp r hr
      · rw [Finset.not_nonempty_iff_eq_empty] at hneg
        by_cases hpos : Fpos.Nonempty
        · refine ⟨Fpos.inf' hpos ub, fun r hr => by simp [hneg] at hr,
            fun p hp => Finset.inf'_le ub hp⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hpos
          exact ⟨0, fun r hr => by simp [hneg] at hr, fun p hp => by simp [hpos] at hp⟩
    obtain ⟨t, ht_lb, ht_ub⟩ := hex_t
    refine ⟨t, fun p hpF => ?_⟩
    rw [hsplit]
    rcases lt_trichotomy (p.1 none) 0 with hlt | heq | hgt
    · have hpneg : p ∈ Fneg := Finset.mem_filter.mpr ⟨hpF, hlt⟩
      have h1 := ht_lb p hpneg
      dsimp only [lb] at h1
      rw [div_le_iff₀ (neg_pos.mpr hlt)] at h1
      linarith
    · have hp0 : p ∈ F₀ := Finset.mem_filter.mpr ⟨hpF, heq⟩
      have h1 := h0_ok p hp0
      rw [heq, zero_mul, zero_add]
      exact h1
    · have hppos : p ∈ Fpos := Finset.mem_filter.mpr ⟨hpF, hgt⟩
      have h1 := ht_ub p hppos
      dsimp only [ub] at h1
      rw [le_div_iff₀ hgt] at h1
      linarith

/-- Eliminating `n` auxiliary variables `Fin n` from a polyhedron. -/
private lemma isPolyhedron_proj_fin {α : Type*} [Fintype α] :
    ∀ (n : ℕ) {S : Set (α ⊕ Fin n → ℝ)}, IsPolyhedron S →
      IsPolyhedron { x : α → ℝ | ∃ y : Fin n → ℝ, Sum.elim x y ∈ S }
  | 0, S, hS => by
    let e : α ⊕ Fin 0 ≃ α :=
      (Equiv.sumCongr (Equiv.refl α) (Equiv.equivEmpty (Fin 0))).trans (Equiv.sumEmpty α Empty)
    have h1 := isPolyhedron_equiv e hS
    convert h1 using 1
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hy⟩
      convert hy using 1
      ext z; rcases z with a | i
      · rfl
      · exact Fin.elim0 i
    · intro hx
      refine ⟨Fin.elim0, ?_⟩
      convert hx using 1
      ext z; rcases z with a | i
      · rfl
      · exact Fin.elim0 i
  | n + 1, S, hS => by
    let e : α ⊕ Fin (n + 1) ≃ Option (α ⊕ Fin n) :=
      { toFun := fun z => match z with
          | Sum.inl a => some (Sum.inl a)
          | Sum.inr i => Fin.cases none (fun j => some (Sum.inr j)) i
        invFun := fun o => match o with
          | none => Sum.inr 0
          | some (Sum.inl a) => Sum.inl a
          | some (Sum.inr j) => Sum.inr j.succ
        left_inv := fun z => by
          rcases z with a | i
          · rfl
          · refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun o => by
          rcases o with _ | (a | j)
          · rfl
          · rfl
          · rfl }
    have hS1 : IsPolyhedron { z : Option (α ⊕ Fin n) → ℝ | (z ∘ e) ∈ S } :=
      isPolyhedron_equiv e hS
    have hS2 : IsPolyhedron { w : α ⊕ Fin n → ℝ | ∃ t : ℝ, (Option.elim' t w ∘ e) ∈ S } :=
      isPolyhedron_proj_option hS1
    have hS3 := isPolyhedron_proj_fin n hS2
    convert hS3 using 1
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun j => y j.succ, y 0, ?_⟩
      convert hy using 1
      ext z; rcases z with a | i
      · rfl
      · refine Fin.cases rfl (fun j => rfl) i
    · rintro ⟨y, t, hyt⟩
      refine ⟨Fin.cases t y, ?_⟩
      convert hyt using 1
      ext z; rcases z with a | i
      · rfl
      · refine Fin.cases rfl (fun j => rfl) i

/-- Projection of a finite-halfspace polyhedron in `α ⊕ β → ℝ` onto `α → ℝ` is a polyhedron. -/
private lemma isPolyhedron_proj {α β : Type*} [Fintype α] [Fintype β]
    {S : Set (α ⊕ β → ℝ)} (hS : IsPolyhedron S) :
    IsPolyhedron { x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ S } := by
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let e : α ⊕ β ≃ α ⊕ Fin (Fintype.card β) := Equiv.sumCongr (Equiv.refl α) eβ
  have h1 : IsPolyhedron { z : α ⊕ Fin (Fintype.card β) → ℝ | (z ∘ e) ∈ S } :=
    isPolyhedron_equiv e hS
  have h2 := isPolyhedron_proj_fin (Fintype.card β) h1
  convert h2 using 1
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ eβ.symm, ?_⟩
    convert hy using 1
    ext z; rcases z with a | b
    · rfl
    · simp [e]
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ eβ, ?_⟩
    convert hy using 1
    ext z; rcases z with a | b
    · rfl
    · simp [e]

/-- **Lemma 1 (`lem:relax`, polyhedrality)**: `Λ^rel` is a convex polyhedron (a finite
intersection of closed linear half-spaces in `Fin K → ℝ`). -/
theorem peRelaxed_isPolyhedron (P : ReceptionLaw K) : IsPolyhedron (peRelaxed P) := by
  classical
  let Aux := Finset (Fin K) ⊕ (Fin K × Finset (Fin K) × Finset (Fin K))
  let Rof : (Fin K ⊕ Aux → ℝ) → (Fin K → ℝ) := fun z k => z (Sum.inl k)
  let xof : (Fin K ⊕ Aux → ℝ) → (Finset (Fin K) → ℝ) := fun z T => z (Sum.inr (Sum.inl T))
  let wof : (Fin K ⊕ Aux → ℝ) → (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) :=
    fun z k S T => z (Sum.inr (Sum.inr (k, S, T)))
  let Fjoint : Set (Fin K ⊕ Aux → ℝ) :=
    { z | (∀ k, 0 ≤ Rof z k) ∧ PeRelaxedFeasible P (Rof z) (xof z) (wof z) }
  have hlin_var : ∀ (idx : Fin K ⊕ Aux) (c : ℝ),
      ∀ z : Fin K ⊕ Aux → ℝ, ∑ i : Fin K ⊕ Aux, (if i = idx then c else 0) * z i = c * z idx := by
    intro idx c z
    rw [Finset.sum_eq_single idx]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have h0 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ | ∀ k, 0 ≤ Rof z k } := by
    rw [show { z : Fin K ⊕ Aux → ℝ | ∀ k, 0 ≤ Rof z k } =
      ⋂ k : Fin K, { z | ∑ i, (if i = Sum.inl k then (-1 : ℝ) else 0) * z i ≤ 0 } by
      ext z; simp [Rof]]
    exact isPolyhedron_iInter fun k => isPolyhedron_halfspace _ _
  have h1 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ | ∀ T, 0 ≤ xof z T } := by
    rw [show { z : Fin K ⊕ Aux → ℝ | ∀ T, 0 ≤ xof z T } =
      ⋂ T : Finset (Fin K), { z | ∑ i, (if i = Sum.inr (Sum.inl T) then (-1 : ℝ) else 0) * z i ≤ 0 } by
      ext z; simp [xof]]
    exact isPolyhedron_iInter fun T => isPolyhedron_halfspace _ _
  have h2 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ | ∀ k S T, 0 ≤ wof z k S T } := by
    rw [show { z : Fin K ⊕ Aux → ℝ | ∀ k S T, 0 ≤ wof z k S T } =
      ⋂ k : Fin K, ⋂ S : Finset (Fin K), ⋂ T : Finset (Fin K),
        { z | ∑ i, (if i = Sum.inr (Sum.inr (k, S, T)) then (-1 : ℝ) else 0) * z i ≤ 0 } by
      ext z; simp [wof]]
    exact isPolyhedron_iInter fun k => isPolyhedron_iInter fun S => isPolyhedron_iInter fun T =>
      isPolyhedron_halfspace _ _
  have h3 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ | ∀ k S T, ¬(T ⊆ S ∧ k ∉ S) → wof z k S T = 0 } := by
    rw [show { z : Fin K ⊕ Aux → ℝ | ∀ k S T, ¬(T ⊆ S ∧ k ∉ S) → wof z k S T = 0 } =
      ⋂ k : Fin K, ⋂ S : Finset (Fin K), ⋂ T : Finset (Fin K),
        { z | ¬(T ⊆ S ∧ k ∉ S) →
          z ∈ ({ z | ∑ i, (if i = Sum.inr (Sum.inr (k, S, T)) then (1 : ℝ) else 0) * z i ≤ 0 } ∩
               { z | ∑ i, (if i = Sum.inr (Sum.inr (k, S, T)) then (-1 : ℝ) else 0) * z i ≤ 0 }) } by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, wof]
      refine forall₃_congr fun k S T => imp_congr_right fun _ => ?_
      rw [hlin_var, hlin_var]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1', h2'⟩; linarith]
    exact isPolyhedron_iInter fun k => isPolyhedron_iInter fun S => isPolyhedron_iInter fun T =>
      isPolyhedron_imp _ fun _ =>
        isPolyhedron_inter (isPolyhedron_halfspace _ _) (isPolyhedron_halfspace _ _)
  have h4 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ | ∑ T : Finset (Fin K), xof z T ≤ 1 } := by
    let a : Fin K ⊕ Aux → ℝ := fun i => match i with
      | Sum.inr (Sum.inl _) => 1
      | _ => 0
    have hsum : ∀ z, ∑ i : Fin K ⊕ Aux, a i * z i = ∑ T : Finset (Fin K), xof z T := by
      intro z
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [a, xof]
    convert isPolyhedron_halfspace a 1 using 1
    ext z; simp [hsum]
  have h5 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ |
      ∀ T : Finset (Fin K), T.Nonempty → ∀ k ∈ T,
        ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
          wof z k S (T.erase k) ≤ xof z T } := by
    have hsingle : ∀ (T : Finset (Fin K)) (k : Fin K),
        IsPolyhedron { z : Fin K ⊕ Aux → ℝ |
          ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
            wof z k S (T.erase k) ≤ xof z T } := by
      intro T k
      let a : Fin K ⊕ Aux → ℝ := fun i => match i with
        | Sum.inr (Sum.inl T') => if T' = T then -1 else 0
        | Sum.inr (Sum.inr (k', S', T')) =>
            if k' = k ∧ T' = T.erase k ∧ (T.erase k ⊆ S' ∧ k ∉ S') then 1 else 0
        | _ => 0
      have hsum : ∀ z, ∑ i : Fin K ⊕ Aux, a i * z i =
          (∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
            wof z k S (T.erase k)) - xof z T := by
        intro z
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have h1' : ∑ k' : Fin K, a (Sum.inl k') * z (Sum.inl k') = 0 := by simp [a]
        have h2' : ∑ T' : Finset (Fin K), a (Sum.inr (Sum.inl T')) * z (Sum.inr (Sum.inl T')) =
            -xof z T := by
          rw [Finset.sum_eq_single T]
          · simp [a, xof]
          · intro T' _ hne; simp [a, hne]
          · intro h; exact absurd (Finset.mem_univ T) h
        have h3' : ∑ p : Fin K × Finset (Fin K) × Finset (Fin K),
              a (Sum.inr (Sum.inr p)) * z (Sum.inr (Sum.inr p)) =
            ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
              wof z k S (T.erase k) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
          · rw [Fintype.sum_prod_type, Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_eq_single (T.erase k)]
            · by_cases hcond : T.erase k ⊆ S ∧ k ∉ S <;> simp [a, wof, hcond]
            · intro T' _ hne; simp [a, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k' _ hne
            refine Finset.sum_eq_zero fun p _ => by simp [a, hne]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [h1', zero_add, h2', h3']; ring
      convert isPolyhedron_halfspace a 0 using 1
      ext z; simp only [Set.mem_setOf_eq, hsum, sub_nonpos]
    rw [show { z : Fin K ⊕ Aux → ℝ |
        ∀ T : Finset (Fin K), T.Nonempty → ∀ k ∈ T,
          ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
            wof z k S (T.erase k) ≤ xof z T } =
      ⋂ T : Finset (Fin K), ⋂ k : Fin K,
        { z | (T.Nonempty ∧ k ∈ T) →
          z ∈ { z | ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
            wof z k S (T.erase k) ≤ xof z T } } by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_iInter, and_imp]
      exact ⟨fun h T k hT hk => h T hT k hk, fun h T hT k hk => h T k hT hk⟩]
    exact isPolyhedron_iInter fun T => isPolyhedron_iInter fun k =>
      isPolyhedron_imp _ fun _ => hsingle T k
  have h6 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ |
      ∀ k : Fin K, Rof z k ≤ pRec P Finset.univ * wof z k ∅ ∅ } := by
    have hsingle : ∀ k : Fin K,
        IsPolyhedron { z : Fin K ⊕ Aux → ℝ | Rof z k ≤ pRec P Finset.univ * wof z k ∅ ∅ } := by
      intro k
      let a : Fin K ⊕ Aux → ℝ := fun i =>
        (if i = Sum.inl k then 1 else 0) +
        (if i = Sum.inr (Sum.inr (k, ∅, ∅)) then -pRec P Finset.univ else 0)
      have hsum : ∀ z, ∑ i : Fin K ⊕ Aux, a i * z i =
          Rof z k - pRec P Finset.univ * wof z k ∅ ∅ := by
        intro z
        simp only [a, add_mul, Finset.sum_add_distrib, hlin_var, Rof, wof]
        ring
      convert isPolyhedron_halfspace a 0 using 1
      ext z; simp only [Set.mem_setOf_eq, hsum, sub_nonpos]
    rw [show { z : Fin K ⊕ Aux → ℝ | ∀ k : Fin K, Rof z k ≤ pRec P Finset.univ * wof z k ∅ ∅ } =
      ⋂ k : Fin K, { z | Rof z k ≤ pRec P Finset.univ * wof z k ∅ ∅ } by
      ext z; simp]
    exact isPolyhedron_iInter hsingle
  have h7 : IsPolyhedron { z : Fin K ⊕ Aux → ℝ |
      ∀ k : Fin K, ∀ S : Finset (Fin K), S.Nonempty → k ∉ S →
        ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
          ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 ≤
        pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, wof z k S T1 } := by
    have hsingle : ∀ (k : Fin K) (S : Finset (Fin K)),
        IsPolyhedron { z : Fin K ⊕ Aux → ℝ |
          ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
            ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 ≤
          pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, wof z k S T1 } := by
      intro k S
      let a : Fin K ⊕ Aux → ℝ := fun i => match i with
        | Sum.inr (Sum.inr (k', S1, T1)) =>
            (if k' = k ∧ (k ∉ S1 ∧ ¬(S ⊆ S1)) ∧ T1 ∈ (S1 ∩ S).powerset
              then fRec P (S \ T1) (Finset.univ \ S) else 0) +
            (if k' = k ∧ S1 = S ∧ T1 ∈ S.powerset
              then -pRec P (Finset.univ \ S) else 0)
        | _ => 0
      have hsum : ∀ z, ∑ i : Fin K ⊕ Aux, a i * z i =
          (∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
            ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1) -
          pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, wof z k S T1 := by
        intro z
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have h1' : ∑ k' : Fin K, a (Sum.inl k') * z (Sum.inl k') = 0 := by simp [a]
        have h2' : ∑ T' : Finset (Fin K), a (Sum.inr (Sum.inl T')) * z (Sum.inr (Sum.inl T')) = 0 := by
          simp [a]
        rw [h1', h2', zero_add, zero_add]
        simp only [a, add_mul, Finset.sum_add_distrib]
        have hL :
            ∑ p : Fin K × Finset (Fin K) × Finset (Fin K),
              (if p.1 = k ∧ (k ∉ p.2.1 ∧ ¬S ⊆ p.2.1) ∧ p.2.2 ∈ (p.2.1 ∩ S).powerset
                then fRec P (S \ p.2.2) (Finset.univ \ S) else 0) * z (Sum.inr (Sum.inr p)) =
            ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
              ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
          · rw [Fintype.sum_prod_type, Finset.sum_filter]
            refine Finset.sum_congr rfl fun S1 _ => ?_
            by_cases hS1 : k ∉ S1 ∧ ¬S ⊆ S1
            · rw [if_pos hS1]
              have hpow : ∑ T1 ∈ (S1 ∩ S).powerset,
                    fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 =
                  ∑ T1 : Finset (Fin K),
                    if T1 ∈ (S1 ∩ S).powerset
                    then fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 else 0 := by
                rw [← Finset.sum_filter]; congr 1; ext T1; simp
              rw [hpow]
              refine Finset.sum_congr rfl fun T1 _ => by
                by_cases hT1 : T1 ∈ (S1 ∩ S).powerset <;> simp [hS1, hT1, wof]
            · rw [if_neg hS1]
              exact Finset.sum_eq_zero fun T1 _ => by simp [hS1]
          · intro k' _ hne
            exact Finset.sum_eq_zero fun p _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hR :
            ∑ p : Fin K × Finset (Fin K) × Finset (Fin K),
              (if p.1 = k ∧ p.2.1 = S ∧ p.2.2 ∈ S.powerset
                then -pRec P (Finset.univ \ S) else 0) * z (Sum.inr (Sum.inr p)) =
            -(pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, wof z k S T1) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single S]
            · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              have hpow : ∑ T1 ∈ S.powerset, -(pRec P (Finset.univ \ S) * wof z k S T1) =
                  ∑ T1 : Finset (Fin K),
                    if T1 ∈ S.powerset then -(pRec P (Finset.univ \ S) * wof z k S T1) else 0 := by
                rw [← Finset.sum_filter]; congr 1; ext T1; simp
              rw [hpow]
              refine Finset.sum_congr rfl fun T1 _ => by
                by_cases hT1 : T1 ∈ S.powerset <;> simp [hT1, wof]
            · intro S1 _ hne
              exact Finset.sum_eq_zero fun T1 _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ S) h
          · intro k' _ hne
            exact Finset.sum_eq_zero fun p _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hL, hR]; ring
      convert isPolyhedron_halfspace a 0 using 1
      ext z; simp only [Set.mem_setOf_eq, hsum, sub_nonpos]
    rw [show { z : Fin K ⊕ Aux → ℝ |
        ∀ k : Fin K, ∀ S : Finset (Fin K), S.Nonempty → k ∉ S →
          ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
            ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 ≤
          pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, wof z k S T1 } =
      ⋂ k : Fin K, ⋂ S : Finset (Fin K),
        { z | (S.Nonempty ∧ k ∉ S) →
          z ∈ { z | ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
            ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 ≤
          pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, wof z k S T1 } } by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, and_imp]]
    exact isPolyhedron_iInter fun k => isPolyhedron_iInter fun S =>
      isPolyhedron_imp _ fun _ => hsingle k S
  have hFjoint : IsPolyhedron Fjoint := by
    have hEq : Fjoint =
        { z | ∀ k, 0 ≤ Rof z k } ∩
        ({ z | ∀ T, 0 ≤ xof z T } ∩
        ({ z | ∀ k S T, 0 ≤ wof z k S T } ∩
        ({ z | ∀ k S T, ¬(T ⊆ S ∧ k ∉ S) → wof z k S T = 0 } ∩
        ({ z | ∑ T : Finset (Fin K), xof z T ≤ 1 } ∩
        ({ z | ∀ T : Finset (Fin K), T.Nonempty → ∀ k ∈ T,
            ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S),
              wof z k S (T.erase k) ≤ xof z T } ∩
        ({ z | ∀ k : Fin K, Rof z k ≤ pRec P Finset.univ * wof z k ∅ ∅ } ∩
         { z | ∀ k : Fin K, ∀ S : Finset (Fin K), S.Nonempty → k ∉ S →
            ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
              ∑ T1 ∈ (S1 ∩ S).powerset,
                fRec P (S \ T1) (Finset.univ \ S) * wof z k S1 T1 ≤
            pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, wof z k S T1 })))))) := by
      ext z; simp [Fjoint, PeRelaxedFeasible]
    rw [hEq]
    exact isPolyhedron_inter h0 (isPolyhedron_inter h1 (isPolyhedron_inter h2
      (isPolyhedron_inter h3 (isPolyhedron_inter h4 (isPolyhedron_inter h5
        (isPolyhedron_inter h6 h7))))))
  have hproj : peRelaxed P = { R : Fin K → ℝ | ∃ y : Aux → ℝ, Sum.elim R y ∈ Fjoint } := by
    ext R
    simp only [peRelaxed, Fjoint, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hR0, x, w, hfeas⟩
      let y : Aux → ℝ := Sum.elim x (fun p => w p.1 p.2.1 p.2.2)
      refine ⟨y, ?_, ?_⟩
      · simpa [Rof] using hR0
      · simpa [Rof, xof, wof, y] using hfeas
    · rintro ⟨y, hR0, hfeas⟩
      exact ⟨by simpa [Rof] using hR0, xof (Sum.elim R y), wof (Sum.elim R y),
        by simpa [Rof] using hfeas⟩
  rw [hproj]
  exact isPolyhedron_proj hFjoint

end OuterAndPeRegions

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
