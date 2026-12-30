import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.Feasibility
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.TwoPure
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.TwoCoupled
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.ThreeThree
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.ThreeFour

/-! Lemma 2 and the lower bounds on the information ratio of every perfect scheme on
every Vámos port. -/

open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.LinearInformationInequalityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-- Manuscript Lemma 2. For every perfect scheme on a representative port, there is one
vector that satisfies all rows of the coupled relaxation with the same share cost. Its
entropy profiles have the four stated groups of symmetries. -/
theorem symmetrized_coupled_extension {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    (hP : PerfectPort c.dealerFin P) (M : ℝ)
    (hcap : ∀ i : Fin 8, i ≠ c.dealerFin → normalizedEntropy c.dealerFin P (2 ^ i.val) ≤ M) :
    ∃ x : ℕ → ℝ, Feasible c x ∧ x 1 = M ∧
      ∃ h : Block → ℕ → ℝ,
        (∀ b, (b ≠ .depthOne ∨ c.depthOneCopies ≠ 0) → ∀ m < 2 ^ (c.layout b).width,
          entropyAt c x b m = h b m) ∧
        -- (1) dealer automorphisms on the base profile
        (∀ q ∈ stabilizer c.dealer, ∀ m, h .base (permute q m) = h .base m) ∧
        -- (2) page permutations, global symmetries, and per-page symmetries at depth one
        (∀ m < 2 ^ (c.layout .depthOne).width, ∀ m' < 2 ^ (c.layout .depthOne).width,
          (c.layout .depthOne).spineMask m' = (c.layout .depthOne).spineMask m →
          ((c.layout .depthOne).pageMasks m').Perm ((c.layout .depthOne).pageMasks m) →
          h .depthOne m = h .depthOne m') ∧
        (c.depthOneCopies ≠ 0 → ∀ st ∈ depthOneSymmetries c, ∀ m m',
          ActsOn (c.layout .depthOne) st.1 st.2 m m' → h .depthOne m = h .depthOne m') ∧
        (∀ qs : Fin (c.layout .depthOne).copies →
            Equiv.Perm (Fin (c.layout .depthOne).page.length), (∀ j, qs j ∈ ppSubgroup c) →
          ∀ m m', (c.layout .depthOne).spineMask m' = (c.layout .depthOne).spineMask m →
          (∀ j : Fin (c.layout .depthOne).copies,
            ((c.layout .depthOne).pageMasks m')[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
            permMask (qs j) (((c.layout .depthOne).pageMasks m)[j.val]'(by
              simp [CopyLayout.pageMasks, j.isLt]))) →
          h .depthOne m = h .depthOne m') ∧
        -- (3) the first-stage page swap
        (∀ m < 2 ^ (c.layout .first).width, ∀ m' < 2 ^ (c.layout .first).width,
          (c.layout .first).spineMask m' = (c.layout .first).spineMask m →
          ((c.layout .first).pageMasks m').Perm ((c.layout .first).pageMasks m) →
          h .first m = h .first m') ∧
        -- (4) the second-stage page swap and the four induced symmetries
        (∀ m < 2 ^ (c.layout .second).width, ∀ m' < 2 ^ (c.layout .second).width,
          (c.layout .second).spineMask m' = (c.layout .second).spineMask m →
          ((c.layout .second).pageMasks m').Perm ((c.layout .second).pageMasks m) →
          h .second m = h .second m') ∧
        (∀ st ∈ secondSymmetries, ∀ m < 2 ^ (c.layout .second).width,
          ∀ m' < 2 ^ (c.layout .second).width,
          ActsOn (c.layout .second) st.1 st.2 m m' → h .second m = h .second m') :=
  ⟨symVec c M P, symVec_feasible c P hP M hcap, rfl, blockBar c P,
    fun _ hb _ hm => symVec_block c M P hb hm,
    fun _ hq m => gBar_permute c P hq m,
    fun _ hm _ hm' h1 h2 => hd1Bar_pagePerm c P hm hm' h1 h2,
    fun hc _ hst _ _ ha => hd1Bar_global c hc P hst ha,
    fun qs hqs _ _ h1 h2 => hd1Bar_perPage c P qs hqs h1 h2,
    fun _ hm _ hm' h1 h2 => h1Bar_pagePerm c P hm hm' h1 h2,
    fun _ hm _ hm' h1 h2 => h2Bar_pagePerm c P hm hm' h1 h2,
    fun _ hst _ hm _ hm' ha => h2Bar_secondSymmetries c P hst hm hm' ha⟩

theorem portBounds_twoTriple {k : ℕ} (e : Fin 8) (he : 4 ≤ e.val)
    (P : ProbDist (Fin 8 → Fin k)) (hP : PerfectPort e P) (M : ℝ)
    (hcap : ∀ i : Fin 8, i ≠ e → normalizedEntropy e P (2 ^ i.val) ≤ M) :
    (54 / 47 : ℝ) ≤ M ∧ (404 / 351 : ℝ) ≤ M := by
  obtain ⟨p, hp, hpe⟩ := exists_orbit_perm_twoTriple e he
  constructor
  · have h := lower_twoPure (symVec_feasible .twoPure _
      (perfectPort_relabel (e := Case.twoPure.dealerFin) hp hpe hP) M
      (relabelDist_cap (e := Case.twoPure.dealerFin) hp hpe hcap))
    simpa [symVec_one] using h
  · have h := lower_twoCoupled (symVec_feasible .twoCoupled _
      (perfectPort_relabel (e := Case.twoCoupled.dealerFin) hp hpe hP) M
      (relabelDist_cap (e := Case.twoCoupled.dealerFin) hp hpe hcap))
    simpa [symVec_one] using h

theorem portBounds_threeTriple {k : ℕ} (e : Fin 8) (he : e.val < 4)
    (P : ProbDist (Fin 8 → Fin k)) (hP : PerfectPort e P) (M : ℝ)
    (hcap : ∀ i : Fin 8, i ≠ e → normalizedEntropy e P (2 ^ i.val) ≤ M) :
    (42 / 37 : ℝ) ≤ M ∧ (67 / 59 : ℝ) ≤ M := by
  obtain ⟨p, hp, hpe⟩ := exists_orbit_perm_threeTriple e he
  constructor
  · have h := lower_threeThree (symVec_feasible .threeThree _
      (perfectPort_relabel (e := Case.threeThree.dealerFin) hp hpe hP) M
      (relabelDist_cap (e := Case.threeThree.dealerFin) hp hpe hcap))
    simpa [symVec_one] using h
  · have h := lower_threeFour (symVec_feasible .threeFour _
      (perfectPort_relabel (e := Case.threeFour.dealerFin) hp hpe hP) M
      (relabelDist_cap (e := Case.threeFour.dealerFin) hp hpe hcap))
    simpa [symVec_one] using h

/-! ### Schemes with arbitrary finite alphabets -/

variable {A : Fin 8 → Type*} [∀ i, Fintype (A i)]

/-- A coalition is qualified for the port at `e` when adding `e` keeps the Vámos rank. -/
def PortQualified (e : Fin 8) (U : Finset (Fin 8)) : Prop :=
  vamosRankNat (insert e U) = vamosRankNat U

/-- A finite-valued perfect secret-sharing scheme on the Vámos port at `e`. Conditional
entropies are written as differences of joint entropies. -/
structure PerfectScheme (e : Fin 8) (S : ProbDist (∀ i, A i)) : Prop where
  secretPos : 0 < subsetEntropy S {e}
  recovery : ∀ U : Finset (Fin 8), e ∉ U → PortQualified e U →
    subsetEntropy S (insert e U) - subsetEntropy S U = 0
  privacy : ∀ U : Finset (Fin 8), e ∉ U → ¬ PortQualified e U →
    subsetEntropy S (insert e U) - subsetEntropy S U = subsetEntropy S {e}

/-- The largest share entropy divided by the secret entropy. -/
def informationRatio (e : Fin 8) (S : ProbDist (∀ i, A i)) : ℝ :=
  (Finset.univ.erase e).sup' (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ e)]
      simp)
    fun i => subsetEntropy S {i} / subsetEntropy S {e}

/-- Injective recoding of the separate alphabets preserves all joint entropies. -/
theorem subsetEntropy_recode {B : Fin 8 → Type*} [∀ i, Fintype (B i)] (f : ∀ i, A i → B i)
    (hf : ∀ i, Function.Injective (f i)) (S : ProbDist (∀ i, A i)) (U : Finset (Fin 8)) :
    subsetEntropy (S.map fun x i => f i (x i)) U = subsetEntropy S U := by
  unfold subsetEntropy
  rw [map_comp_eq]
  have hg : Function.Injective fun (y : ∀ i : U, A i.1) (i : U) => f i.1 (y i) := by
    intro y z h
    funext i
    exact hf i.1 (congrFun h i)
  rw [← shannonEntropy_map_injective (S.map fun x (i : U) => x i.1) hg, map_comp_eq]
  rfl

theorem maskSubset_insert (e : Fin 8) (m : ℕ) :
    maskSubset 8 (m ||| 2 ^ e.val) = insert e (maskSubset 8 m) := by
  rw [maskSubset_union, maskSubset_bit, Finset.union_comm, Finset.insert_eq]

theorem not_mem_maskSubset {e : Fin 8} {m : ℕ} (h : m &&& 2 ^ e.val = 0) :
    e ∉ maskSubset 8 m := by
  intro he
  have h1 : e ∈ maskSubset 8 (m &&& 2 ^ e.val) := by
    rw [maskSubset_inter, maskSubset_bit]
    exact Finset.mem_inter.mpr ⟨he, Finset.mem_singleton_self e⟩
  rw [h] at h1
  simp [maskSubset] at h1

/-- Every scheme can be recoded over one common alphabet, with its entropies unchanged. -/
theorem PerfectScheme.exists_port {e : Fin 8} {S : ProbDist (∀ i, A i)} (hS : PerfectScheme e S) :
    ∃ (k : ℕ) (P : ProbDist (Fin 8 → Fin k)), PerfectPort e P ∧
      ∀ i : Fin 8, i ≠ e → normalizedEntropy e P (2 ^ i.val) ≤ informationRatio e S := by
  let k := Finset.univ.sup fun i : Fin 8 => Fintype.card (A i)
  let f (i : Fin 8) (a : A i) : Fin k :=
    Fin.castLE (Finset.le_sup (f := fun i : Fin 8 => Fintype.card (A i)) (Finset.mem_univ i))
      (Fintype.equivFin (A i) a)
  have hf (i : Fin 8) : Function.Injective (f i) := fun a b h =>
    (Fintype.equivFin (A i)).injective (Fin.castLE_injective _ h)
  let P : ProbDist (Fin 8 → Fin k) := S.map fun x i => f i (x i)
  have hent (m : ℕ) : maskEntropy P m = subsetEntropy S (maskSubset 8 m) :=
    subsetEntropy_recode f hf S (maskSubset 8 m)
  have hbit (i : Fin 8) : maskEntropy P (2 ^ i.val) = subsetEntropy S {i} := by
    rw [hent, maskSubset_bit]
  refine ⟨k, P, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hbit]
    exact hS.secretPos
  · intro m _ hm hq
    rw [hent, hent, maskSubset_insert]
    refine hS.recovery _ (not_mem_maskSubset hm) ?_
    unfold qualified at hq
    rwa [maskSubset_insert] at hq
  · intro m _ hm hq
    rw [hent, hent, hbit, maskSubset_insert]
    refine hS.privacy _ (not_mem_maskSubset hm) fun h => hq ?_
    unfold qualified
    rwa [maskSubset_insert]
  · intro i hi
    unfold normalizedEntropy
    rw [hbit, hbit]
    exact Finset.le_sup' (fun i => subsetEntropy S {i} / subsetEntropy S {e})
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

/-- Manuscript Theorem 1. Every finite-valued perfect scheme on a two-triple Vámos port
has information ratio at least `54/47`, and at least `404/351`. -/
theorem theorem1_twoTriple (e : Fin 8) (he : 4 ≤ e.val) (S : ProbDist (∀ i, A i))
    (hS : PerfectScheme e S) :
    (54 / 47 : ℝ) ≤ informationRatio e S ∧ (404 / 351 : ℝ) ≤ informationRatio e S := by
  obtain ⟨_, P, hP, hcap⟩ := hS.exists_port
  exact portBounds_twoTriple e he P hP _ hcap

/-- Manuscript Theorem 2. Every finite-valued perfect scheme on a three-triple Vámos port
has information ratio at least `42/37`, and at least `67/59`. -/
theorem theorem2_threeTriple (e : Fin 8) (he : e.val < 4) (S : ProbDist (∀ i, A i))
    (hS : PerfectScheme e S) :
    (42 / 37 : ℝ) ≤ informationRatio e S ∧ (67 / 59 : ℝ) ≤ informationRatio e S := by
  obtain ⟨_, P, hP, hcap⟩ := hS.exists_port
  exact portBounds_threeTriple e he P hP _ hcap

/-- The optimal information ratio of the port at `e`, as an infimum over all finite
alphabets. Extended reals keep the infimum meaningful without an existence claim. -/
def optimalInformationRatio (e : Fin 8) : EReal :=
  ⨅ (B : Fin 8 → ℕ) (S : ProbDist (∀ i, Fin (B i))) (_ : PerfectScheme e S),
    ((informationRatio e S : ℝ) : EReal)

theorem optimalInformationRatio_twoTriple (e : Fin 8) (he : 4 ≤ e.val) :
    ((404 / 351 : ℝ) : EReal) ≤ optimalInformationRatio e ∧ (1.150997 : ℝ) < 404 / 351 :=
  ⟨le_iInf fun _ => le_iInf fun S => le_iInf fun hS =>
    EReal.coe_le_coe_iff.mpr (theorem1_twoTriple e he S hS).2, by norm_num⟩

theorem optimalInformationRatio_threeTriple (e : Fin 8) (he : e.val < 4) :
    ((67 / 59 : ℝ) : EReal) ≤ optimalInformationRatio e ∧ (1.135593 : ℝ) < 67 / 59 :=
  ⟨le_iInf fun _ => le_iInf fun S => le_iInf fun hS =>
    EReal.coe_le_coe_iff.mpr (theorem2_threeTriple e he S hS).2, by norm_num⟩

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
