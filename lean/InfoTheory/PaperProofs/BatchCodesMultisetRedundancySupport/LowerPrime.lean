import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Coefficient
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerProjection
import Mathlib.Data.Finset.Powerset

open Finset Module Lean MvPolynomial
open scoped Classical
noncomputable section
namespace InfoTheory.PaperProofs.BatchLower
variable {F : Type*} [Field F] {I H : Type*} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] {k t p r d : ℕ} {E : Enc F I H}

abbrev Truncated (r p d : ℕ) := { e : Fin r → Fin p // ∑ i, (e i).val = d }

section
variable {A : Type*} (B : Fin r → MvPolynomial H F)
  (L : MvPolynomial H F →ₗ[F] (A → F))

def images (p d : ℕ) (e : Truncated r p d) := L (∏ i, (B i) ^ (e.val i).val)

lemma trunc_mem (kill : ∀ i Q, L ((B i)^p * Q) = 0) {J : Type*} [Fintype J]
    (hJ : Fintype.card J = d) (g : J → Fin r) :
    L (∏ j, B (g j)) ∈ Submodule.span F (Set.range (images B L p d)) := by
  let e (i : Fin r) := (univ.filter fun j => g j = i).card
  have he : ∑ i, e i = d := by
    simpa [e,hJ] using sum_fiberwise univ g (fun _ => (1 : ℕ))
  rw [← prod_fiberwise' univ g B]
  simp only [prod_const]
  change L (∏ i, B i ^ e i) ∈ _
  by_cases h : ∀ i, e i < p
  · exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨fun i => ⟨e i,h i⟩,he⟩,rfl⟩)
  · have h := not_forall.mp h
    obtain ⟨i,hnot⟩ := h
    have hi := le_of_not_gt hnot
    have hpow : B i ^ e i = B i ^ p * B i ^ (e i - p) := by
      rw [← pow_add,Nat.add_sub_of_le hi]
    rw [← mul_prod_erase _ _ (mem_univ i),hpow,mul_assoc,kill]
    exact Submodule.zero_mem _

lemma expanded_mem (kill : ∀ i Q, L ((B i)^p * Q) = 0) {J : Type*} [Fintype J]
    (hJ : Fintype.card J = d) (c : J → Fin r → F) :
    L (∏ j, ∑ i, C (c j i) * B i) ∈ Submodule.span F (Set.range (images B L p d)) := by
  rw [Fintype.prod_sum,map_sum]
  apply Submodule.sum_mem
  intro g _
  rw [prod_mul_distrib,← map_prod,← smul_eq_C_mul,map_smul]
  exact Submodule.smul_mem _ _ (trunc_mem B L kill hJ g)
end

def weight (E : Enc F I H) (T : Finset I) (h : H) := ∑ i ∈ T, E (Pi.single i 1) h

lemma dot_weight (a : H → F) (T : Finset I) :
    (∑ h, a h * weight E T h) = ∑ i ∈ T, generator E a i := by
  simp only [weight,mul_sum,generator_apply]
  rw [sum_comm]
  simp [mul_comm]

abbrev Targets (I : Type*) [Fintype I] (t : ℕ) := ↥(powersetCard t (univ : Finset I))

def test (E : Enc F I H) (p t : ℕ) : MvPolynomial H F →ₗ[F] (Targets I t → F) :=
  LinearMap.pi fun T => project p (weight E T.val)

variable [Fact p.Prime] [CharP F p]

lemma kill_ker (y : ↥(LinearMap.ker (generator E))) (Q : MvPolynomial H F) :
    test E p t (form y.val ^ p * Q) = 0 := by
  funext T
  have hp : p.Prime := Fact.out
  simp [test,form_pow,dot_weight,LinearMap.mem_ker.mp y.property,zero_pow hp.ne_zero]

lemma recover_p (b : Batch E k) (S : Finset I) (hs : (p+1) * S.card ≤ k) (i₀ : I) :
    ∃ a : (↥S × Option (Fin p)) → H → F,
      (∀ q, generator E (a q) = Pi.single q.1.val 1) ∧
      ∀ q r, q ≠ r → ∀ h, a q h ≠ 0 → a r h = 0 := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S × Option (Fin p)) ≤ Fintype.card (Fin k) by
      simpa [mul_comm] using hs)
  let q := Function.extend j (fun v => v.1.val) (fun _ => i₀)
  obtain ⟨R,hd,hr⟩ := b q
  choose a ha he using fun v => linearize (hr (j v))
  refine ⟨a, fun v => ?_, ?_⟩
  · rw [he, show q (j v) = v.1.val from j.injective.extend_apply _ _ _]
  · intro u v huv h hu
    exact ha v h (disjoint_left.mp (hd _ _ (j.injective.ne huv))
      (by by_contra hh; exact hu (ha u h hh)))

lemma isolate_p (b : Batch E k) (S : Targets I t) (hk : (p+1)*t ≤ k) (i₀ : I) :
    ∃ v : (↥S.val × Fin p) → ↥(LinearMap.ker (generator E)),
      test E p t (∏ j, form (v j).val) = Pi.single S 1 := by
  have hs := (mem_powersetCard.mp S.property).2
  obtain ⟨a,ha,hd⟩ := recover_p b S.val (by rwa [hs]) i₀
  let u (j : ↥S.val × Fin p) := a (j.1,none)
  let z (j : ↥S.val × Fin p) := a (j.1,some j.2)
  let v (j : ↥S.val × Fin p) : ↥(LinearMap.ker (generator E)) :=
    ⟨u j - z j, LinearMap.mem_ker.mpr (by simp [u,z,ha])⟩
  refine ⟨v, ?_⟩
  funext T
  have hp : p.Prime := Fact.out
  change project p (weight E T.val) (∏ j, form (u j - z j)) = _
  have h1 : ∀ i j h, z i h ≠ 0 → u j h = 0 :=
    fun i j => hd (i.1,some i.2) (j.1,none) (by simp)
  have h2 : ∀ i j, i ≠ j → ∀ h, z i h ≠ 0 → z j h = 0 := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    exact hd (i,some x) (j,some y) (by simpa using h)
  rw [discard hp.one_lt _ _ _ h1 h2,Fintype.prod_prod_type]
  simp only [u,prod_const,card_univ,Fintype.card_fin]
  rw [form_pow_prod]
  simp only [dot_weight,ha,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq]
  by_cases h : S = T
  · subst T
    simp
  · obtain ⟨i,hi,hni⟩ := Set.not_subset.mp (show ¬(↑S.val : Set I) ⊆ ↑T.val by
      intro hst
      exact h (Subtype.ext (eq_of_subset_of_card_le hst (by
        rw [hs,(mem_powersetCard.mp T.property).2]))))
    rw [prod_eq_zero (mem_univ (⟨i,hi⟩ : ↥S.val))]
    · simp [h,Ne.symm h]
    · simp [show i ∉ T.val from hni,zero_pow hp.ne_zero]

def linearForm (E : Enc F I H) :
    ↥(LinearMap.ker (generator E)) →ₗ[F] MvPolynomial H F where
  toFun v := form v.val
  map_add' := by intros; simp [form,add_mul,sum_add_distrib]
  map_smul' := by intros; simp [form,smul_eq_C_mul,mul_sum,mul_assoc]

theorem prime_bound [Nonempty I] (b : Batch E k) (ht : 1 ≤ t) (hk : (p+1)*t ≤ k) :
    (Fintype.card I).choose t ≤
      ((∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℕ) ^ i)^
        (Fintype.card H - Fintype.card I)).coeff (p*t) := by
  let r := Fintype.card H - Fintype.card I
  let Y := Module.finBasisOfFinrankEq F _ (dimensions b (by
    have : t ≤ (p+1)*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ p+1 by omega)
    omega)).2
  let B (i : Fin r) := linearForm E (Y i)
  let D := images B (test E p t) p (p*t)
  let W := Submodule.span F (Set.range D)
  have hSingle (S : Targets I t) : Pi.single S 1 ∈ W := by
    obtain ⟨v,hv⟩ := isolate_p b S hk (Classical.arbitrary I)
    have hJ : Fintype.card (↥S.val × Fin p) = p*t := by
      simp [(mem_powersetCard.mp S.property).2,mul_comm]
    have hmem := expanded_mem B (test E p t) (p := p) (fun i => kill_ker (Y i)) hJ
      (fun j i => Y.repr (v j) i)
    have he (j : ↥S.val × Fin p) :
        (∑ i, C (Y.repr (v j) i) * B i) = form (v j).val := by
      have h := congrArg (linearForm E) (Y.sum_repr (v j))
      rw [map_sum] at h
      simp only [map_smul,smul_eq_C_mul] at h
      exact h
    rw [← hv, ← show (∏ j, ∑ i, C (Y.repr (v j) i) * B i) = ∏ j, form (v j).val from
      prod_congr rfl (fun j _ => he j)]
    exact hmem
  have htop : W = ⊤ := by
    apply top_unique
    intro x _
    rw [← univ_sum_single x]
    apply Submodule.sum_mem
    intro i _
    simpa [← Pi.single_smul] using W.smul_mem (x i) (hSingle i)
  have hdim : finrank F W ≤ Fintype.card (Truncated r p (p*t)) :=
    finrank_range_le_card (R := F) D
  rw [htop,finrank_top,finrank_pi,Fintype.card_coe,card_powersetCard,card_univ] at hdim
  rw [← BatchCodesMultisetRedundancy.coefficient]
  exact hdim

/-- Constancy on fibers is equivalent to arbitrary local decoding. -/
theorem reads_iff_decoder (R : Finset H) (i : I) :
    Reads E R i ↔ ∃ g : (↥R → F) → F, ∀ x, g (fun h => E x h.val) = x i := by
  let restrict (x : I → F) (h : ↥R) := E x h.val
  let coord (x : I → F) := x i
  constructor
  · intro hr
    have hf : Function.FactorsThrough coord restrict := by
      intro x y he
      exact hr x y fun j hj => congrFun he ⟨j,hj⟩
    exact ⟨Function.extend restrict coord (fun _ => 0),hf.extend_apply _⟩
  · rintro ⟨g,hg⟩ x y he
    rw [← hg x, ← hg y]
    exact congrArg g (funext fun j => he j.val j.property)

run_cmd do
  for result in [``trunc_mem, ``expanded_mem, ``dot_weight, ``kill_ker, ``recover_p,
      ``isolate_p, ``linearForm, ``prime_bound, ``reads_iff_decoder] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchLower
