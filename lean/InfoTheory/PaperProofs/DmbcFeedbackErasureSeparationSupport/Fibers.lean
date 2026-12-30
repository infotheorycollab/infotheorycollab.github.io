import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.FiniteEntropy
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Model

/-! Conditional entropy calculus based on equality of observation fibers. -/
namespace InfoTheory.PaperProofs.Dmbc
open scoped Classical
open InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
open Finset Bridge
noncomputable section

variable {Ω A B C D : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : ProbDist Ω)

lemma inhabited_of_law (P : ProbDist Ω) : Nonempty Ω := by
  by_contra! h
  have e := P.sum_one
  simp at e

lemma fiberH {f : Ω → A} {g : Ω → B}
    (h : ∀ x y, g x = g y → f x = f y) : H P f ≤ H P g := by
  classical
  obtain ⟨w⟩ := inhabited_of_law P
  have hf : Function.FactorsThrough f g := fun x y ↦ h x y
  exact H_le_of_fun P f g (Function.extend g f (fun _ ↦ f w)) fun x _ ↦
    (hf.extend_apply _ x).symm

lemma fiberEq {f : Ω → A} {g : Ω → B}
    (h : ∀ x y, f x = f y ↔ g x = g y) : H P f = H P g :=
  le_antisymm (fiberH P fun x y ↦ (h x y).mpr) (fiberH P fun x y ↦ (h x y).mp)

lemma drop {f : Ω → A} {g : Ω → B} {c : Ω → C}
    (h : ∀ x y, g x = g y → c x = c y) : Hc P f g ≤ Hc P f c := by
  classical
  obtain ⟨w⟩ := inhabited_of_law P
  have hf : Function.FactorsThrough c g := fun x y ↦ h x y
  exact Hc_drop P f g c (Function.extend g c (fun _ ↦ c w)) fun x _ ↦
    (hf.extend_apply _ x).symm

lemma swapCond {f : Ω → A} {g : Ω → B} {c : Ω → C} {d : Ω → D}
    (h : ∀ x y, c x = c y ↔ d x = d y)
    (e : ∀ x y, c x = c y → (f x = f y ↔ g x = g y)) :
    Hc P f c = Hc P g d := by
  rw [Hc_eq,Hc_eq,fiberEq P h]
  congr 1
  apply fiberEq
  intro x y
  simp only [Prod.mk.injEq,←h]
  exact and_congr_left (e x y)

variable {J : Type} [Fintype J] {V : J → Type} [∀ i, Fintype (V i)]

/-- Subadditivity for heterogeneous tuples, including singleton alphabets. -/
theorem condTuple (v : Ω → (∀ i, V i)) (g : Ω → B) :
    Hc P v g ≤ ∑ i, Hc P (fun x ↦ v x i) g := by
  classical
  let restrict (S : Finset J) (x : Ω) : (∀ i : ↥S, V i.val) := fun i ↦ v x i.val
  have aux (S : Finset J) : Hc P (restrict S) g ≤ ∑ i ∈ S, Hc P (fun x ↦ v x i) g := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty,Hc_eq,sub_nonpos]
      apply fiberH
      intro x y e
      exact Prod.ext (funext fun i ↦ False.elim (notMem_empty _ i.property)) e
    | @insert i S hi ih =>
      rw [sum_insert hi]
      let pair (x : Ω) := (v x i,restrict S x)
      have h : Hc P (restrict (insert i S)) g ≤ Hc P pair g := by
        rw [Hc_eq,Hc_eq]
        refine sub_le_sub (fiberH P ?_) le_rfl
        intro x y e
        obtain ⟨hpair,eg⟩ := Prod.mk.inj e
        obtain ⟨ei,es⟩ := Prod.mk.inj hpair
        refine Prod.ext (funext ?_) eg
        rintro ⟨j,hj⟩
        rcases mem_insert.mp hj with rfl|hj'
        · exact ei
        · exact congrFun es ⟨j,hj'⟩
      refine h.trans ?_
      unfold pair
      rw [Hc_chain]
      exact add_le_add (drop P fun x y e ↦ congrArg Prod.snd e) ih
  refine le_trans ?_ (aux univ)
  rw [Hc_eq,Hc_eq]
  refine sub_le_sub (fiberH P ?_) le_rfl
  intro x y e
  obtain ⟨h,eg⟩ := Prod.mk.inj e
  exact Prod.ext (funext fun i ↦ congrFun h ⟨i,mem_univ _⟩) eg

end
end InfoTheory.PaperProofs.Dmbc

namespace InfoTheory.PaperProofs.Dmbc
open InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
open Finset Bridge
open scoped Classical
noncomputable section
variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B] {n : ℕ}

theorem iid_entropy (P : ProbDist Ω) (n : ℕ) :
    shannonEntropy (iid P n) = n * shannonEntropy P := by
  change shannonEntropy (piProdDist (fun _ : Fin n ↦ P)) = _
  simpa [nsmul_eq_mul] using shannonEntropy_piProdDist n (fun _ ↦ P)

theorem iid_coord (P : ProbDist Ω) (t : Fin n) :
    (iid P n).map (fun z ↦ z t) = P := by
  apply Known.Operational.probDist_eq_of_pmf
  intro a
  have h := iidDist_sum_coord P (fun b ↦ if b = a then 1 else 0) t
  simpa [ProbDist.map, iidDist, iid, mul_ite] using h

theorem iid_map (P : ProbDist Ω) (f : Ω → A) (n : ℕ) :
    (iid P n).map (fun w i ↦ f (w i)) = iid (P.map f) n := by
  apply Known.Operational.probDist_eq_of_pmf
  intro b
  simp only [ProbDist.map,iid]
  rw [Fintype.prod_sum (fun i a ↦ if f a = b i then P.pmf a else 0)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : ∀ i, f (a i) = b i
  · rw [if_pos (funext h)]
    simp [h]
  · rw [if_neg (fun he ↦ h (congrFun he))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem iid_given (P : ProbDist Ω) (Q : ProbDist A) (f : Ω → B) (n : ℕ) :
    Hc (Q.prod (iid P n)) (fun w t ↦ f (w.2 t)) Prod.fst =
      n * shannonEntropy (P.map f) := by
  rw [Hc_eq,H_swap]
  unfold H
  rw [Known.Operational.map_fst_eq_fst,prod_fst']
  rw [map_prod' Q (iid P n) (fun a ↦ a) (fun w t ↦ f (w t)),
    map_identity,iid_map,shannonEntropy_prod,iid_entropy]
  ring

lemma H_word (P : ProbDist Ω) [Nonempty A] (v : Ω → Fin n → A) :
    H P v ≤ n * log2 (Fintype.card A) := by
  refine (H_pi_le P v).trans ?_
  simpa [H,nsmul_eq_mul] using (sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ ↦ shannonEntropy_le_log2_card (P.map (fun x ↦ v x i))))

end
end InfoTheory.PaperProofs.Dmbc
