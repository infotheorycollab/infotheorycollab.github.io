import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Rigidity
import InfoTheory.Bridge.ChannelCoding

/-! Conditional mutual information as an average on an explicit time-sharing law. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open Finset InfoTheory.Bridge
variable {A B C X Y Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y] [Fintype Z]

theorem dist_ext {P Q : ProbDist A} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

private theorem scaled_entropy (R : ProbDist A) (t : ℝ) (ht : 0 ≤ t) :
    ∑ a, negPLogP (t * R.pmf a) = t * shannonEntropy R + negPLogP t := by
  simp only [negPLogP_mul ht (R.nonneg _),sum_add_distrib,← mul_sum,← sum_mul,
    R.sum_one,one_mul,shannonEntropy]

theorem share_entropy (P : ProbDist (A × C)) (Q : ProbDist C) (R : C → ProbDist A)
    (h : ∀ a c, P.pmf (a,c) = Q.pmf c * (R c).pmf a) :
    shannonEntropy P = (∑ c, Q.pmf c * shannonEntropy (R c)) + shannonEntropy Q := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type_right, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by simp_rw [h]; exact scaled_entropy _ _ (Q.nonneg c)

theorem share_cmi (P : ProbDist (A × B × C)) (Q : ProbDist C) (R : C → ProbDist (A × B))
    (h : ∀ a b c, P.pmf (a,b,c) = Q.pmf c * (R c).pmf (a,b)) :
    condMutualInfo P = ∑ c, Q.pmf c * mutualInfo (R c) := by
  classical
  have ha := share_entropy (P.map fun t => (t.1,t.2.2)) Q (fun c => (R c).fst) (by
    intro a c
    simp [ProbDist.map,Fintype.sum_prod_type,ite_and,h,ProbDist.fst,mul_sum])
  have hb := share_entropy (P.map fun t => (t.2.1,t.2.2)) Q (fun c => (R c).snd) (by
    intro b c
    simp [ProbDist.map,Fintype.sum_prod_type,h,ProbDist.snd,mul_sum])
  have hc : P.map (fun t => t.2.2) = Q := by
    apply dist_ext
    intro c
    have g := (R c).sum_one
    rw [Fintype.sum_prod_type] at g
    simp [ProbDist.map,Fintype.sum_prod_type,h,← mul_sum,g]
  let e := (Equiv.prodAssoc A B C).symm
  have he := share_entropy (P.map e) Q R (by
    rintro ⟨a,b⟩ c
    simp [ProbDist.map,e,Fintype.sum_prod_type,ite_and,h])
  rw [shannonEntropy_map_equiv] at he
  unfold condMutualInfo
  dsimp only
  rw [ha,hb,hc,he]
  simp only [mutualInfo,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  ring

def pass (W : DMC X Y) (R : ProbDist (A × X)) : ProbDist (A × Y) where
  pmf t := ∑ x, R.pmf (t.1,x) * W.trans x t.2
  nonneg t := sum_nonneg fun x _ => mul_nonneg (R.nonneg _) (W.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have g := R.sum_one
    rw [Fintype.sum_prod_type] at g
    refine Eq.trans (sum_congr rfl fun a _ => ?_) g
    rw [sum_comm]
    simp [← mul_sum,W.sum_one]

def prefixScore (W : DMC X Y) (E : DMC X Z) (R : ProbDist (A × X)) :=
  mutualInfo (pass W R) - mutualInfo (pass E R)

def dummy (a : A) (R : ProbDist X) : ProbDist (A × X) := by
  classical
  exact ⟨fun t => if t.1 = a then R.pmf t.2 else 0,
    fun _ => by split <;> first | exact R.nonneg _ | exact le_rfl,
    by simp [Fintype.sum_prod_type_right,R.sum_one]⟩

theorem pass_dummy (W : DMC X Y) (a : A) (R : ProbDist X) :
    mutualInfo (pass W (dummy a R)) = 0 := by
  classical
  apply (mutualInfo_eq_zero_iff_indep _).mpr
  apply dist_ext
  rintro ⟨b,y⟩
  by_cases e : b = a
  · subst b
    simp [pass,dummy,ProbDist.fst,ProbDist.snd,ProbDist.prod]
    have g : ∑ z, ∑ x, R.pmf x * W.trans x z = 1 := by
      rw [sum_comm]
      simp [← mul_sum,W.sum_one,R.sum_one]
    rw [g,one_mul]
  simp [pass,dummy,ProbDist.fst,ProbDist.snd,ProbDist.prod,e]

def wrap (P : ProbDist (A × B)) : ProbDist ((Unit × A) × B) :=
  ⟨fun t => P.pmf (t.1.2,t.2), fun _ => P.nonneg _, by
    simp [Fintype.sum_prod_type]
    simpa [Fintype.sum_prod_type] using P.sum_one⟩

theorem wrap_info (P : ProbDist (A × B)) : mutualInfo (wrap P) = mutualInfo P := by
  simp [mutualInfo,shannonEntropy,ProbDist.fst,ProbDist.snd,wrap,Fintype.sum_prod_type]

def shareAux (a₀ : A) (b₀ : B) (Q : ProbDist Bool)
    (R : ProbDist (A × X)) (S : ProbDist (B × X)) : Aux X := by
  classical
  refine ⟨Bool,Unit,A,B,⟨fun t => Q.pmf t.1 * if t.1 then
    (if t.2.2.2.1 = b₀ then R.pmf (t.2.2.1,t.2.2.2.2) else 0)
    else (if t.2.2.1 = a₀ then S.pmf (t.2.2.2.1,t.2.2.2.2) else 0), ?_,?_⟩⟩
  · intro t
    apply mul_nonneg (Q.nonneg _)
    split_ifs <;> first | exact R.nonneg _ | exact S.nonneg _ | exact le_rfl
  have h := R.sum_one
  have g := S.sum_one
  rw [Fintype.sum_prod_type] at h g
  simpa [Fintype.sum_prod_type,Fintype.sum_bool,← mul_sum,h,g] using Q.sum_one

theorem share_feasible (a₀ : A) (b₀ : B) (Q : ProbDist Bool)
    (R : ProbDist (A × X)) (S : ProbDist (B × X)) : FeasibleOne (shareAux a₀ b₀ Q R S) := by
  classical
  intro q u
  change Bool at q
  cases q
  · left
    refine ⟨fun a => if a = a₀ then 1 else 0, ?_⟩
    intro x a b
    change A at a
    by_cases h : a = a₀ <;> simp [cloud,shareAux,col,h]; exact fun hn => (hn (mem_univ _)).elim
  right
  refine ⟨fun b => if b = b₀ then 1 else 0, ?_⟩
  intro x a b
  change B at b
  by_cases h : b = b₀ <;> simp [cloud,shareAux,row,h]; exact fun hn => (hn (mem_univ _)).elim

theorem share_left (W : DMC X Y) (a₀ : A) (b₀ : B) (Q : ProbDist Bool)
    (R : ProbDist (A × X)) (S : ProbDist (B × X)) :
    info₁ W (shareAux a₀ b₀ Q R S) = Q.pmf true * mutualInfo (pass W R) := by
  classical
  let L (q : Bool) := wrap (pass W (if q then R else dummy a₀ S.snd))
  simp only [info₁,shareAux]
  erw [share_cmi _ Q L]
  · simp [L,wrap_info,pass_dummy]
  rintro ⟨_,a⟩ y q
  change (ProbDist.map (fun t : (Bool × Unit × A × B × X) × Y =>
    ((t.1.2.1,t.1.2.2.1),t.2,t.1.1))
    (show ProbDist ((Bool × Unit × A × B × X) × Y) from (shareAux a₀ b₀ Q R S).joint W)).pmf
    (((),a),y,q) = _
  cases q <;> simp [Aux.joint,DMC.joint,ProbDist.map,Fintype.sum_prod_type,
    ite_and,shareAux,L,wrap,pass,dummy,ProbDist.snd,mul_sum,
    sum_mul,mul_assoc]
  split <;> first | rfl | exact sum_comm

theorem share_right (W : DMC X Y) (a₀ : A) (b₀ : B) (Q : ProbDist Bool)
    (R : ProbDist (A × X)) (S : ProbDist (B × X)) :
    info₂ W (shareAux a₀ b₀ Q R S) = Q.pmf false * mutualInfo (pass W S) := by
  classical
  let L (q : Bool) := wrap (pass W (if q then dummy b₀ R.snd else S))
  simp only [info₂,shareAux]
  erw [share_cmi _ Q L]
  · simp [L,wrap_info,pass_dummy]
  rintro ⟨_,b⟩ y q
  change (ProbDist.map (fun t : (Bool × Unit × A × B × X) × Y =>
    ((t.1.2.1,t.1.2.2.2.1),t.2,t.1.1))
    (show ProbDist ((Bool × Unit × A × B × X) × Y) from (shareAux a₀ b₀ Q R S).joint W)).pmf
    (((),b),y,q) = _
  cases q <;> simp [Aux.joint,DMC.joint,ProbDist.map,Fintype.sum_prod_type,
    ite_and,shareAux,L,wrap,pass,dummy,ProbDist.snd,mul_sum,
    sum_mul,mul_assoc]
  split <;> first | rfl | exact sum_comm
