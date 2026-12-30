import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Relaxation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.MultiterminalSourceCoding

variable {n m : ℕ}
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem map_prod_pair (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → D) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨c,d⟩
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type,
    Prod.map_apply, Prod.mk.injEq]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all

def appendSides (w : (Word n × Word n) × Word m × Word m) :
    Word (n+m) × Word (n+m) :=
  (Fin.append w.1.1 w.2.1, Fin.append w.1.2 w.2.2)

def appendTriples (w : TripleBlock n × TripleBlock m) : TripleBlock (n+m) :=
  (Fin.append w.1.1 w.2.1, appendSides (w.1.2,w.2.2))

theorem appendSides_injective : Function.Injective (@appendSides n m) := by
  rintro ⟨⟨x,y⟩,z,w⟩ ⟨⟨x',y'⟩,z',w'⟩ h
  have h₁ : Fin.appendEquiv n m (x,z) = Fin.appendEquiv n m (x',z') := congrArg Prod.fst h
  have h₂ : Fin.appendEquiv n m (y,w) = Fin.appendEquiv n m (y',w') := congrArg Prod.snd h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((Fin.appendEquiv n m).injective h₁)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((Fin.appendEquiv n m).injective h₂)
  rfl

theorem append_source (P : ProbDist (TripleBlock n)) (Q : ProbDist (TripleBlock m))
    (hp : P.fst = iidDist fair n) (hq : Q.fst = iidDist fair m) :
    ((P.prod Q).map appendTriples).fst = iidDist fair (n+m) := by
  have he : ((P.prod Q).map appendTriples).fst =
      (P.fst.prod Q.fst).map (Fin.appendEquiv n m) := by
    rw [← map_fst_eq_fst, ← map_fst_eq_fst P, ← map_fst_eq_fst Q, ← map_prod_pair,
      map_comp_eq, map_comp_eq]
    rfl
  rw [he, hp, hq]
  apply probDist_eq_of_pmf
  intro x
  obtain ⟨⟨a,b⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) n m).surjective x
  simp only [ProbDist.map, Equiv.apply_eq_iff_eq]
  rw [Finset.sum_ite_eq' _ _ _, ite_eq_left (Finset.mem_univ _)]
  simp [iidDist, ProbDist.prod, Fin.prod_univ_add]

theorem append_info (P : ProbDist (TripleBlock n)) (Q : ProbDist (TripleBlock m)) :
    mutualInfo ((P.prod Q).map appendTriples).snd = mutualInfo P.snd + mutualInfo Q.snd := by
  have he : ((P.prod Q).map appendTriples).snd = (P.snd.prod Q.snd).map appendSides := by
    rw [← map_snd_eq_snd, ← map_snd_eq_snd P, ← map_snd_eq_snd Q, ← map_prod_pair,
      map_comp_eq, map_comp_eq]
    rfl
  rw [he]
  generalize P.snd = U
  generalize Q.snd = V
  have h₁ : ((U.prod V).map appendSides).fst =
      (U.fst.prod V.fst).map (Fin.appendEquiv n m) := by
    rw [← map_fst_eq_fst, ← map_fst_eq_fst U, ← map_fst_eq_fst V, ← map_prod_pair,
      map_comp_eq, map_comp_eq]
    rfl
  have h₂ : ((U.prod V).map appendSides).snd =
      (U.snd.prod V.snd).map (Fin.appendEquiv n m) := by
    rw [← map_snd_eq_snd, ← map_snd_eq_snd U, ← map_snd_eq_snd V, ← map_prod_pair,
      map_comp_eq, map_comp_eq]
    rfl
  unfold mutualInfo
  rw [h₁, h₂, shannonEntropy_map_equiv, shannonEntropy_map_equiv,
    shannonEntropy_map_of_injective _ appendSides_injective]
  simp only [shannonEntropy_prod]
  ring

run_cmd do
  for result in [``map_prod_pair, ``appendSides, ``appendTriples, ``appendSides_injective,
      ``append_source, ``append_info] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
