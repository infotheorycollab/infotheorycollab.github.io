import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerRebuild
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
open InfoTheory.Bridge

lemma prod_map (P : ProbDist X) (Q : ProbDist Y) {U V : Type} [Fintype U] [Fintype V]
    (f : X → U) (g : Y → V) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  apply prob_ext
  rintro ⟨x,y⟩
  simp only [ProbDist.map, ProbDist.prod,Prod.map,Prod.mk.injEq,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : f a = x <;> by_cases e : g b = y <;> simp [h,e]

lemma TableLaw.prod {P : ProbDist X} {Q : ProbDist Y} (h : TableLaw P) (k : TableLaw Q) :
    TableLaw (P.prod Q) := by
  obtain ⟨A,_,_,f,rfl⟩ := h
  obtain ⟨B,_,_,g,rfl⟩ := k
  refine ⟨A × B,inferInstance,inferInstance,Prod.map f g,?_⟩
  rw [← prod_map]
  congr 1
  apply prob_ext
  intro x
  simp [ProbDist.prod,ProbDist.uniform,Fintype.card_prod,mul_comm]

def tables (D : System n) : Set (Space n) :=
  {h | h ∈ D.admissible ∧ ∃ k, ∃ P : ProbDist (Fin n → Fin k), TableLaw P ∧ h = subsetEntropyVec P}

lemma zero_table : (0 : Space n) ∈ tables D := by
  let f : Unit → Fin n → Fin 1 := fun _ _ => 0
  refine ⟨D.admissible_cone.zero,1,ProbDist.uniform.map f,⟨Unit,inferInstance,inferInstance,f,rfl⟩,?_⟩
  funext S
  rw [subsetEntropyVec,map_comp_eq]
  exact (Known.MapEntropy.entropy_map_eq_zero_of_const _ (fun a b => by cases a; cases b; rfl)).symm

lemma table_add {x y : Space n} (hx : x ∈ tables D) (hy : y ∈ tables D) :
    x+y ∈ tables D := by
  obtain ⟨ha,k,P,hP,rfl⟩ := hx
  obtain ⟨hb,l,Q,hQ,rfl⟩ := hy
  let e := Fintype.equivFin (Fin k × Fin l)
  let f (a : (Fin n → Fin k) × (Fin n → Fin l)) (i : Fin n) := e (a.1 i, a.2 i)
  refine ⟨D.admissible_cone.add ha hb,_,(P.prod Q).map f,(hP.prod hQ).map f,?_⟩
  funext S
  rw [Pi.add_apply,subsetEntropyVec,subsetEntropyVec,subsetEntropyVec,map_comp_eq]
  let r (a : Fin n → Fin k) (i : S) := a i.1
  let t (a : Fin n → Fin l) (i : S) := a i.1
  have he := Known.MapEntropy.entropy_map_eq_of_ker (P.prod Q)
    (f := Prod.map r t) (g := fun a (i : S) => f a i.1) (fun a b => by
      simp only [Prod.map, Prod.mk.injEq, funext_iff, f, Equiv.apply_eq_iff_eq, r, t]
      exact forall_and.symm)
  rw [show (fun x (i : S) => x i.val) ∘ f = (fun a (i : S) => f a i.1) from rfl,
    he,prod_map,shannonEntropy_prod]

lemma table_mul {x : Space n} (hx : x ∈ tables D) (m : ℕ) : (m:ℝ) • x ∈ tables D := by
  induction m with
  | zero => simpa using (zero_table (D:=D))
  | succ m ih => simpa [add_smul] using table_add ih hx

def rays (D : System n) : Set (Space n) :=
  {h | ∃ m : ℕ, 0 < m ∧ (m:ℝ) • h ∈ tables D}

lemma incl {x : Space n} (hx : x ∈ tables D) : x ∈ rays D :=
  ⟨1,one_pos,by simpa using hx⟩

lemma rays_add {x y : Space n} (hx : x ∈ rays D) (hy : y ∈ rays D) :
    x+y ∈ rays D := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  refine ⟨a*b,mul_pos ha hb,?_⟩
  rw [Nat.cast_mul,smul_add]
  exact table_add (by rw [mul_comm, mul_smul]; exact table_mul hx b)
    (by rw [mul_smul]; exact table_mul hy a)

lemma scale {x : Space n} (hx : x ∈ rays D) {r : ℝ} (hr : 0 ≤ r) :
    r • x ∈ closure (rays D) := by
  obtain ⟨m,hm,hx⟩ := hx
  have h := ((tendsto_nat_ceil_mul_div_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).smul (tendsto_const_nhds (x:=x))
  apply isClosed_closure.mem_of_tendsto h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  apply subset_closure
  refine ⟨j * m,mul_pos hj hm,?_⟩
  have hj' : (j:ℝ) ≠ 0 := by positivity
  change ((j*m:ℕ):ℝ) • ((↑⌈r * j⌉₊ / (j:ℝ)) • x) ∈ tables D
  rw [Nat.cast_mul,← mul_smul,show (j:ℝ) * m * (↑⌈r * j⌉₊ / (j:ℝ)) =
    ↑⌈r * j⌉₊ * (m:ℝ) by field_simp,mul_smul]
  exact table_mul hx _
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.prod_map, ``Samples.TableLaw.prod, ``Samples.tables, ``Samples.zero_table, ``Samples.table_add, ``Samples.table_mul, ``Samples.rays, ``Samples.incl, ``Samples.rays_add, ``Samples.scale] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
