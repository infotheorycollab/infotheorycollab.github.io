import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerRows
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open CertRec Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
open Dag
variable (g : Graph) (t : Cutoff.Table)

lemma width_pos (hg : Cert.Nonlocal (net g)) : 0 < width g := by
  obtain ⟨_,_,i,hi,_⟩ := (CertRec.nonlocal_iff g).mp hg
  exact (Nat.zero_lt_of_lt hi).trans_le (Nat.le_add_right _ _)

def productTest :=
  base (width g) t * (∏ i ∈ range (sources g), count (width g) t (single g i)) =
  count (width g) t (bitset (width g) (fun i => i < sources g)) *
    (∏ _ ∈ range (sources g), base (width g) t)

lemma log_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a = b ↔ Real.log a = Real.log b :=
  ⟨fun e => by rw [e], fun h => Nat.cast_injective (R:=ℝ) (Real.log_injOn_pos
    (Set.mem_Ioi.mpr (Nat.cast_pos.mpr ha)) (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hb)) h)⟩

lemma productTest_iff (hn : 0 < width g) :
    productTest g t ↔ (D g).independent (value (width g) t) := by
  have hp : 0 < base (width g) t := Cutoff.laws.posA _
  have hq : 0 < ∏ i ∈ range (sources g), count (width g) t (single g i) :=
    prod_pos fun _ _ => count_pos _ _
  have hr : 0 < ∏ _ ∈ range (sources g), base (width g) t := prod_pos fun _ _ => hp
  rw [productTest,log_iff (mul_pos hp hq) (mul_pos (count_pos _ _) hr),
    Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Nat.cast_ne_zero.mpr (count_pos _ _).ne') (by positivity),
    Nat.cast_prod,Nat.cast_prod,
    Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (count_pos _ _).ne'),
    Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr hp.ne'),src_eq]
  change _ ↔ value (width g) t (system (net g)).src =
    ∑ i ∈ (system (net g)).src, value (width g) t {i}
  rw [← src_sum]
  conv_rhs => rw [← mul_right_inj' (Cutoff.laws.pos (width g-1,t)).ne',mul_sum]
  simp_rw [count_log _ _ hn]
  rw [sum_sub_distrib]
  constructor <;> intro h <;> linarith only [h]

def edgeTest :=
  ∀ u < vertices g, ∀ v < vertices g, live g u v →
    count (width g) t (added g u (slot g u v)) = count (width g) t (observed g u)

lemma count_iff {n : ℕ} (hn : 0 < n) (S T : Finset (Fin n)) :
    count n t S = count n t T ↔ value n t S = value n t T := by
  rw [log_iff (count_pos _ _) (count_pos _ _)]
  conv_rhs => rw [← mul_right_inj' (Cutoff.laws.pos (n-1,t)).ne',count_log t S hn,count_log t T hn,
    sub_right_inj]

lemma edgeTest_iff (hn : 0 < width g) :
    edgeTest g t ↔ (D g).deterministic (value (width g) t) := by
  apply for_edges
  intro a
  rw [count_iff t hn,slot_eq]
  change _ ↔ value _ t (insert _ (inputs (net g) _)) = value _ t (inputs (net g) _)
  rw [inputs_edge,observed,local_eq]
  have he (u : Fin (vertices g)) (i : idx (net g)) :
      added g u.val i.val = insert i (view (net g) u) := by
    ext j
    rw [added,mem_bitset,sees_iff g u j,mem_insert,Fin.ext_iff]
  rw [he]

def valid := productTest g t ∧ edgeTest g t ∧
  Cutoff.laws.C (width g-1,t) < base (width g) t

lemma valid_iff (hn : 0 < width g) : valid g t ↔
    value (width g) t ∈ (D g).admissible ∧ 0 < value (width g) t univ := by
  have he (n : ℕ) (h : 0 < n) :
      Cutoff.laws.C (n-1,t) < base n t ↔ 0 < value n t univ := by
    cases n with
    | zero => omega
    | succ a => exact Cutoff.laws.accepted (a,t)
  rw [valid,productTest_iff g t hn,edgeTest_iff g t hn,he _ hn,← and_assoc]
  rfl
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.width_pos, ``Samples.productTest, ``Samples.log_iff, ``Samples.productTest_iff, ``Samples.edgeTest, ``Samples.count_iff, ``Samples.edgeTest_iff, ``Samples.valid, ``Samples.valid_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
