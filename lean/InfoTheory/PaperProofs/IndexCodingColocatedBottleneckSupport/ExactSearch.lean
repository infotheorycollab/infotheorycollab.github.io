import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactTable
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FiniteRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open InfoTheory.PaperProofs.StrictLinearIipUndecidability

theorem table_complete {g : Graph} (ht : 0 < t) (hM : 0 < M) (hx : Exact (net g) t M) :
    ∃ w, exactTable (g,w) ∧ block (g,w) = t ∧ alphabet (g,w) = M := by
  cases t with
  | zero => omega
  | succ t =>
    cases M with
    | zero => omega
    | succ M =>
      obtain ⟨F,hf,hs⟩ := (exact_iff hM).mp hx
      let e : Fin ((M+1)^sources g) ≃ Msg (sources g) (M+1) :=
        Fintype.equivOfCardEq (by simp [Msg])
      let a := List.ofFn (fun i => List.ofFn (fun k => (e i k).val))
      let b := List.ofFn (fun i => List.ofFn (fun u => List.ofFn (fun v => (F (e i) u v).val)))
      let w : Table := (t,M,a,b)
      have h : Interprets (g,w) e F := by
        constructor
        · intro i k
          change Fin ((M+1)^sources g) at i
          change Fin (sources g) at k
          change (a.getD i.val []).getD k.val 0 % (M+1) = (e i k).val
          unfold a
          rw [get_ofFn,get_ofFn,Nat.mod_eq_of_lt (e i k).isLt]
        intro i u v
        change Fin ((M+1)^sources g) at i
        change Fin (vertices g) at u v
        change ((b.getD i.val []).getD u.val []).getD v.val 0 % 2^(t+1) = (F (e i) u v).val
        unfold b
        rw [get_ofFn,get_ofFn,get_ofFn,Nat.mod_eq_of_lt (F (e i) u v).isLt]
      exact ⟨w,⟨h.distinct,h.valid_iff.mpr hf,(table_decodes h).mpr hs⟩,rfl,rfl⟩

theorem integer_rate {p q : ℕ} (hq : 0 < q) (ht : 0 < t) (hM : 0 < M) :
    (p:ℝ)/q < log2 M/t ↔ 2^(p*t) < M^q := by
  have hx : 0 < (2:ℝ)^(p*t) := by positivity
  have hy : 0 < (M:ℝ)^q := by positivity
  have h : log2 ((2:ℝ)^(p*t)) < log2 ((M:ℝ)^q) ↔ (2:ℝ)^(p*t) < (M:ℝ)^q :=
    ⟨fun hl => lt_of_not_ge fun hn => hl.not_ge
      (InfoTheory.Known.Certificates.IndexCodingSingleLetter.log2_le_log2 hy hn),bits_strict hx⟩
  rw [InfoTheory.Known.Certificates.IndexCodingSingleLetter.log2_two_pow,
    Nat.cast_mul,bits_power] at h
  rw [div_lt_div_iff₀ (by positivity : (0:ℝ)<q) (by positivity : (0:ℝ)<t),
    mul_comm (log2 M),h]
  norm_cast

def goodExact (g : Graph) (p q : ℕ) (w : Table) :=
  exactTable (g,w) ∧ 2^(p*block (g,w)) < alphabet (g,w)^q

theorem search_iff {g : Graph} {p q : ℕ} (hg : NonlocalDemand (net g)) (hq : 0 < q) :
    (∃ w, goodExact g p q w) ↔ (p:ℝ)/q < dagZeroErrorCapacity (net g) := by
  constructor
  · rintro ⟨w,hx,h⟩
    have ht : 0 < block (g,w) := Nat.succ_pos _
    have hM : 0 < alphabet (g,w) := Nat.succ_pos _
    exact ((integer_rate hq ht hM).mpr h).trans_le
      (finite_rate_le hg ⟨_,_,ht,hM,table_sound hx,rfl⟩)
  intro h
  obtain ⟨_,⟨t,M,ht,hM,hx,rfl⟩,hr⟩ := rate_witness h
  obtain ⟨w,hw,hb,ha⟩ := table_complete ht hM hx
  exact ⟨w,hw,by rw [hb,ha]; exact (integer_rate hq ht hM).mp hr⟩

open Lean in
run_cmd do
  for n in #[``table_complete, ``integer_rate, ``goodExact, ``search_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
