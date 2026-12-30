import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Pack
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertConverse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}
namespace Code
variable (C : Code N) {k M t : ℕ}

theorem block_code {R ε : ℝ} (hm : ∀ i, Cert.size t R ≤ Fintype.card (C.A i) ^ k)
    (hb : C.b ^ k ≤ 2^t) (hp : k * C.probability ≤ ε) : Cert.CodeAt N R ε t := by
  let m := Cert.size t R
  have hpos : 0 < m := Cert.size_pos _ _
  letI : NeZero m := ⟨hpos.ne'⟩
  letI : NeZero (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)))) := ⟨hpos.ne'⟩
  obtain ⟨f,hf⟩ := C.batch_select k hm
  obtain ⟨e,he⟩ := C.edge_pack hb
  refine ⟨C.pack f e,C.unpack f e,C.pack_dead f e he,C.pack_causal f e,C.unpack_local f e,?_⟩
  let bad := fun x : Fin K → Fin m => ∃ v i, N.dem v i = true ∧
    C.unpack f e v i (fun w => C.pack f e x w v) x ≠ x i
  let B := univ.filter bad
  let L := fun x : Fin K → Fin m => C.batchLoss k (fun i => f i (x i))
  have hn (x) : 0 ≤ L x := sum_nonneg fun _ _ => C.loss_nonneg _
  have hl (x) (hx : x ∈ B) : (1 : ℝ) ≤ L x := by
    obtain ⟨v,i,hd,herr⟩ := (mem_filter.mp hx).2
    have hw : ∃ j, C.error (fun i => f i (x i) j) := by
      by_contra! h
      exact herr (C.unpack_correct f e x h v i hd)
    obtain ⟨j,hj⟩ := hw
    exact (show (1:ℝ) ≤ C.loss (fun i => f i (x i) j) by simp [loss,hj]).trans
      (single_le_sum (f:=fun l => C.loss (fun i => f i (x i) l))
        (fun _ _ => C.loss_nonneg _) (mem_univ j))
  change (B.card:ℝ) / ((m ^ K : ℕ) : ℝ) ≤ ε
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ((m ^ K : ℕ) : ℝ))]
  calc
    _ = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, L x := sum_le_sum hl
    _ ≤ ∑ x, L x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x)
    _ ≤ (Fintype.card (Fin K → Fin m) : ℝ) * (k * C.probability) := hf
    _ ≤ _ := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,mul_comm ε]
      exact mul_le_mul_of_nonneg_left hp (by positivity)

end Code
end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.Code.block_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
