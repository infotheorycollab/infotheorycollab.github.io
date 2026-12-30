import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RegionShape
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FitBlocks
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupRank
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open IC Filter Topology
namespace Region
variable {n : ℕ} (G : IndexCodingInstance n) {h : Space (n+1)}

theorem determined (C : (model G).Code) : C.rank univ = before C.rank univ := by
  unfold before
  rw [C.rank_eq,C.rank_eq]
  apply Known.MapEntropy.entropy_map_eq_of_ker
  intro x y
  rw [C.first,← all_labels,C.last]
  exact ⟨fun he => ⟨congrArg C.enc (funext (fun i => he i (mem_univ _))),he⟩,And.right⟩

theorem normalize (C : (model G).Code) {b : ℕ} (hb : 0 < b)
    (hx : ∀ i, bits (C.X i) = b) :
    (↑b:ℝ)⁻¹ • C.rank ∈ fixed G := by
  have h0 : (b:ℝ) ≠ 0 := by positivity
  have hs (i : Fin n) : before ((↑b:ℝ)⁻¹ • C.rank) {i} = 1 := by
    change (↑b:ℝ)⁻¹ * before C.rank {i} = 1
    rw [C.single,hx,inv_mul_cancel₀ h0]
  refine ⟨⟨(almost_cone _).scale (by positivity) C.almost,hs,?_,?_⟩,?_⟩
  · change (↑b:ℝ)⁻¹ * before C.rank univ = _
    rw [C.independent,mul_sum]
    exact (sum_congr rfl (fun i _ => hs i)).trans (by simp)
  · intro i
    have ha (A : Finset (Fin n)) :
        after ((↑b:ℝ)⁻¹ • C.rank) A = (↑b:ℝ)⁻¹ * after C.rank A := by
      simp only [after,contract_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
    rw [ha,ha]
    exact congrArg ((↑b:ℝ)⁻¹ * ·)
      (C.receiver (i,known G i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  change (↑b:ℝ)⁻¹ * C.rank univ = (↑b:ℝ)⁻¹ * before C.rank univ
  rw [determined G C]

theorem code_point {b M : ℕ} (hb : 0 < b) (hm : 0 < M)
    {f : TupleOf n b → Fin M} (hf : Separates G f) :
    ∃ h ∈ fixed G, costY h ≤ log2 M / b := by
  letI : NeZero M := ⟨hm.ne'⟩
  let C : (model G).Code := {
    X := fun _ => Word b
    B := Fin M
    enc := f
    valid := by
      intro p hp x y he hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact hf i x y he (fun j hj => hx j (mem_filter.mpr ⟨mem_univ _,hj⟩)) }
  refine ⟨_,normalize G C hb (by intro i; simp [C,bits,Word,log2_two_pow]),?_⟩
  change (↑b:ℝ)⁻¹ * C.rank {Fin.last n} ≤ _
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [bits,C] using C.broadcast) (by positivity)

end Region

open Lean in
run_cmd do
  for n in #[``Region.determined, ``Region.normalize, ``Region.code_point] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
