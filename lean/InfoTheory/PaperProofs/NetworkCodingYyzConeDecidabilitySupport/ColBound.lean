import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColCap
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Deficit
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Capacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag
variable {h : Sites w → ℝ}

variable {r : ℝ} {D : ℕ} {g : Space n}
open InfoTheory.Problems.NetworkCodingCapacityDecidability

lemma scale_zero (k : ℝ) {A B} (he : extra h A B = 0) :
    extra (k • h) A B = 0 := by
  simp only [extra,Pi.smul_apply,smul_eq_mul,← mul_sub]
  exact mul_eq_zero_of_right k he

lemma normalized_cap (hp : IsPolymatroid _ h) (hf : (system (dag w)).positiveRank h r)
    (hD : 0 < D) (hd : ∀ l, (w l:ℝ) = D*weight g l) (l) :
    ((D:ℝ)⁻¹ • h) (received w l) ≤ weight g l := by
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ (by exact_mod_cast hD),← hd]
  exact store_bound w hp hf l

lemma readable (hh : h ∈ (system (dag w)).outer) (hf : (system (dag w)).positiveRank h r)
    (hD : 0 < D) (hd : ∀ l, (w l:ℝ) = D*weight g l) :
    (model w).Readable ((D:ℝ)⁻¹ • h) g := by
  have hp := (system (dag w)).outer_poly hh
  exact ⟨StrictLinearIipUndecidability.almostEntropic_smul hh.1 (by positivity),
    fun j => normalized_cap w hp hf hD hd (sig j),
    fun j => scale_zero w _ (encode w hp hh.2.2 j),
    fun p => scale_zero w _ (decode w hp hh.2.2 hf.1 p)⟩

theorem coloc_bound (hn : 2 ≤ n) (hw : ∀ l, 0 < w l) (hg : IsPolymatroid n g)
    (hD : 0 < D) (hd : ∀ l, (w l:ℝ) = D*weight g l)
    (hy : Dag.YYZ (dag w)) :
    dagAsympCapacity (dag w) ≤ 1 ∧ coneDist g ≤
      5*((n:ℝ)-1)*g univ*(1-dagAsympCapacity (dag w)) := by
  obtain ⟨p,hp,he,_⟩ := Dag.operational_maximum (nonlocal w hw) hy
  have hh := (system (dag w)).yyz_subset_outer hp.1
  have hh' := (system (dag w)).outer_poly hh
  have hf := hp.2.1
  have h1 := rate_le w hw hh' hh.2.1 hf
  rw [← he]
  refine ⟨h1,Signals.coloc_distance hn hg (readable w hh hf hD hd) h1 ?_ ?_
    (fun A => normalized_cap w hh' hf hD hd (src A)) ?_⟩
  · intro A
    have hm := mass w hh' hh.2.1 hf A
    rw [hd] at hm
    change _ ≤ (D:ℝ)⁻¹ * p.1 (sourcesOf w A)
    rw [le_inv_mul_iff₀ (by exact_mod_cast hD),← mul_assoc]
    exact hm
  · intro A B hne
    have hi := independence w hh' hh.2.1 hne
    change extra _ (sourcesOf w A) (sourcesOf w B) = ((D:ℝ)⁻¹ • p.1) (sourcesOf w A)
    unfold extra at hi ⊢
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub]
    rw [hi]
  · intro A
    exact scale_zero w _ (read_source w hh' hf.1 A (store w (src A)) (Ask.source A))

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.scale_zero, ``Gadget.Col.normalized_cap, ``Gadget.Col.readable, ``Gadget.Col.coloc_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
