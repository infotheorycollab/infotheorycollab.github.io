import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerError
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open CertRec Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
variable (g : Graph) (p q k : ℕ)
def stage (l : ℕ) := cloud (fun x => out (x,l)) (g,p,q,k)
def box := slice g ((p:ℝ)/(q+1:ℝ))

lemma zero_mem : (0 : Space (width g)) ∈ box g p q :=
  ⟨(D g).yyz_cone.zero,show (0:ℝ) ≤ _ by positivity⟩

lemma zero_present (hn : 0 < width g) (l : ℕ) : 0 ∈ stage g p q k l :=
  ⟨blank (width g),List.mem_cons_self,blank_zero hn⟩

lemma sound (hn : 0 < width g) (l : ℕ) :
    ∀ y ∈ stage g p q k l, ∃ x ∈ box g p q, dist x y ≤ 1/(k+1:ℝ) := by
  rintro _ ⟨z,hz,rfl⟩
  change z ∈ packet g p q k (readSeed l) at hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ⟨0,zero_mem g p q,by rw [blank_zero hn,dist_self]; positivity⟩
  split_ifs at hz with h
  · obtain rfl := List.mem_singleton.mp hz
    obtain ⟨ha,ht⟩ := (valid_iff g _ hn).mp h.1
    let v := value (width g) (readSeed l).1
    let b : ℝ := ((readSeed l).2:ℝ)/resolution p q k
    have he : v ∈ (D g).yyz := subset_generated _ ⟨value_entropic _ hn,ha⟩
    have hprof : Cutoff.normProfile v ∈ (D g).yyz := by
      rw [show Cutoff.normProfile v = (v univ)⁻¹ • v by ext; simp [Cutoff.normProfile,div_eq_inv_mul]]
      exact (D g).yyz_cone.scale (inv_nonneg.mpr ht.le) he
    refine ⟨b • Cutoff.normProfile v,⟨(D g).yyz_cone.scale (by unfold b; positivity) hprof,?_⟩,?_⟩
    · rw [Pi.smul_apply,smul_eq_mul,Cutoff.normProfile,div_self ht.ne',mul_one]
      exact fit_iff.mp h.2
    exact (estimate (b:=b) hn ht h.2 (by unfold b; rw [sub_self,abs_zero]; positivity)).trans
      (half_le_self (by positivity))
  simp at hz

lemma complete (hn : 0 < width g) :
    ∀ x ∈ box g p q, ∃ l, ∃ y ∈ stage g p q k l, dist x y ≤ 1/(k+1:ℝ) := by
  rintro x ⟨hx,hb⟩
  have hp := (D g).outer_poly ((D g).yyz_subset_outer hx)
  rcases (Known.polymatroid_nonneg hp univ).eq_or_lt with he|he
  · exact ⟨0,0,zero_present g p q k hn 0,by
      rw [polymatroid_zero_of_top_zero hp he.symm,dist_self]; positivity⟩
  obtain ⟨v,hv,hpos,hd⟩ := nearby hx he (show 0 < 1/(k+1:ℝ)/2 by positivity)
  obtain ⟨t,rfl⟩ := present hv hn
  have ht := (valid_iff g t hn).mpr ⟨hv.1,hpos⟩
  obtain ⟨j,_,hs,hj⟩ := Radial.mesh (resolution_pos p q k) (Set.mem_Icc.mpr ⟨he.le,hb⟩)
  have hf : fit p q k j := fit_iff.mpr hs.2
  let s : Seed := (t,j)
  refine ⟨Encodable.encode s,_,⟨emit (width g) (resolution p q k) j t,?_,rfl⟩,?_⟩
  · change _ ∈ packet g p q k (readSeed (Encodable.encode s))
    rw [readSeed,Encodable.encodek]
    simp [packet,s,ht,hf]
  have hv' : (x univ / value (width g) t univ) • value (width g) t =
      x univ • Cutoff.normProfile (value (width g) t) := by
    ext; simp [Cutoff.normProfile]; ring
  rw [hv'] at hd
  exact (dist_triangle _ _ _).trans ((add_le_add hd.le (estimate hn hpos hf hj)).trans_eq
    (add_halves _))
end Samples

theorem inner : Inner :=
  ⟨Samples.out,Samples.prim_out.to_comp,fun g hg p q k =>
    ⟨Samples.sound g p q k (Samples.width_pos g hg), Samples.complete g p q k (Samples.width_pos g hg)⟩⟩

open Lean in
run_cmd do
  for n in #[``Samples.stage, ``Samples.box, ``Samples.zero_mem, ``Samples.zero_present, ``Samples.sound, ``Samples.complete, ``inner] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
