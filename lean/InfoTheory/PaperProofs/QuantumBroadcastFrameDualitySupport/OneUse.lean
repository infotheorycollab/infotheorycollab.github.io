import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Fiber
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Conclusions

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set Matrix Spectral Assignment Measured Increment
open scoped Classical Matrix
variable {I V L : Type} {d : ℕ} [Fintype I] [Fintype V] [Fintype L] [Nonempty V]
variable (N : Channel (I × V) I d)

def family : Family I V (Fin d) :=
  ⟨fun i v => (N.state (i,v)).mat,fun _ _ => (N.state _).posSemidef,
    fun _ _ => (N.state _).trace_one⟩

lemma one_score (hf : N.f = Prod.fst) (p : ProbDist L) (h : EntropyLaws p)
    (x : L → I × V) :
    score N p [x] =
      (negS ((family N).flat.state (ProbDist.map x p).pmf) -
        energy (ProbDist.fst (ProbDist.map x p)).pmf) / Real.log 2 := by
  rw [score,block,block,block,block,h.right,h.right]
  have he : first N x = (label Prod.fst).pull x := by
    unfold first
    rw [hf]
    rfl
  rw [he,entropy_push,show second N x = (second N id).pull x from rfl,entropy_push,
    label_entropy,entropy_wire]
  change -_ / _ - -negS ((family N).flat.state (ProbDist.map x p).pmf) / Real.log 2 = _
  ring

lemma one_id (hf : N.f = Prod.fst) (p : ProbDist (I × V)) (h : EntropyLaws p) :
    score N p [id] =
      (negS ((family N).flat.state p.pmf) - energy (ProbDist.fst p).pmf) / Real.log 2 := by
  have he : ProbDist.map id p = p := by
    have he' (q r : ProbDist (I × V)) (hp : q.pmf = r.pmf) : q=r := by
      cases q; cases r; congr
    apply he'
    funext x
    simp [ProbDist.map]
    refine (Finset.sum_eq_single_of_mem x (Finset.mem_univ _) ?_).trans (if_pos rfl)
    intro y _ hy
    exact if_neg hy
  rw [one_score N hf p h,he]

theorem one_use (hf : N.f = Prod.fst) (c : CodingLaws N) {r : ℝ}
    (hm : IsGreatest (family N).scores r) : IsGreatest (scores N 1) (r / Real.log 2) := by
  constructor
  · obtain ⟨p,hp,k,hk,rfl⟩ := hm.1
    let q : ProbDist (I × V) :=
      ⟨Family.joint p k,(Family.law hp hk).1,(Family.law hp hk).2⟩
    have he : (ProbDist.fst q).pmf = p := by
      funext i
      simp only [ProbDist.fst,q,Family.joint,← Finset.mul_sum,(hk i).2,mul_one]
    refine ⟨I × V,_,q,[id],rfl,?_⟩
    rw [one_id N hf q (c.entropy _ q),he]
  rintro _ ⟨A,inst,p,xs,hx,rfl⟩
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hx
  rw [one_score N hf p (c.entropy _ p)]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  let q := ProbDist.map x p
  have hq : (ProbDist.fst q).pmf ∈ stdSimplex ℝ I :=
    ⟨(ProbDist.fst q).nonneg,(ProbDist.fst q).sum_one⟩
  refine hm.2 ⟨_,hq,_,(posterior_law q).1,?_⟩
  rw [(posterior_law q).2]

theorem gamma_one [Nonempty I] (hf : N.f = Prod.fst) (c : CodingLaws N) :
    Γ N 1 = sSup (family N).achievable / Real.log 2 :=
  (one_use N hf c (family N).maximum_scores).csSup_eq

theorem gamma_gibbs [Nonempty I] (hf : N.f = Prod.fst) (c : CodingLaws N) :
    IsGreatest (Set.range fun q => ∑ i, Gibbs.pick (family N).z q i)
      ((2:ℝ) ^ Γ N 1) := by
  rw [gamma_one N hf c,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  exact (family N).gibbs

open Lean in
run_cmd do
  for n in #[``one_score, ``one_use, ``gamma_one, ``gamma_gibbs] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
