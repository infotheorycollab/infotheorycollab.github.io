import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Padding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT

/-- A positive twirled operator with a prescribed expectation and a cap on
the absolute partial-transpose eigenvalues. -/
def Block (n : ℕ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c v, Paired n c v ∧ (∀ i ≤ n, 0 ≤ c i) ∧ (∀ i ≤ n, |v i| ≤ L) ∧ expect n c = f

namespace Block
variable {n m : ℕ} {f g : ℝ → ℝ} {L M t : ℝ}

theorem nonneg (hf : Block n L f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ f p := by
  obtain ⟨c,v,h,hc,hv,rfl⟩ := hf
  have h1 := hp.1
  have h2 := sub_nonneg.mpr hp.2
  unfold expect
  refine Finset.sum_nonneg fun i hi => ?_
  have h3 := hc _ (Finset.mem_range_succ_iff.mp hi)
  positivity

theorem relax (hf : Block n L f) (hle : L ≤ M) : Block n M f := by
  obtain ⟨c,v,h,hc,hv,rfl⟩ := hf
  exact ⟨c,v,h,hc,fun i hi => (hv i hi).trans hle,rfl⟩

theorem times (hf : Block n L f) (hg : Block m M g) :
    Block (n+m) (L*M) (fun x => f x*g x) := by
  obtain ⟨c,v,h,hc,hv,rfl⟩ := hf
  obtain ⟨d,w,k,hd,hw,rfl⟩ := hg
  exact ⟨_,_,mix_paired h k,fun i _ => mix_pos hc hd i,fun _ hi => mix_norm hv hw hi,
    funext (mix_expect n m c d)⟩

theorem power (hf : Block n L f) (k : ℕ) :
    Block (k*n) (L^k) (fun x => f x^k) := by
  induction k with
  | zero =>
    simp only [zero_mul,pow_zero]
    exact ⟨_,_,identity_paired 0,fun _ _ => zero_le_one,fun _ _ => by simp,
      funext (identity_expect 0)⟩
  | succ k ih =>
    simpa only [Nat.succ_mul,pow_succ] using ih.times hf

theorem scale (hf : Block n L f) (ht : 0 ≤ t) :
    Block n (t*L) (fun x => t*f x) := by
  obtain ⟨c,v,h,hc,hv,rfl⟩ := hf
  refine ⟨_,_,scale_pair h t,fun i hi => mul_nonneg ht (hc _ hi),fun i hi => ?_,
    funext (scale_expect n c t)⟩
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hv _ hi) ht

theorem plus (hf : Block n L f) (hg : Block n M g) :
    Block n (L+M) (fun x => f x+g x) := by
  obtain ⟨c,v,h,hc,hv,rfl⟩ := hf
  obtain ⟨d,w,k,hd,hw,rfl⟩ := hg
  have he (c d : ℕ → ℝ) (x y : ℂ) :
      sector n (fun i => c i+d i) x y = sector n c x y + sector n d x y := by
    simp only [sector,Complex.ofReal_add,mul_add,add_mul,Finset.sum_add_distrib]
  refine ⟨fun i => c i+d i,fun i => v i+w i,?_,fun i hi => add_nonneg (hc _ hi) (hd _ hi),
    fun i hi => (abs_add_le _ _).trans (add_le_add (hv _ hi) (hw _ hi)),?_⟩
  · intro x y
    rw [he,he,h,k]
  funext x
  simp only [expect,mul_add,add_mul,Finset.sum_add_distrib]

end Block
end PPT

open Lean in
run_cmd do
  for n in #[``PPT.Block.nonneg, ``PPT.Block.relax, ``PPT.Block.times, ``PPT.Block.power, ``PPT.Block.scale, ``PPT.Block.plus] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
