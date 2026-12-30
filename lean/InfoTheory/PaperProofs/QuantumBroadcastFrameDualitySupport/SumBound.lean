import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Regular
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Outer

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open Filter
open scoped Topology
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype Y]

variable (N : Channel X Y d)

def outputs : Set ℝ := {a | ∃ (A : Type) (inst : Fintype A)
  (p : ProbDist A) (x : Input A X), S p (second N x) = a}

lemma output_le {C : ℝ} (hc : C ∈ upperBounds (outputs N)) (p : ProbDist L)
    (h : EntropyLaws p) (xs : List (Input L X)) :
    S p (block (second N) xs) ≤ xs.length * C := by
  induction xs with
  | nil => simp [block,h.empty_zero]
  | cons x xs ih =>
    simp only [block,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*C) C]
    exact (h.subadd _ _).trans
      (add_le_add (hc (show S p (second N x) ∈ outputs N from ⟨L,_,p,x,rfl⟩)) ih)

/-- Conditional entropy of a classically tagged uniform product ensemble. -/
def tagLaw {X : Type} : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : Input (A × B) X → Wire (A × B)) (g : Input A X → Wire A)
    (xs : List (Input (A × B) X)),
    (∀ x b, (f x).pull (fun a => (a,b)) = g (fun a => x (a,b))) →
    cond ProbDist.uniform (block f xs) (label Prod.snd) =
      ∑ b, (ProbDist.uniform (α := B)).pmf b *
        S ProbDist.uniform (block g (xs.map fun x a => x (a,b)))

variable [nx : Nonempty X]
include nx

lemma conditional_le (h : RegularInputs N) (ht : tagLaw (X:=X))
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (xs : List (Input (A × B) X)) :
    cond ProbDist.uniform (block (first N) xs) (label Prod.snd) -
    cond ProbDist.uniform (block (second N) xs) (label Prod.snd) ≤ Γ N xs.length := by
  rw [ht A B (first N) (first N) xs (fun _ _ => rfl),
      ht A B (second N) (second N) xs (fun _ _ => rfl),← Finset.sum_sub_distrib]
  let p : ProbDist B := ProbDist.uniform
  calc
    _ ≤ ∑ b, p.pmf b * Γ N xs.length := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_csSup (bounded N h _)
        ⟨A,_,ProbDist.uniform,xs.map (fun (x : Input (A × B) X) (a : A) => x (a,b)),List.length_map _,rfl⟩) (p.nonneg b)
    _ = _ := by rw [← Finset.sum_mul,p.sum_one,one_mul]

lemma sum_code (hc : CodingLaws N) (h : RegularInputs N) (ht : tagLaw (X:=X))
    {C : ℝ} (hC : C ∈ upperBounds (outputs N)) {n : ℕ} {r : Rate} {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hn : 2 ≤ (n:ℝ)*ε)
    {xs : List (Input (Msg n r) X)} (cod : code N n r ε xs) :
    cut ε r.1 + cut ε r.2 ≤ C + regularized N := by
  obtain ⟨ha,hb⟩ := hc.fano n r ε xs he he' cod
  have h₁ := (cut_lower he he' hn _).trans ha
  have h₂ := (cut_lower he he' hn _).trans hb
  have h₃ := conditional_le N h ht xs
  have h₄ := output_le N hC (prior n r) (hc.entropy _ _) xs
  rw [cod.1] at h₃ h₄
  have hn' : 0 < n := by
    by_contra! hz
    have : n = 0 := by omega
    subst n; norm_num at hn
  have h₅ : Γ N n / n ≤ regularized N :=
    le_csSup (normalized_bdd N h) ⟨n,hn',rfl⟩
  have h₆ := (div_le_iff₀ (Nat.cast_pos.mpr hn')).mp h₅
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn' : (0:ℝ) < n)
  unfold info prior at h₂
  unfold prior at h₁ h₄
  linarith only [h₁,h₂,h₃,h₄,h₆]

theorem sum_capacity (hc : CodingLaws N) (h : RegularInputs N) (ht : tagLaw (X:=X))
    {C : ℝ} (hC : C ∈ upperBounds (outputs N)) :
    capacity N ⊆ {r : Rate | r.1+r.2 ≤ C + regularized N} := by
  apply closure_minimal _ (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  intro r hr
  apply le_of_tendsto ((clipped hr.1).add (clipped hr.2.1))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ε he he'
  obtain ⟨n,hn,xs,hxs⟩ := witness N hr he
  exact sum_code N hc h ht hC he he'.le hn hxs

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.sum_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
