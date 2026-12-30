import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.WeakQueries
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability
namespace Algorithm
variable {M : Type} [Primcodable M] {a : M → ℝ}

lemma right_value (m : M) (p q k : ℕ) :
    let y := right (m,p,q,k)
    (y.2.1+1:ℝ)/(y.2.2+1:ℝ) = (p:ℝ)/(q+1:ℝ) + 1/(k+1:ℝ) := by
  have h : 1 ≤ (q+1)*(k+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [right,Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sub_add_cancel]
  field_simp
  <;> ring

theorem weak_of_cuts (hl : Lower a) (hu : Upper a) : Weak a := by
  have hf : Computable (fun x : Query M => (x.1,x.2.1,x.2.2.1)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have hc (x : Query M) : (x.2.1:ℝ)/(x.2.2.1+1:ℝ) < a x.1 ∨
      a (right x).1 < ((right x).2.1+1:ℝ)/((right x).2.2+1:ℝ) := by
    rcases x with ⟨m,p,q,k⟩
    rw [right_value]
    rcases lt_or_ge ((p:ℝ)/(q+1:ℝ)) (a m) with h|h
    · exact .inl h
    exact .inr (h.trans_lt (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨f,hf',hv⟩ := race (re_preimage hl hf) (re_preimage hu prim_right.to_comp) hc
  refine ⟨f,hf',fun m p q k => ?_⟩
  obtain ⟨hy,hn⟩ := hv (m,p,q,k)
  constructor
  · intro h
    by_contra! hh
    have he := hn (by simpa using hh)
    rw [right_value] at he
    exact h.not_gt he
  · intro h
    by_contra! hh
    have he := hy (by simpa using hh)
    exact (h.trans (sub_le_self _ (by positivity))).not_gt he

theorem Weak.restrict {N : Type} [Primcodable N] (ha : Weak a)
    {f : N → M} (hf : Computable f) : Weak (a ∘ f) := by
  obtain ⟨u,hu,hv⟩ := ha
  exact ⟨fun x => u (f x.1,x.2),hu.comp ((hf.comp Computable.fst).pair Computable.snd),
    fun m => hv (f m)⟩

/-- On a rate-one promise the strict upper cut is semidecidable even
without any effective modulus for positive deficits. -/
theorem Weak.below_one (ha : Weak a) : REPred fun m => a m < 1 := by
  obtain ⟨u,hu,hv⟩ := ha
  let f (m : M) (k : ℕ) := !u (m,k,k,k)
  have hf : Computable₂ f :=
    Primrec.not.to_comp.comp (hu.comp (Computable.fst.pair
      (Computable.snd.pair (Computable.snd.pair Computable.snd))))
  refine re_iff_stage.mpr ⟨f,hf,fun m => ?_⟩
  have e (k : ℕ) : (k:ℝ)/(k+1:ℝ) = 1 - 1/(k+1:ℝ) := by field_simp;ring
  constructor
  · intro h
    obtain ⟨k,hk⟩ := exists_nat_gt (2/(1-a m))
    have h1 : 2/(k+1:ℝ) < 1-a m := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [h,(div_lt_iff₀ (sub_pos.mpr h)).mp hk]
    have h2 := (hv m k k k).2 (by rw [e,sub_sub,← add_div,one_add_one_eq_two];linarith only [h1])
    simp only [f]
    exact ⟨k,by simp [h2]⟩
  · rintro ⟨k,hk⟩
    by_contra! h
    have h2 := (hv m k k k).1 (by rw [e,sub_add_cancel];exact h)
    simp [f,h2] at hk

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.weak_of_cuts, ``Algorithm.Weak.restrict, ``Algorithm.Weak.below_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
