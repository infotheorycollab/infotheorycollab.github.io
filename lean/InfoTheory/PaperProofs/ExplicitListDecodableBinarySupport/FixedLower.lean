import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedMean
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedBall

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {X : Type} [Fintype X] [Nonempty X]

/-- Finite-alphabet tilted lower bound with a single cutoff for all index sets. -/
lemma tilted_lower (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hz : ∃ x, w x = 0)
    {p δ H : ℝ} (hp : 0 < p) (hd : 0 < δ)
    (hH : ∀ θ : ℝ, 0 ≤ θ → H ≤ log (Z w θ) + θ*p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (I : Type) [Fintype I], B ≤ (Fintype.card I : ℝ) →
      ∀ t : ℝ, (Fintype.card I : ℝ)*p ≤ t →
      exp ((Fintype.card I : ℝ)*(H-δ))/2 ≤ ((ball I w t).card : ℝ) := by
  obtain ⟨θ,u,ht,hu,hb,he⟩ := mean_slack w hw hz hp hd
  refine ⟨max 1 (2*bound w θ/u^2),lt_max_of_lt_left zero_lt_one,?_⟩
  intro I fi h t htp
  obtain ⟨hn,hk⟩ := max_le_iff.mp h
  have hv := volume_bound w ht hu (zero_lt_one.trans_le hn)
    ((div_le_iff₀ (by positivity : 0 < u^2)).mp hk)
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans htp)
  refine le_trans ?_ hv
  gcongr
  nlinarith [hH θ ht]

variable {m : ℕ}

def weight (A : BitSubspace m) (x : A) : ℝ := bitWeight x.1

lemma Z_enum (A : BitSubspace m) (θ : ℝ) :
    Z (weight A) θ = binWeightEnum A (tilt θ) := by
  unfold Z weight binWeightEnum tilt
  exact Finset.sum_congr rfl (fun x _ => by rw [mul_comm,exp_nat_mul])

lemma log_obj (A : BitSubspace m) (hm : 0 < m) (p θ : ℝ) :
    log (Fintype.card A) - m*log 2*objective A p θ =
    log (Z (weight A) θ) + θ*(p*m) := by
  rw [objective,log_partition,card_space,log_pow,Z_enum]
  have := ln2
  field_simp
  ring

lemma zero_lower (A : BitSubspace m) (hm : 0 < m) {p δ : ℝ} (hp : 0 < p) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      exp (N * (log (Fintype.card A) - m*log 2*capacity A p - δ))/2 ≤
        ((ball (Fin N) (weight A) (N*(p*m))).card : ℝ) := by
  have hH (θ : ℝ) (ht : 0 ≤ θ) :
      log (Fintype.card A) - m*log 2*capacity A p ≤ log (Z (weight A) θ) + θ*(p*m) := by
    rw [← log_obj A hm]
    have := ln2
    gcongr
    exact obj_le A hp.le ht
  obtain ⟨B,_,hB⟩ := tilted_lower (weight A) (fun a => Nat.cast_nonneg _)
    ⟨0,by simp [weight,bitWeight_zero]⟩ (by positivity : 0 < p*m) hd hH
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with N hN
  simpa using hB (Fin N) (by simpa using hN) _ le_rfl


open Lean in
run_cmd do
  for n in #[``tilted_lower, ``Z_enum, ``log_obj, ``zero_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
