import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseProduct
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedBinaryVolume
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedPass

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




open InfoTheory.PaperProofs.CssStabilizerGvBarriers

variable {m N : ℕ} {T : Type} [Fintype T] {p ε : ℝ} (G : Grid T p ε)

def noiseSet (m : ℕ) (t : T) := Fixed.ball (Fin m) Fixed.bit (G.radius t*m)
abbrev Noise (m N : ℕ) := ∀ a : Fin N × T, noiseSet G m a.2

lemma noise_nonempty (m : ℕ) (t : T) : Nonempty (noiseSet G m t) := by
  have h := (G.radius_mem t).1
  have he : (0 : BitVector m) ∈ noiseSet G m t := by
    simp [noiseSet,Fixed.ball,Fixed.cost,Fixed.bit,bitWt1]
    positivity
  exact ⟨⟨_,he⟩⟩

instance noiseInhabited (m : ℕ) (t : T) : Nonempty (noiseSet G m t) := noise_nonempty G m t

def perturb (x : Block m) (v : BitVector m) := Nested.showBits (Nested.readBits x + v)

lemma perturb_inj (x : Block m) : Function.Injective (perturb x) := by
  intro v w h
  have he := congrArg Nested.readBits h
  simp only [perturb,Nested.output_id,add_right_inj] at he
  exact he

lemma perturb_dist (x : Block m) (v : BitVector m) :
    (hammingDistVec x (perturb x v):ℝ) = Fixed.cost Fixed.bit v := by
  unfold hammingDistVec Fixed.cost
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have he : x i = perturb x v i ↔ v i = 0 := by
    change x i = Nested.bits (Nested.bits.symm (x i) + v i) ↔ _
    rw [← Nested.bits.symm_apply_eq,eq_comm,add_eq_left]
  simp [he,Fixed.bit,bitWt1]

lemma perturb_close (x : Block m) (t : T) (v : noiseSet G m t) :
    (hammingDistVec x (perturb x v.1):ℝ) ≤ G.radius t*m := by
  rw [perturb_dist]
  exact (Finset.mem_filter.mp v.2).2

def noiseLog (m : ℕ) (t : T) := log (Fintype.card (noiseSet G m t))

lemma noise_log (m N : ℕ) :
    log (Fintype.card (Noise G m N)) =
      ∑ a : Fin N × T, noiseLog G m a.2 := by
  rw [Fintype.card_pi,Nat.cast_prod,log_prod (fun _ _ => by positivity)]
  rfl

lemma noise_volume (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ t, m*log 2 - noiseLog G m t ≤ m*log 2*(G.pt t + ε) := by
  have := ln2
  rw [Filter.eventually_all]
  intro t
  obtain ⟨B,_,hb⟩ := Fixed.binary_volume (G.radius_mem t)
    (show 0 < log 2 * ε/2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max B (2/ε)))] with m hm
  obtain ⟨hl,h₁⟩ := max_le_iff.mp hm
  have hh : exp (m*(log 2*h (G.radius t)-log 2*ε/2))/2 ≤ ((noiseSet G m t).card:ℝ) := by
    simpa [noiseSet,mul_comm] using hb (Fin m) (by simpa using hl) _ le_rfl
  have hx := log_le_log (by positivity) hh
  rw [log_div (by positivity) (by norm_num),log_exp] at hx
  rw [noiseLog,Fintype.card_coe,← G.cap,c]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h₁) ln2.le]


open Lean in
run_cmd do
  for n in #[``noise_nonempty, ``perturb_inj, ``perturb_dist, ``perturb_close, ``noise_log, ``noise_volume] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
