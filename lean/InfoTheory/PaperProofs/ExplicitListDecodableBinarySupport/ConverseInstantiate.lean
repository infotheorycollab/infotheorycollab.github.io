import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseFinite
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseNoise

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s m N q : ℕ} {T M : Type} [Fintype T] [Fintype M] [Nonempty M]
    {p ε : ℝ} (G : Grid T p ε) (X : M → ArrayRows s N q) (Z : M → Word N m)

def outputs (a : Fin N × T) (w : M × Noise G m N) :=
  perturb (Z w.1 a.1) (w.2 a).1

lemma experiment_ratio (hX : Function.Injective X)
    (W : M × Noise G m N → Finset (M × Noise G m N)) (a : Fin N × T) :
    av (fun w => exp (z (pair (fun w => X w.1) W) (outputs G Z a) w - noiseLog G m a.2)) ≤ 1 := by
  let B := fun w : M × Noise G m N => (noiseSet G m a.2).image (perturb (Z w.1 a.1))
  apply conditional_uniform_bound _ W _ B _ Fintype.card_pos
  · intro w
    rw [Fintype.card_coe]
    exact Finset.card_image_le
  · intro w
    exact Finset.mem_image.mpr ⟨_,(w.2 a).2,rfl⟩
  · intro x w h
    unfold B
    rw [hX h]

def experiment (hX : Function.Injective X)
    (hv : ∀ t, m*log 2 - noiseLog G m t ≤ m*log 2*(G.pt t+ε)) :
    Trial s m N q G (M × Noise G m N) where
  X w := X w.1
  Z w := Z w.1
  Y := outputs G Z
  l a := noiseLog G m a.2
  close _ _ _ := perturb_close _ _ _ _
  volume _ t := hv t
  ratio := experiment_ratio G X Z hX
  joint := by
    rw [← noise_log,noise_entropy X hX]
    intro x v u h
    funext a
    exact Subtype.ext (perturb_inj _ (congrFun h a))

theorem count_covered (P : Plan s m N q) (hX : Function.Injective X)
    (hv : ∀ t, m*log 2 - noiseLog G m t ≤ m*log 2*(G.pt t+ε))
    (he : 0 ≤ ε) {τ C k : ℝ} (ht : 0 < τ) (hc : 0 ≤ C)
    (hq : log q ≤ C*m) (hk : 0 < k)
    (hcov : ∀ w, covered P p (X w) (Z w)) :
    log (Fintype.card M) ≤ finiteCost P p ε C τ k (Fintype.card T) := by
  have h := finite_bound P (experiment G X Z hX hv) τ he ht hc hq hk (fun w => hcov w.1)
  exact (fst_entropy (U:=Noise G m N) X hX).symm.le.trans h


open Lean in
run_cmd do
  for n in #[``experiment_ratio, ``count_covered] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
