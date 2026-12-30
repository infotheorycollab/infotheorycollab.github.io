import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseResidual

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {p ε : ℝ} {T : Type} [Fintype T]

/-- Only the joint noise surprise, marginal radii and list-volume bound
are used from the common noise experiment. -/
structure Trial (s m N q : ℕ) (G : Grid T p ε) (Ω : Type) [Fintype Ω] where
  X : Ω → ArrayRows s N q
  Z : Ω → Word N m
  Y : (Fin N × T) → Ω → Block m
  l : Fin N × T → ℝ
  close : ∀ i t w, (hammingDistVec (Z w i) (Y (i,t) w):ℝ) ≤ G.radius t*m
  volume : ∀ i t, m*log 2 - l (i,t) ≤ m*log 2*(G.pt t + ε)
  joint : (∑ a, l a) ≤ av (z X (fun w a => Y a w))
  ratio : ∀ (W : Ω → Finset Ω) a, av (fun w => exp (z (pair X W) (Y a) w - l a)) ≤ 1

section

variable {s N q m : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {G : Grid T p ε} (P : Plan s m N q) (E : Trial s m N q G Ω)
    (W : Ω → Finset Ω) (τ : ℝ)


def threshold (j : Fin s) := log (P.ell j)+τ*m

def rare (j : Fin s) (i : Fin N) (w : Ω) (t : T) :=
  threshold P τ j < after E.X W (E.Y (i,t)) j i w

def marker (j : Fin s) (i : Fin N) (w : Ω) := mark G (rare P E W τ j i w)

def reward (j : Fin s) (i : Fin N) (w : Ω) :=
  surprise E.X W j i w * G.value (marker P E W τ j i w)

def remainder (i : Fin N) (w : Ω) :=
  ∑ t, residual E.X W (E.Y (i,t)) i (E.l (i,t)) w

lemma threshold_pos (ht : 0 ≤ τ) (j : Fin s) : 0 ≤ threshold P τ j :=
  add_nonneg (log_nonneg (by exact_mod_cast P.hell j)) (mul_nonneg ht (Nat.cast_nonneg _))

lemma remainder_pos (i : Fin N) (w : Ω) : 0 ≤ remainder E W i w :=
  Finset.sum_nonneg (fun _ _ => residual_pos _ _ _ _ _ _)

lemma remainder_bound :
    ∑ i, av (remainder E W i) ≤ av (z trivObs W) + N*(Fintype.card T:ℝ)*(2+s*2) := by
  have h := residual_av E.X W E.Y Prod.fst E.l E.joint (E.ratio W)
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  unfold remainder
  simp_rw [av_sum]
  exact h

lemma block_reward (he : 0 ≤ ε) (ht : 0 ≤ τ) (i : Fin N) (w : Ω) :
    ∑ j, reward P E W τ j i w ≤ m*log 2*(depth p s+2*ε) +
      (∑ j, threshold P τ j) + remainder E W i w := by
  have := ln2
  let B := (∑ j, threshold P τ j) + remainder E W i w + m*log 2*ε
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (Finset.sum_nonneg fun j _ => threshold_pos P τ ht j) (remainder_pos E W _ _))
    (by positivity)
  let a := fun j => surprise E.X W j i w
  have hc (t : T) (S : Finset (Fin s)) (hs : ∀ j ∈ S, ¬ rare P E W τ j i w t) :
      ∑ j ∈ S, a j ≤ m*log 2*G.pt t+B := by
    have h := block_charge E.X W (E.Y (i,t)) i (E.l (i,t)) w (threshold P τ)
      (threshold_pos P τ ht) S (fun j hj => le_of_not_gt (hs j hj))
    have hh : residual E.X W (E.Y (i,t)) i (E.l (i,t)) w ≤ remainder E W i w :=
      Finset.single_le_sum (f:=fun r => residual E.X W (E.Y (i,r)) i (E.l (i,r)) w)
        (fun r _ => residual_pos _ _ _ _ _ _) (Finset.mem_univ t)
    unfold B a
    linarith [E.volume i t]
  have h := staircase G a (fun j => rare P E W τ j i w) (by positivity)
    hB he hc
  rw [Fintype.card_fin] at h
  unfold B a at h
  unfold reward marker
  linarith

end

open Lean in
run_cmd do
  for n in #[``threshold_pos, ``remainder_pos, ``remainder_bound, ``block_reward] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
