import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassShell
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshSlack
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedVolume

/-! The single-level specialization uses identity inner maps up to a
bijection and genuine Hamming-ball lists for every local center. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set Pass Known

variable {F : Type} [Fintype F] {m N : ℕ} {t p r : ℝ}

def size (m : ℕ) (t : ℝ) := (hammingBall (0 : Bits m) ⌊t*m⌋₊).card

lemma size_pos (m : ℕ) (t : ℝ) : 0 < size m t := by
  unfold size
  apply Finset.card_pos.mpr
  exact ⟨0,by simp [hammingDistVec]⟩

lemma size_bound (m : ℕ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    c t*m*log 2 ≤ log ((2:ℕ)^m:ℕ) - log (size m t) := by
  have hs : log (size m t) ≤ m*binEntropy t := by
    simpa using log_le_log (Nat.cast_pos.mpr (size_pos m t)) (Nested.ball_upper ht (0 : Bits m))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,c,h]
  rw [sub_mul,sub_mul,one_mul,show binEntropy t / log 2 * m * log 2 = m * binEntropy t by
    field_simp [ln2.ne']]
  linarith

def ball (E : F ≃ Bits m) (t a : ℝ) (N : ℕ) : Hard (Fin N) F (Bits m) where
  lists _ y := (hammingBall y ⌊t*m⌋₊).map E.symm.toEmbedding
  ℓ := size m t
  g := ⌈a*N⌉₊
  pos := size_pos _ _
  size _ y := by rw [Finset.card_map,size,card_hammingBall,card_hammingBall]

lemma ball_hit (E : F ≃ Bits m) (a : ℝ) (x : F) (y : Bits m) (i : Fin N)
    (hh : (hammingDistVec (E x) y:ℝ) ≤ t*m) : x ∈ (ball E t a N).lists i y := by
  refine Finset.mem_map.mpr ⟨E x,mem_hammingBall.mpr ?_,E.symm_apply_apply x⟩
  rw [Bridge.hammingDistVec_comm]
  exact Nat.le_floor hh

theorem ball_cover (B : Plan p 0 1 r) (E : F ≃ Bits m) (hN : 0 < N) (hm : 0 < m)
    (X : Fin N → F) (y : Fin N → Bits m)
    (hd : (distance (fun _ => E) X y:ℝ) ≤ p*m*N) :
    ∃ j : Fin B.n, Hits (ball E (node B.w j.val) (B.a j) N).rule X y := by
  let d (i : Fin N) : ℝ := (hammingDistVec (E (X i)) (y i):ℝ)/m
  have hr : ∑ i, d i ≤ p*N := by
    unfold d
    rw [← Finset.sum_div,div_le_iff₀ (Nat.cast_pos.mpr hm)]
    unfold distance at hd
    rw [Nat.cast_sum] at hd
    exact hd.trans_eq (by ring)
  let S (j : Fin B.n) (i : Fin N) := (ball E (node B.w j.val) (B.a j) N).lists i (y i)
  obtain ⟨j,hj⟩ := cover X d (fun i => by unfold d;positivity) hN B.width S B.a
    (fun j i h => ball_hit E _ _ _ i ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mp h)) B.area hr
  exact ⟨j,((ball E (node B.w j.val) (B.a j) N).hits _ _).mpr hj⟩

open Lean in
run_cmd do
  for n in #[``size, ``size_pos, ``size_bound, ``ball, ``ball_hit,
      ``ball_cover] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
