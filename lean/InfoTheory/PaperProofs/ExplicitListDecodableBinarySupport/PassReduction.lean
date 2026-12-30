import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshBalls

/-! Conditional list recovery on arbitrary, possibly nonuniform meshes.
Completeness only needs the genuine Hamming ball at each coordinate. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset Known
open scoped Classical

variable {p r : ℝ} {D m N H : ℕ} {C : Type}

def width (t : ℕ → ℝ) (i : ℕ) := t (i+1)-t i

lemma layer_bound (t : ℕ → ℝ) (hz : t 0 = 0) (ht : ∀ i < D, t i ≤ t (i+1))
    (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ range D, if t (i+1) < x then width t i else 0) ≤ x := by
  induction D with
  | zero => simpa using hx
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : t (n+1) < x
    · rw [if_pos h]
      have hi : (∑ i ∈ range n, if t (i+1) < x then width t i else 0) ≤
          ∑ i ∈ range n, width t i := by
        refine sum_le_sum fun i hi => ?_
        split
        · exact le_rfl
        · exact sub_nonneg.mpr (ht i (by have := mem_range.mp hi;omega))
      unfold width at *
      rw [sum_range_sub,hz] at hi
      linarith
    · rw [if_neg h,add_zero];exact ih fun i hi => ht i (by omega)

theorem nonuniform (t : ℕ → ℝ) (hz : t 0 = 0) (ht : ∀ i < D, t i ≤ t (i+1))
    (a : Fin D → ℝ) (hp : p < ∑ j : Fin D, width t j.val*(1-a j))
    (hn : 0 < N) (hm : 0 < m) (X y : Fin N → Bits m)
    (hd : (distance (fun _ => id) X y:ℝ) ≤ p*m*N) :
    ∃ j : Fin D, ⌈a j*N⌉₊ ≤ agree X (fun i => hammingBall (y i) ⌊t (j.val+1)*m⌋₊) := by
  let d (i : Fin N) := (hammingDistVec (X i) (y i):ℝ)/m
  have hr : ∑ i, d i ≤ p*N := by
    unfold d
    rw [← sum_div,div_le_iff₀ (Nat.cast_pos.mpr hm)]
    unfold distance at hd
    rw [Nat.cast_sum] at hd
    exact hd.trans_eq (by ring)
  by_contra! hh
  let B (j : Fin D) (i : Fin N) := if t (j.val+1) < d i then width t j.val else 0
  have hu (i : Fin N) : ∑ j, B j i ≤ d i := by
    have h := layer_bound t hz ht (d i) (by unfold d;positivity)
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact h
  have hl (j : Fin D) : width t j.val*(1-a j)*N ≤ ∑ i, B j i := by
    let S (i : Fin N) := hammingBall (y i) ⌊t (j.val+1)*m⌋₊
    have hT : ((univ.filter fun i => X i ∈ S i).card:ℝ) < a j*N := by
      have ht := Nat.lt_ceil.mp (hh j)
      have he : (univ.filter fun i => X i ∈ S i).card = agree X S :=
        congrArg Finset.card (Finset.ext fun i => by simp)
      rw [he];exact ht
    have hw : 0 ≤ width t j.val := sub_nonneg.mpr (ht _ j.isLt)
    have hb (i : Fin N) : width t j.val ≤ B j i + if X i ∈ S i then width t j.val else 0 := by
      unfold B
      by_cases hi : t (j.val+1) < d i
      · rw [if_pos hi];split <;> linarith
      · have hs : X i ∈ S i := by
          unfold S
          rw [mem_hammingBall,Bridge.hammingDistVec_comm]
          exact Nat.le_floor ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mp (le_of_not_gt hi))
        rw [if_neg hi,if_pos hs,zero_add]
    have he := sum_le_sum (s:=univ) fun i _ => hb i
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
      ← sum_filter (p:=fun i => X i ∈ S i),sum_const,nsmul_eq_mul] at he
    linarith [mul_le_mul_of_nonneg_right hT.le hw]
  have hs := sum_le_sum (s:=univ) fun j _ => hl j
  rw [← sum_mul,sum_comm] at hs
  exact (mul_lt_mul_of_pos_right hp (Nat.cast_pos.mpr hn)).not_ge
    ((hs.trans (sum_le_sum fun i _ => hu i)).trans hr)

theorem reduction (t : ℕ → ℝ) (hz : t 0 = 0) (ht : ∀ i < D, t i ≤ t (i+1))
    (hp : p < ∑ j : Fin D, width t j.val*(1-r/c (t (j.val+1))))
    (hn : 0 < N) (hm : 0 < m) (X : C → Fin N → Bits m)
    (run : Fin D → (Fin N → Finset (Bits m)) → Finset C) (y : Fin N → Bits m)
    (S : Fin D → Fin N → Finset (Bits m))
    (hs : S = fun j : Fin D => fun i => hammingBall (y i) ⌊t (j.val+1)*m⌋₊)
    (hb : ∀ j, (run j (S j)).card ≤ H)
    (hc : ∀ (j : Fin D) x, ⌈r/c (t (j.val+1))*N⌉₊ ≤ agree (X x) (S j) → x ∈ run j (S j)) :
    let L := univ.biUnion fun j => run j (S j)
    L.card ≤ D*H ∧ ∀ x, (distance (fun _ => id) (X x) y:ℝ) ≤ p*m*N → x ∈ L := by
  constructor
  · simpa using card_biUnion_le_card_mul univ (fun j => run j (S j)) H (fun j _ => hb j)
  intro x hd
  obtain ⟨j,hj⟩ := nonuniform t hz ht (fun j => r/c (t (j.val+1))) hp hn hm (X x) y hd
  exact mem_biUnion.mpr ⟨j,mem_univ _,hc j x (by rw [hs];exact hj)⟩

open Lean in
run_cmd do
  for n in #[``width, ``layer_bound, ``nonuniform, ``reduction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
