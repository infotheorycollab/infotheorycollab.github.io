import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseLeak

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q m : ℕ} {Ω γ I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]
    (X : Ω → ArrayRows s N q) (W : Ω → γ)

def extra (Y : Ω → Block m) (i : Fin N) (w : Ω) :=
  max (z (side X W 0) Y w - m*log 2) 0 +
    ∑ j : Fin s, deficit X W Y j i w

def residual (Y : Ω → Block m) (i : Fin N) (l : ℝ) (w : Ω) :=
  extra X W Y i w + max (l-z (pair X W) Y w) 0

lemma residual_pos (Y : Ω → Block m) (i : Fin N) (l : ℝ) (w : Ω) :
    0 ≤ residual X W Y i l w :=
  add_nonneg (add_nonneg (le_max_right _ _)
    (Finset.sum_nonneg (fun _ _ => deficit_pos _ _ _ _ _ _))) (le_max_right _ _)

lemma extra_av (Y : Ω → Block m) (i : Fin N) :
    av (extra X W Y i) ≤ 1+s*2 := by
  have h : Fintype.card (Block m) = 2^m := by simp [Block]
  have h₁ := univ_ratio (side X W 0) Y (by positivity) h.le
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h₁
  unfold extra
  rw [av_add,av_sum]
  apply add_le_add (positive_log h₁)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => deficit_mean X W Y j i))

lemma residual_av (Y : I → Ω → Block m) (i : I → Fin N) (l : I → ℝ)
    (h : (∑ a, l a) ≤ av (z X (fun w a => Y a w)))
    (hh : ∀ a, av (fun w => exp (z (pair X W) (Y a) w - l a)) ≤ 1) :
    ∑ a, av (residual X W (Y a) (i a) (l a)) ≤
      av (z trivObs W) + Fintype.card I*(2+s*2) := by
  unfold residual
  simp_rw [av_add]
  rw [Finset.sum_add_distrib]
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => extra_av X W (Y a) (i a))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at he
  linarith [mass_leak X W Y l h hh]

lemma block_charge (Y : Ω → Block m) (i : Fin N) (l : ℝ) (w : Ω)
    (b : Fin s → ℝ) (hb : ∀ j, 0 ≤ b j) (S : Finset (Fin s))
    (hs : ∀ j ∈ S, after X W Y j i w ≤ b j) :
    (∑ j ∈ S, surprise X W j i w) ≤ m*log 2 - l + (∑ j, b j) +
      residual X W Y i l w := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => survive_one X W Y j i w (hb j) S (hs j))
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  have hsum : ∑ j, inc X W Y j w =
      z (side X W 0) Y w - z (pair X W) Y w := by
    unfold inc
    rw [telescoping (fun k => z (side X W k) Y w),z_congr (u:=side X W s) Y (last_eq X W)]
  rw [hsum] at hh
  unfold residual extra
  linarith [le_max_left (z (side X W 0) Y w-m*log 2) 0,
    le_max_left (l-z (pair X W) Y w) 0]


open Lean in
run_cmd do
  for n in #[``residual_pos, ``extra_av, ``residual_av, ``block_charge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
