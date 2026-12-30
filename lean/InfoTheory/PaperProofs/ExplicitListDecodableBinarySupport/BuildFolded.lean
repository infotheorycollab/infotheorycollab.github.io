import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildFrame
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildField
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRS

/-! Specialize interpolation and constant-list pruning to each folded
row. The encoder and decoder together realize the exact rational lengths. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode Real Set Finset
open scoped Classical

theorem folded : Folded := by
  intro p L C D hd hp b N hb hn hk hu
  obtain ⟨F,ff,fc,hf⟩ := letter_field b hb
  obtain ⟨γ,_,hγ⟩ := powers (F:=F) (hu.trans_eq hf.symm)
  obtain ⟨E⟩ := symbol hf (D.W C.M)
  let X := FRS.folded γ (D.K C.M N) (D.W C.M) N
  have h₀ := C.fits D hd
  have ht := ((C.slack D hd).cut hp C.pos).2
  have hK : (D.K C.M N:ℝ) ≤ (D.r:ℝ)*D.W C.M*N :=
    Nat.floor_le (mul_nonneg (mul_nonneg D.rate.1.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hKi : D.K C.M N ≤ D.W C.M*N := by
    have h := hK.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (show (D.r:ℝ) ≤ 1 by linarith [C.pos]))
      (Nat.cast_nonneg _))
    exact_mod_cast h
  have ha : ((2^C.J:ℕ):ℝ)/(C.w+1) < (C.η:ℝ)/3 := by
    push_cast
    exact C.lists
  let ℓ : ℕ := 2^C.J
  let good (S : Fin N → Finset (Fin (D.W C.M) → F)) := ∀ i, (S i).card ≤ (ℓ:ℕ)
  have hs (S) (hS : good S) := FRS.recover hγ hk hK hn D.rate.1 C.pos ht C.window h₀.2.2.1
    (show 0 < ℓ by unfold ℓ;positivity) ha (h₀.ratio hp (C.slack D hd) C.pos) S hS
  choose A hA hB hH using hs
  refine ⟨Fin (D.W C.M) → F,Fin (D.K C.M N) → F,inferInstance,E,X,
    symbol_card hf _,FRS.injective hγ hKi,⟨?_⟩⟩
  refine ⟨fun _ S => if h : good S then (A S h).filter
      (fun P => ((D.r:ℝ)+C.η)*N ≤ Pass.agree (X P) S) else ∅,?_,?_⟩
  · intro j S hS
    rw [dif_pos (show good S from hS)]
    have ht' := hH S hS
    unfold ℓ at ht'
    rw [Nat.cast_pow,Nat.cast_ofNat] at ht'
    exact Nat.cast_le.mp (ht'.trans (Nat.le_ceil _))
  · intro j S hS P hP
    rw [dif_pos (show good S from hS)]
    have hi := Nat.ceil_le.mp hP
    exact mem_filter.mpr ⟨hB S hS P hi,hi⟩

theorem achieve {s A B : ℕ} {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hA : 0 < A) (hB : 0 < B) (hr : (A:ℝ)/B < depth p s) :
    ∃ (L : List (Step p)) (C : Config L), L.length = s ∧
      ∀ᶠ t in Filter.atTop, Nonempty (Binary p (A*t) (B*t) (C.H^s)) :=
  fixed_depth folded hp hA hB hr

open Lean in
run_cmd do
  for n in #[``folded, ``achieve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
