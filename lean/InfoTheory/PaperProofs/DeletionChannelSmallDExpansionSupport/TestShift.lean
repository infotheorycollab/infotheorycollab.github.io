import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.StationaryTest

/-! Stationarity under any translation of a finite set of sites inside the register. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

def test (v : Word n → ℂ) : (Word n → ℂ) →ₗ[ℂ] ℂ where
  toFun := tested v
  map_add' f g := by
    have h := tested_sub v (f+g) g
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' c g := tested_scale v g c

variable {m : ℕ} {v : Word n → ℂ}

def observe (f : Word m → ℂ) (e : Fin m → ℕ) (s : ℕ) (x : Word n) :=
  f (fun i => padded x (s + e i))

theorem test_step (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    (f : Word m → ℂ) (e : Fin m → ℕ) (s : ℕ) (hs : ∀ i, s+1+e i < n) :
    test v (observe f e s) = test v (observe f e (s+1)) := by
  change tested v _ = tested v _
  rw [← sub_eq_zero,← tested_sub]
  apply tested_endpoint hv (observe f e (s+1))
  intro x y
  let F := fun t : ℕ => observe f e (t+(s+1)) (Fin.append x y)
  have hh (j : Fin n) (a : ℕ) (ha : ∀ i, a + e i < n) :
      observe f e a (window (Fin.append x y) j) =
        observe f e (j.val+1+a) (Fin.append x y) := by
    apply congrArg f
    funext i
    have ht := ha i
    simp only [padded,dite_eq_left ht,dite_eq_left (show j.val+1+a+e i < n+n by omega)]
    simp [window,add_assoc]
  have h0 : F 0 = observe f e (s+1) x := by
    apply congrArg f
    funext i
    have ht := hs i
    simp only [zero_add,padded,dite_eq_left ht,dite_eq_left (show s+1+e i < n+n by omega)]
    exact Fin.append_left x y ⟨_,ht⟩
  have hn : F n = observe f e (s+1) y := by
    apply congrArg f
    funext i
    have ht := hs i
    simp only [add_assoc n,padded,dite_eq_left ht,dite_eq_left (show n+(s+1+e i) < n+n by omega)]
    exact Fin.append_right x y ⟨_,ht⟩
  have hd (i : Fin n) :
      (observe f e s - observe f e (s+1) : Word n → ℂ) (window (Fin.append x y) i) =
        -(F (i.val+1)-F i.val) := by
    rw [Pi.sub_apply,hh i s (by intro k; have := hs k; omega),hh i _ hs,neg_sub]
    unfold F
    rw [show i.val+1+s=i.val+(s+1) by omega]
  unfold sweep
  simp only [hd,sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun t => F (t+1) - F t),sum_range_sub,hn,h0,neg_sub]

theorem test_shift (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    (f : Word m → ℂ) (e : Fin m → ℕ) (s : ℕ) (hs : ∀ i, s+e i < n) :
    test v (observe f e s) = test v (observe f e 0) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← test_step hv f e s hs,ih (by intro k; have := hs k; omega)]

open Lean in
run_cmd do
  for nm in #[``test,``test_step,``test_shift] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
