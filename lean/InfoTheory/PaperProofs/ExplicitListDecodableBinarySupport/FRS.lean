import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSCard
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSPrune
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

def order (N ℓ W w : ℕ) := N*ℓ*(W-w+1)/(w+1)

lemma count {N ℓ W w : ℕ} :
    N*ℓ*(W-w+1) < (order N ℓ W w + 1)*(w+1) := by
  rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < w+1)]
  exact Nat.lt_succ_self _

lemma threshold {a : ℕ} (hk : (K:ℝ) ≤ r*W*N) (hn : 0 < N)
    (he : 0 < η) (hw : w ≤ W) (h₁ : (ℓ:ℝ)/(w+1) < η/3)
    (h₂ : r*W/((W:ℝ)-w+1) < r+η/3) (ha : (r+η)*N ≤ a) :
    order N ℓ W w + K < a*(W-w+1) := by
  let U := W-w+1
  have hu : (U:ℝ) = (W:ℝ)-w+1 := by simp [U,Nat.cast_sub hw]
  have hp : (0:ℝ) < U := by unfold U; positivity
  have hN : (0:ℝ) < N := by positivity
  rw [← hu,div_lt_iff₀ hp] at h₂
  have hd : (order N ℓ W w : ℝ) ≤ (ℓ:ℝ)/(w+1)*N*U := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [mul_comm (ℓ:ℝ)]
    exact_mod_cast Nat.div_mul_le_self (N*ℓ*U) (w+1)
  have hd' := hd.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₁ hN) hp)
  have hk' := hk.trans_lt (mul_lt_mul_of_pos_right h₂ hN)
  have ha' := mul_le_mul_of_nonneg_right ha hp.le
  have h : (order N ℓ W w:ℝ)+K < (a:ℝ)*U := by
    linarith only [hd',hk',ha',mul_pos (mul_pos he hN) hp]
  exact_mod_cast h

theorem recover [Fintype F] {γ : F} (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    (hK : 0 < K) (hK' : (K:ℝ) ≤ r*W*N) (hn : 0 < N)
    (hr : 0 < r) (hη : 0 < η) (hu : r+η < 1)
    (hw : 0 < w) (hw' : w ≤ W) (hℓ : 0 < ℓ)
    (h₁ : (ℓ:ℝ)/(w+1) < η/3) (h₂ : r*W/((W:ℝ)-w+1) < r+η/3)
    (S : Fin N → Finset (Fin W → F)) (hS : ∀ i, (S i).card ≤ ℓ) :
    ∃ A : Finset (Fin K → F), A.card ≤ Fintype.card F^(w-1) ∧
      (∀ P, (r+η)*N ≤ Pass.agree (folded γ K W N P) S → P ∈ A) ∧
      ((A.filter (fun P => (r+η)*N ≤ Pass.agree (folded γ K W N P) S)).card:ℝ) ≤
        ((ℓ:ℝ)/η)^(w-1) := by
  have hW : 0 < W := hw.trans_le hw'
  have hk : K ≤ W*N := by
    have h : (K:ℝ) ≤ (W:ℝ)*N := by
      calc
        _ ≤ r*W*N := hK'
        _ ≤ 1*W*N := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = _ := by rw [one_mul]
    exact_mod_cast h
  obtain ⟨A,ha,hfit⟩ := interpolate γ hw' S hS count
  let C := candidates γ A K
  have hc : C.card ≤ Fintype.card F^(w-1) := candidate_card hγ hk hw ha
  refine ⟨C,hc,?_,?_⟩
  · intro P hp
    exact mem_filter.mpr ⟨mem_univ _, vanishes hγ hfit hw hK P
      (threshold hK' hn hη hw' h₁ h₂ hp).le⟩
  exact prune hγ hW hK' hn hη (by linarith) hℓ S hS (w-1) C _
    (closed_candidates γ A K) hc (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)

open Lean in
run_cmd do
  for n in #[``order, ``count, ``threshold, ``recover] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
