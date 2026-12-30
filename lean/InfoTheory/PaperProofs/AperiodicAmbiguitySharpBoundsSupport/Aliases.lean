module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Kernel
public import Mathlib.NumberTheory.ZetaValues

/-! Absolutely summable tails for the periodized Fourier symbol. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real

theorem odd_two : HasSum (fun n : ℕ => (1 : ℝ)/(2*n+1)^2) (π^2/8) := by
  let g := fun n : ℕ => (1 : ℝ)/(n : ℝ)^2
  have he : HasSum (fun k => g (2*k)) (π^2/6/4) := by
    convert hasSum_zeta_two.div_const 4 using 1
    ext k
    simp [g,mul_pow]
    ring
  have ho : Summable (fun k : ℕ => g (2*k+1)) :=
    hasSum_zeta_two.summable.comp_injective (fun a b h => by omega)
  have hh := hasSum_zeta_two.unique (HasSum.even_add_odd (f := g) he ho.hasSum)
  rw [show π^2/8 = ∑' k : ℕ, g (2*k+1) by linarith]
  simpa [g] using ho.hasSum

def tailCap (N : ℝ) (k : ℕ) :=
  (8/(N*π)^2+8/(N*π)^3)*(1/(2*k+1)^2)

theorem sum_cap (N : ℝ) (hn : 0 < N) :
    HasSum (tailCap N) (1/N^2 + 1/(π*N^3)) := by
  convert odd_two.mul_left (8/(N*π)^2+8/(N*π)^3) using 1
  · rfl
  field_simp

theorem cosine_tail {N x : ℝ} (hn : 0 < N) (k : ℕ) (h : N*π*(2*k+1) ≤ |x|) :
    |cosine x| ≤ tailCap N k := by
  have h0 : 0 < |x| := lt_of_lt_of_le (by positivity) h
  rw [cosine_eval (abs_pos.mp h0),symbol,abs_div,abs_pow]
  calc
    _ ≤ (8*|x|+8) / |x|^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc := mul_le_mul_of_nonneg_left (abs_cos_le_one x) (show 0 ≤ 2*|x| by positivity)
      refine le_trans (abs_add_le _ _) ?_
      refine le_trans (add_le_add_left (abs_sub _ _) _) ?_
      simp only [abs_mul,abs_of_pos (show (0:ℝ)<6 by norm_num),
        abs_of_pos (show (0:ℝ)<8 by norm_num),abs_of_pos (show (0:ℝ)<2 by norm_num)]
      linarith [abs_sin_le_one x]
    _ = 8/|x|^2 + 8/|x|^3 := by field_simp
    _ ≤ 8/(N*π*(2*k+1))^2 + 8/(N*π*(2*k+1))^3 := by
      exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) h _))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) h _))
    _ ≤ tailCap N k := by
      unfold tailCap
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem aliases {N w : ℝ} (hn : 0 < N) (hw : |w| ≤ π) :
    let F := fun j : ℤ => cosine (N*(w+2*π*j))
    Summable F ∧ ∑' j, F j ≤ 4/π^2 + 2/N^2 + 2/(π*N^3) := by
  intro F
  have ht (G : ℕ → ℝ) (hg : ∀ k, |G k| ≤ tailCap N k) :
      Summable G ∧ ∑' k, G k ≤ 1/N^2+1/(π*N^3) := by
    have hs := (sum_cap N hn).summable
    have hu : Summable G := Summable.of_norm_bounded hs (by simpa only [Real.norm_eq_abs])
    exact ⟨hu,(hu.tsum_le_tsum (fun i => (le_abs_self _).trans (hg i)) hs).trans_eq
      (sum_cap N hn).tsum_eq⟩
  obtain ⟨hp,hp'⟩ := ht (fun k => F ↑(k+1)) (by
    intro k
    apply cosine_tail hn
    rw [abs_mul,abs_of_pos hn,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn.le
    apply le_trans _ (le_abs_self _)
    push_cast
    linarith [(abs_le.mp hw).1])
  obtain ⟨hm,hm'⟩ := ht (fun k => F (-(↑k+1))) (by
    intro k
    apply cosine_tail hn
    rw [abs_mul,abs_of_pos hn,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn.le
    apply le_trans _ (neg_le_abs _)
    push_cast
    linarith [(abs_le.mp hw).2])
  have hs := HasSum.of_nat_of_neg_add_one (f := F)
    (HasSum.zero_add (f := fun k => F k) hp.hasSum) hm.hasSum
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have h0 : F ↑(0 : ℕ) ≤ 4/π^2 := cosine_max.2 _
  exact (add_le_add (add_le_add h0 hp') hm').trans_eq (by ring)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
