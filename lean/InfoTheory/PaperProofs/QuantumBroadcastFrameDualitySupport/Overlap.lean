import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Face

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Measured
open Increment
variable {U D : Type} [Fintype U] [Fintype D]

lemma cell {x y a C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hC : 0 < C) (he : x*a ≤ y) :
    x*a * log y ≤ x*a * log x + x*a * log C + a*y/C - x*a := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [div_nonneg (mul_nonneg ha hy) hC.le]
  rcases ha.eq_or_lt with he'|ha'
  · subst a; simp
  have hy' := (mul_pos h ha').trans_le he
  have ht := log_le_sub_one_of_pos (div_pos hy' (mul_pos h hC))
  rw [log_div hy'.ne' (mul_pos h hC).ne', log_mul h.ne' hC.ne'] at ht
  have ht' := mul_le_mul_of_nonneg_left ht (mul_pos h ha').le
  have he' : x*a*(y/(x*C)) = a*y/C := by field_simp
  rw [mul_sub (x*a) (y/(x*C)),he'] at ht'
  linarith

theorem moment_bound (M : U → D → ℝ) {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    (hM : ∀ u i, 0 ≤ M u i) (hm : ∀ u, ∑ i, M u i = 1)
    {C : ℝ} (hC : 0 < C) (hb : ∑ u, ∑ i, M u i * mix M p i ≤ C) :
    gain M p ≤ log C := by
  have ht (u : U) : ∑ i, p u*M u i * log (mix M p i) ≤
      phi (p u) + p u*log C + (∑ i, M u i * mix M p i)/C - p u := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      cell (hp.1 u) (show 0 ≤ mix M p i from
        Finset.sum_nonneg fun _ _ => mul_nonneg (hp.1 _) (hM _ _))
        (hM u i) hC (positive hp.1 hM u i)
    simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
      ← Finset.sum_mul,← Finset.mul_sum,hm,mul_one,phi] using h
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ => ht u
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.sum_mul,hp.2,one_mul] at h
  have ha : (∑ u, ∑ i, M u i * mix M p i) / C ≤ 1 := (div_le_one hC).mpr hb
  unfold gain energy phi mix
  unfold phi mix at h
  unfold mix at ha
  linarith only [h,ha]

variable {T : Type} [Fintype T] [Nonempty T] {n : ℕ}

def kernel (μ : ℝ) (u v : Fin n → T) := ∏ i, if u i = v i then 1 else μ

lemma total_kernel (μ : ℝ) (v : Fin n → T) :
    ∑ u, kernel μ u v = (1 + ((Fintype.card T : ℝ)-1)*μ)^n := by
  have h (i : Fin n) : (∑ a : T, if a = v i then (1 : ℝ) else μ) =
      1 + ((Fintype.card T : ℝ)-1)*μ := by
    have he (a : T) : (if a = v i then (1 : ℝ) else μ) =
        (if a = v i then 1 - μ else 0) + μ := by split <;> ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have he := Fintype.prod_sum (κ := fun _ : Fin n => T)
    (fun i a => if a = v i then (1:ℝ) else μ)
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  exact he.symm

theorem overlap (A : Spectral (Fin n → T) D) {p : (Fin n → T) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n → T)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hr : ∀ u, (∑ i, A.M p u i * mix (A.M p) p i) ≤ ∑ v, p v * kernel μ u v) :
    A.F p ≤ n * log (1 + ((Fintype.card T : ℝ)-1)*μ) := by
  have ht : 1 ≤ (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos (α := T)
  have hb : 0 < 1 + ((Fintype.card T : ℝ)-1)*μ :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr ht) hμ)
  rw [← log_pow,← A.exact_gain p hp.1]
  refine moment_bound _ hp (A.nonneg p) (A.total p) (pow_pos hb n)
    ((Finset.sum_le_sum fun u _ => hr u).trans ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,total_kernel,← Finset.sum_mul,hp.2,one_mul,le_refl]

end Measured

open Lean in
run_cmd do
  for n in #[``Measured.moment_bound, ``Measured.overlap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
