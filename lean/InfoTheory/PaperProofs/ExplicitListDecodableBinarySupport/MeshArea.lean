import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LevelIntegral

/-! A finite arithmetic threshold mesh with a strict area margin, shared by
the single-level and successive constructions. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set MeasureTheory

variable {R b e w p : ℝ}

def node (w : ℝ) (j : ℕ) : ℝ := (j+1:ℕ)*w

lemma area_upper (hR : 0 < R) (b e : ℝ) (hw : 0 < w) (n : ℕ) (hn : n*w ≤ 1/2) :
    (∫ t in (0:ℝ)..n*w, level b e R t) + w*level b e R (n*w) ≤
      w+∑ i ∈ Finset.range n, w*level b e R (node w i) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,intervalIntegral.integral_same,zero_add,
      Finset.range_zero,Finset.sum_empty,add_zero]
    exact mul_le_of_le_one_right hw.le (sub_le_self _
      (div_nonneg hR.le (hR.le.trans (le_max_left _ _))))
  | succ n ih =>
    have ho : (n:ℝ)*w ≤ (n+1:ℕ)*w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hw.le
    have h0 : 0 ≤ (n:ℝ)*w := by positivity
    have ht := ih (ho.trans hn)
    have hu : (∫ t in (n:ℝ)*w..(n+1:ℕ)*w, level b e R t) ≤ w*level b e R (n*w) := by
      refine le_trans (intervalIntegral.integral_mono_on ho (level_int hR b e _ _)
        (intervalIntegrable_const (c:=level b e R (n*w))) ?_) ?_
      · intro t h
        exact gain_mono hR (sub_le_sub_right (min_le_min
          (c_strict.antitoneOn ⟨h0,ho.trans hn⟩ ⟨h0.trans h.1,h.2.trans hn⟩ h.1) le_rfl) b)
      · rw [intervalIntegral.integral_const,smul_eq_mul]
        push_cast
        exact le_of_eq (by ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals (level_int hR b e 0 (n*w))
      (level_int hR b e (n*w) ((n+1:ℕ)*w)),Finset.sum_range_succ]
    unfold node at *
    linarith

theorem mesh_exists (h : Window R b e) (hp : p < Q R b e) :
    ∃ w > (0:ℝ), ∃ n : ℕ, 0 < n ∧ n*w = u (b+R) ∧
      p < ∑ i : Fin n, w*level b e R (node w i.val) := by
  have hu := u_maps h.idx
  obtain ⟨n,hn⟩ := exists_nat_gt (u (b+R)/(Q R b e-p))
  have hn' := (div_pos hu.1 (sub_pos.mpr hp)).trans hn
  let w := u (b+R)/n
  have hw : 0 < w := div_pos hu.1 hn'
  have he : (n:ℝ)*w = u (b+R) := mul_div_cancel₀ _ hn'.ne'
  have hh := area_upper h.pos b e hw n (he.le.trans hu.2.le)
  rw [he,← Q_stop h.left h.right h.pos h.width,← Fin.sum_univ_eq_sum_range] at hh
  refine ⟨w,hw,n,Nat.cast_pos.mp hn',he,?_⟩
  have hw' : w < Q R b e-p := (div_lt_iff₀ hn').mpr
    (by rw [mul_comm];exact (div_lt_iff₀ (sub_pos.mpr hp)).mp hn)
  unfold level at *
  linarith [mul_nonneg hw.le (gain_nonneg h.pos (min (c (u (b+R))) e - b))]

open Lean in
run_cmd do
  for n in #[``node, ``area_upper, ``mesh_exists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
