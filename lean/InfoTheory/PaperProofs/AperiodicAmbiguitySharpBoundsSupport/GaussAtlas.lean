module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Gauss
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Cutoff
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.AtlasLimit

/-! From canonical Gauss bounds to the shifted-Alltop construction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Finset
open Complex (I)
variable {p : ℕ} [NeZero p]

theorem modular_phase (n : ℕ) :
    ZMod.stdAddChar (n : ZMod p) = ph (n/(p:ℝ)) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ph]
  congr 1
  push_cast
  ring

theorem modular_gauss (M : ℕ) (a : ZMod p) (z : Circle) :
    partialSum p M 0 a z = gaussian M (((2*a.val : ℕ):ℝ)/p) ((z : ℂ).arg / (2*π)) := by
  have hπ := pi_pos
  have hz : ph ((z : ℂ).arg/(2*π)) = (z : ℂ) := by
    unfold ph
    rw [mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)]
    simpa using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  unfold partialSum gaussian
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [zero_mul,zero_add,show a*(i.val : ZMod p)^2 =
      ((a.val*i.val^2 : ℕ) : ZMod p) by simp,modular_phase,ph_add]
  congr 1
  · congr 1
    push_cast
    ring
  rw [mul_comm,ph_scalar,hz]

theorem residue_exists {a q : ℕ} (hq : 2 ≤ q) (ha : Nat.Coprime a q) :
    ∃ d, valid q d ∧ (d = a%q ∨ d = q-a%q) := by
  obtain ⟨d,he⟩ := valid_parent (by omega) ha
  exact ⟨d,he⟩

theorem prime_quadratic [Fact p.Prime] (hp : 3 < p) {C : ℝ}
    (h : ∀ q a, valid q a → gauss q a ≤ C) : Quadratic p C := by
  intro M hM a ha z
  have ht : 0 < (p:ℝ) := by exact_mod_cast show 0 < p by omega
  have hh : p.Prime := Fact.out
  have hc : Nat.Coprime (2*a.val) p := by
    have h2 : Nat.Coprime 2 p := (hh.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    have h1 : Nat.Coprime a.val p := (hh.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.mpr ha) (ZMod.val_lt a))).symm
    exact h2.mul_left h1
  obtain ⟨d,hd,he⟩ := residue_exists (by omega) hc
  rw [modular_gauss,← div_le_iff₀ (sqrt_pos.mpr ht)]
  apply le_trans _ (h p d hd)
  have hr := reduce_sign (by omega : 1 ≤ p) he (-((z : ℂ).arg / (2*π))) hM
  rw [neg_div,gaussian_neg,neg_neg] at hr
  exact hr

theorem analytic_gauss (hp : PairBound) {q a : ℕ} (hv : valid q a) :
    gauss q a ≤ 3.53 :=
  le_trans (analytic_cutoff (gauss_recurs hp) (fun q a _ => gauss_trivial q a) hv) (by norm_num)

theorem analytic_shifted [Fact p.Prime] (hp : PairBound) (hp' : 3 < p) :
    Quadratic p 3.53 := prime_quadratic hp' fun _ _ hv => analytic_gauss hp hv

theorem certified_shifted [Fact p.Prime] (hp : PairBound) (hp' : 3 < p)
    {T : ℕ → ℕ → Prop} (hc : Certification gauss T 2.43) :
    Quadratic p 2.43 :=
  prime_quadratic hp' fun _ _ hv => tree_bound (gauss_recurs hp) hc hv

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
