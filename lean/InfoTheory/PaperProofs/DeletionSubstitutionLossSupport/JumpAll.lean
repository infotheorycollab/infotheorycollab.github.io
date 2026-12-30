import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JumpCell
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskLower
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k m b R L j : ℕ} [NeZero R] {q w s δ ρ T : ℝ}
noncomputable section

theorem tally_sliced (x u : Word n) (h : count u = j) (L y : ℕ) :
    increments (extract u x) L y = increments (sliced x j u) L y := by
  subst j
  rw [sliced_count]

theorem grid_flatten (R b : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin b, ∑ r ∈ Finset.range R, f (i.val*R+r)) =
      ∑ j ∈ Finset.range (b*R), f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ r ∈ Finset.range R, f (i*R+r))]
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]

def price (q T w δ s : ℝ) (g : Fin b → ℝ) (x u : Word n) (z : Word k) (R L : ℕ) :=
  (4*δ/(w*s*R)) * ∑ i, cellFee q (g i/T) w x u z R L i.val

theorem compare_jump (x u v : Word n) (z : Word k) (g : Fin b → ℝ) (hw : 0 < w)
    (hq : q ∈ Interior) (hu : count u = j) (hv : count v = j)
    (hn : (b:ℝ)*R ≤ n*q) (hm : 1 ≤ m) (hs : 0 < s) (hd : 0 ≤ δ)
    (hl : (4*δ/(w*s*R)) * L ≤ 4*ρ^2) :
    drift δ s (micro b m R L z) (roundedVector u T w g) (roundedVector v T w g) ≤
      4*ρ^2*hammingDistVec (sliced x j u) (sliced x j v) +
      price q T w δ s g x u z R L + price q T w δ s g x v z R L := by
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    jump_cell x u v z (g i/T) hw hq (hu.trans hv.symm) i hn hm hs (L := L)
  simp only [Finset.sum_add_distrib,tally_sliced x u hu,tally_sliced x v hv] at h
  rw [grid_flatten R b (fun y => |increments (sliced x j u) L y -
    increments (sliced x j v) L y|)] at h
  let c := 4*δ/(w*s*R)
  have hc : 0 ≤ c := by unfold c; positivity
  have hh := mul_le_mul_of_nonneg_left h hc
  rw [mul_add,mul_add] at hh
  refine le_trans (le_of_eq ?_) (hh.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl))
  · rw [drift,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [roundedVector,WithLp.ofLp_toLp,c]
    field_simp
  exact (mul_le_mul_of_nonneg_left (increments_bound _ _ L (b*R)) hc).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl (by positivity))

end

run_cmd do
  for result in #[``tally_sliced, ``grid_flatten, ``compare_jump] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
