import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankDiscord
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JumpAll
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {b R L k : ℕ} [NeZero R]
noncomputable section

theorem lag_ahead (z : Word k) (N a : ℕ) {d : ℕ} (hd : d ≤ L) :
    ∑ y ∈ Finset.range N, gap (bit z (y+a)) (bit z (y+a+d)) ≤
      (variation L z:ℝ) + L := by
  have h := lag_partial z d (a+N)
  rw [Finset.sum_range_add] at h
  have h' : 0 ≤ ∑ y ∈ Finset.range a, gap (bit z y) (bit z (y+d)) :=
    Finset.sum_nonneg fun _ _ => (gap_bound _ _).1
  simp_rw [Nat.add_comm _ a]
  exact (le_add_of_nonneg_left h').trans (h.trans (add_le_add
    (Nat.cast_le.mpr (mismatch_le z hd)) (Nat.cast_le.mpr hd)))

theorem strip_count (R a : ℕ) :
    ∑ r : Fin R, (if r.val + a < R then (0:ℝ) else 1) ≤ a := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r + a < R then (0:ℝ) else 1)]
  have he : R = (R-a)+min a R := by omega
  nth_rw 1 [he]
  rw [Finset.sum_range_add]
  have hz : (∑ r ∈ Finset.range (R-a), if r+a < R then (0:ℝ) else 1) = 0 :=
    Finset.sum_eq_zero fun r hr => if_pos (by have := Finset.mem_range.mp hr; omega)
  rw [hz,zero_add]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
  · intro r _; split <;> norm_num
  simp

def rotateGap (R L j d : ℕ) [NeZero R] (z : Word k) (i : ℕ) :=
  ∑ r : Fin R, gap (excerpt R z i (r + Profile.rank R L j))
    (bit z (i*R+r.val+j*L+d))

theorem rotate_partial (z : Word k) (i j d : ℕ) :
    rotateGap R L j d z i ≤
      (∑ r ∈ Finset.range R, gap (bit z (i*R+r+j*L)) (bit z (i*R+r+j*L+d))) +
        (j:ℝ)*L := by
  have h := strip_count R (j*L)
  rw [Nat.cast_mul] at h
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← Fin.sum_univ_eq_sum_range,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  split
  next hr =>
    have hv : (r+Profile.rank R L j).val = r.val+j*L := by
      simp only [Profile.rank,Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt hr]
    simp [excerpt,hv,Nat.add_assoc]
  next =>
    exact (gap_bound _ _).2.trans (le_add_of_nonneg_left (gap_bound _ _).1)

theorem rotate_sum (z : Word k) (j : ℕ) {d : ℕ} (hd : d ≤ L) :
    ∑ i : Fin b, rotateGap R L j d z i.val ≤
      (variation L z:ℝ) + L + b*((j:ℝ)*L) := by
  refine le_trans (Finset.sum_le_sum fun i _ => rotate_partial z i.val j d) ?_
  rw [Finset.sum_add_distrib,grid_flatten R b (fun y =>
    gap (bit z (y+j*L)) (bit z (y+j*L+d))),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add (lag_ahead z (b*R) (j*L) hd) le_rfl

theorem changes_total (z : Word k) :
    ∑ i : Fin b, Profile.changes L (excerpt R z i.val) ≤
      (variation L z:ℝ) + L + (b:ℝ)*L := by
  have h := rotate_sum (b := b) (R := R) z 0 (le_refl L)
  have he (i : Fin b) : Profile.changes L (excerpt R z i.val) ≤
      rotateGap R L 0 L z i.val + L := by
    refine le_trans ?_ (add_le_add le_rfl (strip_count R L))
    rw [rotateGap,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : r.val+L < R
    · have hv : (r+Profile.rank R L 1).val = r.val+L := by
        simp only [Profile.rank,Fin.val_add,one_mul,Nat.add_mod_mod,Nat.mod_eq_of_lt hr]
      have hz : Profile.rank R L 0 = 0 := by ext; simp [Profile.rank]
      simp [excerpt,hv,hz,gap,Nat.add_assoc,hr]
    rw [if_neg hr]
    split <;> linarith [(gap_bound (excerpt R z i.val (r+Profile.rank R L 0))
      (bit z (i.val*R+r.val+0*L+L))).1]
  refine le_trans (Finset.sum_le_sum fun i _ => he i) ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa using add_le_add h (le_refl ((b:ℝ)*L))

end

run_cmd do
  for result in #[``lag_ahead, ``strip_count, ``rotate_partial, ``rotate_sum, ``changes_total] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
