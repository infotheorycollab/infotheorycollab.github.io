import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FamilyChanges
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Translation (rank frameWord disp disp_crop segment)
variable {b m n k h : ℕ} [NeZero h]
noncomputable section


def apart (a b j : ℕ) := min a b ≤ j ∧ j < max a b
instance (a b j : ℕ) : Decidable (apart a b j) := by unfold apart; infer_instance

theorem apart_sum (a b k d : ℕ) :
    ∑ y : Fin k, (if apart a b (d+y.val) then (1:ℝ) else 0) ≤ |(a:ℝ)-b| := by
  let S := Finset.univ.filter (fun y : Fin k => apart a b (d+y.val))
  have hi : S.card ≤ (Finset.Ico (min a b) (max a b)).card := by
    apply Finset.card_le_card_of_injOn (fun y => d+y.val)
    · exact fun y hy => Finset.mem_Ico.mpr (Finset.mem_filter.mp hy).2
    exact fun _ _ _ _ he => Fin.ext (Nat.add_left_cancel he)
  have he : ∑ y : Fin k, (if apart a b (d+y.val) then (1:ℝ) else 0) = (S.card:ℝ) := by
    simp [S]
  rw [he]
  apply le_trans (Nat.cast_le.mpr hi)
  rw [Nat.card_Ico,Nat.cast_sub (min_le_max),Nat.cast_max,Nat.cast_min]
  rcases le_total (a:ℝ) b with h|h
  · rw [min_eq_left h,max_eq_right h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem constant_between (x : Word n) (i j : Fin n) (hij : i ≤ j)
    (h : ∀ r : Fin n, i ≤ r → r < j → x r = x (afterSite r)) : x i = x j := by
  have hu (k : ℕ) (hk : k<n) (hl : i.val ≤ k) (hr : k ≤ j.val) : x i = x ⟨k,hk⟩ := by
    induction k,hl using Nat.le_induction with
    | base => rfl
    | succ k hl ih =>
      have he : k<n := by omega
      have hh := h ⟨k,he⟩ hl hr
      rw [afterSite,dif_pos hk] at hh
      exact (ih he (by omega)).trans hh
  exact hu j.val j.isLt hij le_rfl

theorem path_charge (x : Word n) (i j : Fin n) (a b : Fin n → ℕ) (y : ℕ)
    (ha : ∀ r : Fin n, i ≤ r ↔ y < a r) (hb : ∀ r : Fin n, j ≤ r ↔ y < b r) :
    Translation.gap (x i) (x j) ≤
      ∑ r : Fin n, changeAt x r * (if apart (a r) (b r) y then (1:ℝ) else 0) := by
  have hn (r : Fin n) :
      0 ≤ changeAt x r * (if apart (a r) (b r) y then (1:ℝ) else 0) :=
    mul_nonneg (change_range _ _).1 (by split <;> norm_num)
  by_cases h : x i = x j
  · rw [Translation.gap,if_pos h]
    exact Finset.sum_nonneg fun r _ => hn r
  have he : ∃ r, apart (a r) (b r) y ∧ x r ≠ x (afterSite r) := by
    by_contra! hh
    apply h
    rcases le_total i j with hu|hu
    · apply constant_between x i j hu
      intro r hir hrj
      exact hh r (by unfold apart; have := (ha r).mp hir; have := mt (hb r).mpr hrj.not_ge; omega)
    symm
    apply constant_between x j i hu
    intro r hjr hri
    exact hh r (by unfold apart; have := (hb r).mp hjr; have := mt (ha r).mpr hri.not_ge; omega)
  obtain ⟨r,hr,hx⟩ := he
  apply le_trans _ (Finset.single_le_sum (fun r _ => hn r) (Finset.mem_univ r))
  rw [Translation.gap,if_neg h,changeAt,Translation.gap,if_neg hx,if_pos hr,mul_one]

end

run_cmd do
  for result in #[``apart_sum, ``constant_between, ``path_charge] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
