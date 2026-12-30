module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.OneWitness

/-! Exceptional one-error dimensions. The six-dimensional obstruction
and explicit eight- and five-dimensional witnesses are finite inputs. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l n m : ℕ}

theorem project_drop {F : V K k →ₗ[K] V K l}
    (hl : 0 < l) (hf : Function.Surjective F)
    (h : red F 1 .unrestricted+1 < l →
      (outcomes F 2).card < Fintype.card K^(red F 1 .unrestricted+1+1)) :
    (gaps F 1).1 ≤ 1 := by
  let r := red F 1 .unrestricted
  have hc := (max_le_iff.mp (basic_order F 1).2.2).2
  have hp := parity_upper F
  simp only [gaps]
  by_cases hr : r+1 ≤ l
  · have he : ∃ G : V K l →ₗ[K] V K (r+1), ∀ y ∈ syndromeBall F 2, y ≠ 0 → G y ≠ 0 := by
      rcases hr.eq_or_lt with he|he
      · rw [he]
        exact ⟨LinearMap.id,fun _ _ h => h⟩
      exact project hr (h he)
    obtain ⟨G,hG⟩ := he
    have hq : 1 < Fintype.card K := Fintype.one_lt_card
    have hr' : 2*1 ≤ r := redundancy_lower (by decide) hl hf
    have hh := one_error_strict hl hf
    have hh' := Nat.mul_pos (by omega : 0 < r) (Nat.sub_pos_of_lt hq)
    have hh'' := red_le (projection_one G hG (strict_span (r := r) hq
      (by unfold r at *;omega) (by omega)))
    unfold r at *
    omega
  unfold r at *
  omega

theorem binary_six (hq : Fintype.card K = 2)
    (h6 : ∀ n ≤ 11, ∀ G : V K n →ₗ[K] V K 6, syndromeBall G 2 ≠ Set.univ) :
    MaximumOne K 6 1 := by
  apply hyperplane_one K (d := 5) (by decide)
  intro k F hf
  apply project_drop (by decide) hf
  intro hr
  have h4 : red F 1 .unrestricted = 4 := by
    have hn := points_rank (by decide) hf
    by_contra! he
    have h := (threshold_iff (by decide) hf (r := 3)).mp (by omega)
    rw [hq] at h
    omega
  have hn := (threshold_iff (by decide) hf).mp h4.le
  rw [hq] at hn
  obtain ⟨a,_,_,_,ha⟩ := representative_columns F
  have hb := h6 _ (show (points F).card ≤ 11 by omega) (columns F a)
  rw [(duplicate_column_invariance (by decide) hf ha 1).2.2.2 2] at hb
  rw [h4]
  have h : outcomes F 2 ≠ univ := fun h => hb (Set.eq_univ_iff_forall.mpr fun y =>
    mem_outcomes.mp (h.symm ▸ mem_univ y))
  have hh := card_lt_card (ssubset_univ_iff.mpr h)
  simpa [V] using hh

theorem ternary_five (hq : Fintype.card K = 3) : MaximumOne K 5 1 := by
  apply hyperplane_one K (d := 4) (by decide)
  intro k F hf
  apply project_drop (by decide) hf
  intro hr
  have h3 : red F 1 .unrestricted = 3 := by
    have hn := points_rank (by decide) hf
    by_contra! he
    have h := (threshold_iff (by decide) hf (r := 2)).mp (by omega)
    rw [hq] at h
    omega
  have h := one_error_strict (by decide) hf
  rw [h3,hq] at h ⊢
  apply (pair_count F 1).trans_lt
  have hh := Nat.choose_le_choose 2 (show (outcomes F 1).card ≤ 21 by omega)
  rw [show Nat.choose 21 2 = 210 by decide] at hh
  omega

theorem eight_binary (hq : Fintype.card K = 2) {z : Fin 26 → V K 8}
    (hs : Saturating K z) : MaximumOne K 8 3 := by
  have h := from_sat hs (show finrank K (V K 8) = 8 by simp [V])
  have h' := cover_attains (by decide) h (r := 5) (by rw [hq];decide)
    (by omega) (by rw [hq];decide)
  have he : 3 = slack (Fintype.card K) 8 := by rw [hq];decide
  exact ⟨h', fun _ _ hf => (one_ceiling (by decide) hf (by omega)).trans he.ge⟩

theorem five_quinary (hq : Fintype.card K = 5) {z : Fin 28 → V K 5}
    (hs : Saturating K z) : MaximumOne K 5 2 := by
  have h := from_sat hs (show finrank K (V K 5) = 5 by simp [V])
  have h' := cover_attains (by decide) h (r := 3) (by rw [hq];decide)
    (by omega) (by rw [hq];decide)
  have he : 2 = slack (Fintype.card K) 5 := by rw [hq];decide
  exact ⟨h', fun _ _ hf => (one_ceiling (by decide) hf (by omega)).trans he.ge⟩

theorem three_any (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    MaximumOne K 3 1 := by
  apply hyperplane_one K (d := 2) (by decide)
  intro k F hf
  by_cases h : Fintype.card K = 2
  · exact one_binary_three h hf
  exact (one_ceiling (by decide) hf (by omega)).trans (by unfold slack;split <;> omega)

theorem binary_maximum (hq : Fintype.card K = 2)
    (h6 : ∀ n ≤ 11, ∀ G : V K n →ₗ[K] V K 6, syndromeBall G 2 ≠ Set.univ)
    (h8 : ∃ z : Fin 26 → V K 8, Saturating K z) (hl : 0 < l) :
    MaximumOne K l (if l ≤ 2 then 0 else if l ≤ 6 then 1 else l/2-1) := by
  split
  · exact tiny_dimensions K hl (by omega)
  split
  · interval_cases l
    · exact three_any K
    · exact hyperplane_one K (d := 3) (by decide) (fun _ _ hf =>
        (one_ceiling (by decide) hf (by omega)).trans (by rw [hq];decide))
    · exact binary_odd (m := 2) hq (by decide)
    · exact binary_six hq h6
  rcases Nat.even_or_odd l with ⟨m,hm⟩|⟨m,hm⟩
  · rw [←two_mul] at hm
    subst l
    rw [show 2*m/2 = m by omega]
    by_cases hh : m = 4
    · subst m; exact eight_binary hq h8.choose_spec
    exact binary_even hq (by omega)
  subst l
  rw [show (2*m+1)/2 = m by omega]
  exact binary_odd hq (by omega)

theorem lift_large_odd (hq : 7 ≤ Fintype.card K) (hm : 2 ≤ m)
    {z : Fin n → V K 3} (hs : Saturating K z) (hn : n ≤ Fintype.card K-1) :
    MaximumOne K (2*m+1) m := by
  let q := Fintype.card K
  have hq' : 7 ≤ q := hq
  have hh : m+1 ≤ 3^(m-1) := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [show m+1-1 = m-1+1 by omega,pow_succ];omega
  have hp : 2*(m+1) ≤ q^(m-1) := by
    have he := Nat.pow_le_pow_left (show 3*2 ≤ q by omega) (m-1)
    rw [mul_pow] at he
    apply le_trans _ he
    rw [mul_comm]
    exact Nat.mul_le_mul hh (by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ m-1 by omega))
  have hd : n ≤ q^(m-1) := hn.trans ((Nat.sub_le _ _).trans (by
    simpa using Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ m-1 by omega)))
  have ht : n ≤ (q^(1+1)-2)/(q-1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply (Nat.mul_le_mul_right _ hn).trans
    change (q-1)*(q-1) ≤ q^2-2
    have he : q-1+1 = q := by omega
    apply Nat.le_sub_of_add_le
    nlinarith [congrArg (· ^ 2) he]
  have hl : (m+1)*(q-1) ≤ (q-2)*q^(m-1)+1 := by
    nlinarith [Nat.mul_le_mul_left (q-2) hp,
      Nat.mul_le_mul_right (m+1) (show q-1 ≤ 2*(q-2) by omega)]
  have he : slack (Fintype.card K) (2*m+1) = 2*m+1-(m+1) := by
    unfold slack;split <;> omega
  have h := cover_attains (by omega) (lift_sphere (d := 1) hs hm hd)
    (lift_bound (by omega : 3 ≤ q) hm ht hl) (by omega) he
  rw [show 2*m+1-(m+1) = m by omega] at h he
  exact ⟨h,fun _ _ hf => (one_ceiling (by omega) hf (by omega)).trans he.le⟩

theorem lift_small_odd (hq : 3 ≤ Fintype.card K) (hm : 5 ≤ m)
    {z : Fin n → V K 5} (hs : Saturating K z) (hn : n ≤ Fintype.card K^2+Fintype.card K) :
    MaximumOne K (2*m+1) m := by
  let q := Fintype.card K
  have hq' : 3 ≤ q := hq
  have hh : 2*(m+1) ≤ 3^(m-2) := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [show m+1-2 = m-2+1 by omega,pow_succ];omega
  have hp : 2*(m+1) ≤ q^(m-2) := hh.trans (Nat.pow_le_pow_left hq _)
  have hd : n ≤ q^(m-2) := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < q by omega) (show 3 ≤ m-2 by omega))
    exact hn.trans (by change q^2+q ≤ q^3;nlinarith [Nat.mul_le_mul_left (q^2) hq'])
  have ht : n ≤ (q^(2+1)-2)/(q-1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply (Nat.mul_le_mul_right _ hn).trans
    change (q^2+q)*(q-1) ≤ q^3-2
    rw [Nat.mul_sub,mul_one,show (q^2+q)*q = q^3+q^2 by ring];omega
  have hl : (m+1)*(q-1) ≤ (q-2)*q^(m-2)+1 := by
    nlinarith [Nat.mul_le_mul_left (q-2) hp,
      Nat.mul_le_mul_right (m+1) (show q-1 ≤ 2*(q-2) by omega)]
  have he : slack (Fintype.card K) (2*m+1) = 2*m+1-(m+1) := by
    unfold slack;split <;> omega
  have h := cover_attains (by omega) (lift_sphere (d := 2) hs (by omega) hd)
    (lift_bound (d := 2) hq' (by omega) ht hl) (by omega) he
  rw [show 2*m+1-(m+1) = m by omega] at h he
  exact ⟨h,fun _ _ hf => (one_ceiling (by omega) hf (by omega)).trans he.le⟩

end InfoTheory.PaperProofs.LinearFccStructuralGaps
