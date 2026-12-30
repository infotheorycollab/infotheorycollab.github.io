import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPair
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellTail

/-! Sum of squared pair moments in the proof of Theorem 1. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section
variable {n T : ℕ}

lemma ordered_pair {s : Finset (Fin T)} (hs : s.card = 2) :
    ∃ i j, i < j ∧ s = {i,j} := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hs
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,rfl⟩
  exact ⟨j,i,h,by simp [pair_comm]⟩

lemma cellMoment_two (n : ℕ) (i j : Fin T) (h : i < j) :
    cellMoment n {i,j} = av (cellLaw n T) (pairSpin i.val (j.val-i.val)) := by
  have hv : i.val < j.val := h
  have he : cellCharacter ({i,j} : Finset (Fin T)) =
      pairSpin i.val (j.val-i.val) := by
    funext x
    simp [cellCharacter,prod_insert,h.ne,pairSpin,Nat.add_sub_of_le hv.le,bitAt]
  unfold cellMoment
  rw [he]

lemma sum_square_bound (L : ℕ) :
    ∑ d ∈ range L, (d:ℝ)^2 ≤ (L:ℝ)^3/3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [show (0:ℝ) ≤ L by positivity]

lemma triangle_energy (L : ℕ) (h : 0 < L) :
    ∑ d : Fin L, ((d.val:ℝ)/L)^2 ≤ (L:ℝ)/3 := by
  simp only [div_pow,← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun d => (d:ℝ)^2) L]
  rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)^2)]
  exact (sum_square_bound L).trans_eq (by ring)

def pairRead (L : ℕ) (z : Fin T × (Fin L ⊕ Fin (T/L))) : Finset (Fin T) :=
  {z.1,jump z.1 (z.2.elim (fun d => L-d.val) (fun d => L*(d.val+1)))}

def cellLagWeight (L : ℕ) (d : Fin L ⊕ Fin (T/L)) : ℝ :=
  d.elim (fun r => ((r.val:ℝ)/L)^2) (fun _ => (1/(2*(L:ℝ)))^2)

lemma pair_cost_cover (n : ℕ) {s : Finset (Fin T)}
    (hs : s.card = 2) (hn : cellMoment n s ≠ 0) :
    ∃ z : Fin T × (Fin (n+1) ⊕ Fin (T/(n+1))),
      pairRead (n+1) z = s ∧ (cellMoment n s)^2 ≤ cellLagWeight (T := T) (n+1) z.2 := by
  obtain ⟨i,j,hij,rfl⟩ := ordered_pair hs
  let k := j.val - i.val
  have hk : 0 < k := Nat.sub_pos_of_lt hij
  have hsum : i.val+k = j.val := Nat.add_sub_of_le (Fin.le_def.mp hij.le)
  have ht : i.val+k < T := hsum.trans_lt j.isLt
  rw [cellMoment_two n i j hij] at hn ⊢
  by_cases hl : k < n+1
  · let d : Fin (n+1) := ⟨n+1-k,by omega⟩
    have he : jump i (n+1-d.val) = j := jump_eq (by dsimp [d]; omega)
    refine ⟨(i,Sum.inl d),by simp [pairRead,he],?_⟩
    change av (cellLaw n T) (pairSpin i.val k) ^ 2 ≤ ((d.val:ℝ)/(n+1:ℕ))^2
    rw [cell_pair_short n T i.val k hk ht hl,mul_pow,← pow_mul,mul_comm k,pow_mul]
    have hd : (d.val:ℝ) = (n:ℝ)+1-k := by
      dsimp [d]
      rw [Nat.cast_sub hl.le,Nat.cast_succ]
    rw [hd,Nat.cast_succ]
    norm_num
    field_simp
    exact le_rfl
  have hle := le_of_not_gt hl
  have hd : n+1 ∣ k := by
    by_contra hd
    apply hn
    rw [cell_pair_long n T i.val k ht hle,ite_eq_right hd,mul_zero]
  have he : i.val ≡ j.val [MOD n+1] := (Nat.modEq_iff_dvd' (Fin.le_def.mp hij.le)).mpr hd
  obtain ⟨a,ha⟩ := residue_jump (Nat.succ_pos n) hij he
  refine ⟨(i,Sum.inr a),by simp [pairRead,ha],?_⟩
  change av (cellLaw n T) (pairSpin i.val k)^2 ≤ (1/(2*((n+1:ℕ):ℝ)))^2
  rw [Nat.cast_succ]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (cell_pair_bound n T i.val k ht hle) 2

lemma pair_cost_total (L T : ℕ) (hL : 0 < L) :
    ∑ z : Fin T × (Fin L ⊕ Fin (T/L)), cellLagWeight (T := T) L z.2 ≤
      (T:ℝ)*L/3 + (T:ℝ)^2/(4*(L:ℝ)^3) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,cellLagWeight,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hd : ((T/L:ℕ):ℝ) ≤ (T:ℝ)/L := by
    rw [le_div_iff₀ (by positivity : 0 < (L:ℝ)),mul_comm]
    exact_mod_cast Nat.mul_div_le T L
  refine (mul_le_mul_of_nonneg_left (add_le_add (triangle_energy L hL)
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _))) (by positivity : 0 ≤ (T:ℝ))).trans_eq ?_
  field_simp; ring

theorem cell_pair_sum (n T : ℕ) :
    ∑ s : Finset (Fin T) with s.card = 2, (cellMoment n s)^2 ≤
      (T:ℝ)*(n+1)/3 + (T:ℝ)^2/(4*((n:ℝ)+1)^3) := by
  classical
  let A := (univ : Finset (Finset (Fin T))).filter (fun s => s.card = 2)
  let B := A.filter (fun s => cellMoment n s ≠ 0)
  have he : ∑ s ∈ B, (cellMoment n s)^2 = ∑ s ∈ A, (cellMoment n s)^2 := by
    apply sum_subset (filter_subset _ _)
    intro s hs hn
    have hz : cellMoment n s = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hs,h⟩)
    simp [hz]
  have h := pair_cost_total (n+1) T (Nat.succ_pos n)
  rw [Nat.cast_succ] at h
  rw [← he]
  refine le_trans (weight_cover _ _ _ _ (pairRead (n+1)) ?_ ?_) h
  · rintro ⟨i,d⟩ _
    cases d <;> exact sq_nonneg _
  intro s hs
  obtain ⟨ha,hp⟩ := mem_filter.mp hs
  obtain ⟨z,hz,hc⟩ := pair_cost_cover n (mem_filter.mp ha).2 hp
  exact ⟨z,mem_univ _,hz,hc⟩

end
run_cmd do
  for result in #[``ordered_pair, ``cellMoment_two, ``sum_square_bound, ``triangle_energy,
      ``pair_cost_cover, ``pair_cost_total, ``cell_pair_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
