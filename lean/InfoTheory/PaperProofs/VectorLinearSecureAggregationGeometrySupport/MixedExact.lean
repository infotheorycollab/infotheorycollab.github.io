import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Auxiliary

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 2200000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M K : ℕ}

def conicRanks {K : ℕ} (j i : Fin K) : ℝ := if i = j then 2 else 1

lemma conic_block {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)
    {j : Fin K} {T : Matrix (Fin 3) (Fin 3) F}
    (h0 : eval (basePoint 2) (linSubst T Q) ≠ 0)
    (hc : Curve (point H) (linSubst T Q) (omitted j) 2) :
    (fun i => conicRanks j i / (2:ℕ)) ∈ inst.R_lin_single 2 := by
  rw [Nat.cast_ofNat]
  apply split_single H _ h0
  intro i
  by_cases h : i = j
  · exact Or.inl (if_pos h)
  exact Or.inr ⟨if_neg h,(mvPolyMult_pos_iff hc.ne).mp (by simp [hc.profile,omitted,h])⟩

theorem mixed_seven_exact {inst : VLSAInstance F M 1 7} (H : AdaptedBasis inst 2)
    (ha : Arc (point H)) (hs : Secants H) {T : Matrix (Fin 3) (Fin 3) F}
    (h0 : eval (basePoint 2) (linSubst T Q) ≠ 0)
    (hc : Curve (point H) (linSubst T Q) (omitted 6) 2)
    (A : Fin 2 → Matrix (Fin 3) (Fin 3) F)
    (hd : ((linearPencil A).map (eval (point H 6))).rank = 1)
    (hp : ∀ i, i ≠ 6 → ((linearPencil A).map (eval (point H i))).rank ≤ 2) :
    (fun _ => 3/5) ∈ inst.R_lin_single 5 ∧ inst.R_Z_lin_star = 3/5 := by
  let L : Bool → ℕ := fun b => if b then 2 else 3
  let a (b : Bool) (i : Fin 7) : ℝ := if b then conicRanks 6 i else 3-conicRanks 6 i
  have hb (b : Bool) : (fun i => a b i / (L b:ℝ)) ∈ inst.R_lin_single (L b) := by
    cases b
    · apply square_achieves H (by decide) A
      intro i
      apply div_le_div_of_nonneg_right _ (by simp [L])
      by_cases h : i = 6
      · subst i;norm_num [a,conicRanks,hd]
      · norm_num [a,conicRanks,h];exact hp i h
    · exact conic_block H h0 hc
  have hh : (fun _ => 3/5) ∈ inst.R_lin_single 5 := by
    have hw := stack_many L a hb Finset.univ Finset.univ_nonempty
    have he (i : Fin 7) : ∑ j, a j i = 3 := by simp [Fintype.sum_bool,a]
    simpa [he,L,Fintype.sum_bool,show (2:ℝ)+3 = 5 by norm_num,a] using hw
  exact ⟨hh,attained hh (mixed_seven_bound H ha hs hc) (by decide)⟩

def tripleRanks (j : Fin 7) (i : Fin 8) : ℝ :=
  if i = 7 then 1 else if i = j.castSucc then 3 else 2

theorem mixed_eight_exact {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)
    {P : Fin 8 → Plane F} (hc : ∀ j, Curve (point H) (P j) (curves8 j) (degrees8 j))
    {T : Matrix (Fin 3) (Fin 3) F} (he : P 7 = linSubst T Q)
    (h0 : eval (basePoint 2) (linSubst T Q) ≠ 0)
    (A : Fin 7 → Fin 2 → Matrix (Fin 3) (Fin 3) F)
    (hd : ∀ j, ((linearPencil (A j)).map (eval (point H 7))).rank = 1)
    (hp : ∀ j i, i ≠ 7 → i ≠ j.castSucc → ((linearPencil (A j)).map (eval (point H i))).rank ≤ 2) :
    (fun _ => 23/37) ∈ inst.R_lin_single 37 ∧ inst.R_Z_lin_star = 23/37 := by
  let L : Fin 8 ⊕ Fin 7 → ℕ := Sum.elim (fun _ => 2) (fun _ => 3)
  let a : Fin 8 ⊕ Fin 7 → Fin 8 → ℝ := Sum.elim (fun _ => conicRanks 7) tripleRanks
  have hb (b : Fin 8 ⊕ Fin 7) : (fun i => a b i / (L b:ℝ)) ∈ inst.R_lin_single (L b) := by
    rcases b with j|j
    · have hh : Curve (point H) (linSubst T Q) (omitted 7) 2 := by
        rw [← he,show omitted (7:Fin 8) = curves8 7 by decide]
        exact hc 7
      exact conic_block H h0 hh
    · apply square_achieves H (by decide) (A j)
      intro i
      apply div_le_div_of_nonneg_right _ (by simp [L])
      change _ ≤ tripleRanks j i
      by_cases h : i = 7
      · subst i;simp [hd,tripleRanks]
      by_cases h' : i = j.castSucc
      · rw [tripleRanks,if_neg h,if_pos h']
        exact_mod_cast Matrix.rank_le_height ((linearPencil (A j)).map (eval (point H i)))
      · rw [tripleRanks,if_neg h,if_neg h']
        exact_mod_cast hp j i h h'
  have ht (i : Fin 8) : ∑ j, a j i = 23 := by
    rw [Fintype.sum_sum_type]
    fin_cases i <;> norm_num [a,conicRanks,tripleRanks,Fin.sum_univ_succ]
  have hh : (fun _ => 23/37) ∈ inst.R_lin_single 37 := by
    have hw := stack_many L a hb Finset.univ Finset.univ_nonempty
    simp only [ht] at hw
    norm_num [Fintype.sum_sum_type,L] at hw
    exact hw
  exact ⟨hh,attained hh (mixed_eight H hc).2 (by decide)⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
