import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Auxiliary

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M : ℕ}
    {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)

/-- Seven cyclic translates of four consecutive points and the outsider. -/
def cover (j : Fin 7) (i : Fin 8) : ℕ :=
  if i = 7 ∨ (i.val+j.val)%7 < 4 then 1 else 0

theorem mixed_base {P : Plane F}
    (hc : Curve (point H) P (omitted 7) 2) (ho : eval (basePoint 2) P = 0) :
    5/7 ≤ inst.R_Z_lin_star := by
  have hh := weighted_symmetric H _ _ (by decide) (through_base H hc ho)
  rw [show ∑ i, omitted (7:Fin 8) i = 7 by decide] at hh
  norm_num at hh ⊢;exact hh

theorem mixed_base_exact (ha : Arc (point H)) (hs : Secants H) {P : Plane F}
    (hc : Curve (point H) P (omitted 7) 2) (ho : eval (basePoint 2) P = 0)
    (hav : ∀ j, ∀ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 →
      (∀ i, cover j i = 1 → eval (point H i) (linSubst T Q) = 0) →
      eval (basePoint 2) (linSubst T Q) ≠ 0) :
    (fun _ => 5/7) ∈ inst.R_lin_single 14 ∧ inst.R_Z_lin_star = 5/7 := by
  have he (j : Fin 7) := auxiliary H ha hs (by decide) hc (cover j)
    (by revert j;decide) (by revert j;decide) (by revert j;decide)
  choose T ht hr using he
  let a (j : Fin 7) (i : Fin 8) : ℝ := 2-cover j i
  have hl (j : Fin 7) : (fun i => a j i / (2:ℕ)) ∈ inst.R_lin_single 2 := by
    have h (i : Fin 8) (hi : cover j i = 1) :=
      (mvPolyMult_pos_iff (hr j).ne).mp (by rw [(hr j).profile,hi])
    rw [Nat.cast_ofNat]
    apply split_single H _ (hav j _ (ht j) h)
    intro i
    rcases (show ∀ j i, cover j i = 0 ∨ cover j i = 1 by decide) j i with h0|h1
    · exact Or.inl (by simp [a,h0])
    · exact Or.inr ⟨by norm_num [a,h1],h i h1⟩
  have hu : (fun i => (∑ j, a j i)/14) ∈ inst.R_lin_single 14 := by
    simpa [show (7:ℝ)*2 = 14 by norm_num] using
      stack_many (fun _ => 2) a hl Finset.univ Finset.univ_nonempty
  have hw : (fun _ => 5/7) ∈ inst.R_lin_single 14 := by
    obtain ⟨r,hr',hle⟩ := hu
    refine ⟨r,hr',fun i => (hle i).trans ?_⟩
    have hh : 4 ≤ ∑ j, cover j i := by revert i; decide
    have he : (4:ℝ) ≤ ((∑ j, cover j i : ℕ):ℝ) := by exact_mod_cast hh
    simp only [a,Finset.sum_sub_distrib,← Nat.cast_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num at he ⊢;linarith
  exact ⟨hw,attained hw (mixed_base H hc ho) (by decide)⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
