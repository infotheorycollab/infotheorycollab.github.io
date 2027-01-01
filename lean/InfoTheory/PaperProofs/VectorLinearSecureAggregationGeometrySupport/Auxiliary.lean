import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicFree

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M K : ℕ}
    {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

def omitted {K : ℕ} (j i : Fin K) : ℕ := if i = j then 0 else 1

lemma auxiliary (ha : Arc (point H)) (hs : Secants H) (hk : 2 ≤ K)
    {j : Fin K} {P : Plane F} (hc : Curve (point H) P (omitted j) 2)
    (m : Fin K → ℕ) (hm : ∀ i, m i ≤ 1) (h5 : ∑ i, m i = 5) (hj : m j = 1) :
    ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧ Curve (point H) (linSubst T Q) m 2 := by
  let S := Finset.univ.filter fun i => m i = 1
  have hS : S.card = 5 := by
    have he (i : Fin K) : (if m i = 1 then 1 else 0) = m i := by split <;> have := hm i <;> omega
    simpa using (show ∑ _i ∈ S, 1 = 5 from by
      unfold S;rw [Finset.sum_filter];simpa only [he] using h5)
  obtain ⟨T,ht,he⟩ := through_five ha S hS
  let R := linSubst T Q
  let n (i : Fin K) : ℕ := if eval (point H i) R = 0 then 1 else 0
  have hR := split_image (secants_ne H hs hk) (secants_sep H hs) ht n (fun i => by
    by_cases h : eval (point H i) R = 0
    · exact Or.inl ⟨if_pos h,h⟩
    exact Or.inr ⟨if_neg h,h⟩)
  have hle (i : Fin K) : m i ≤ n i := by
    by_cases h : m i = 1
    · rw [h];exact le_of_eq (if_pos (he i (by simp [S,h]))).symm
    have := hm i;omega
  have hn : ¬R ∣ P := by
    rintro ⟨g,hg⟩
    have h : eval (point H j) P = 0 := by
      rw [hg,map_mul,show eval (point H j) R = 0 from he j (by simp [S,hj]),zero_mul]
    have hp := (mvPolyMult_pos_iff hc.ne).mpr h
    simp [hc.profile,omitted] at hp
  have hb := hR.bezout _ _ hc.ne hc.hom hn
  simp_rw [hc.profile] at hb
  have hn' : ∑ i, n i ≤ 5 := by
    have ht' (i : Fin K) : n i * omitted j i = if i = j then 0 else n i := by
      simp [omitted,mul_ite]
    simp_rw [ht'] at hb
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hl : ∑ i ∈ Finset.univ.erase j, n i ≤ 4 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hb
      simp only [if_true,add_zero] at hb
      exact (Finset.sum_congr rfl fun i hi => (if_neg (Finset.mem_erase.mp hi).1).symm).trans_le hb
    have : n j ≤ 1 := by unfold n;split <;> decide
    omega
  have hm' : m = n := by
    ext i
    refine le_antisymm (hle i) (le_of_not_gt fun h => ?_)
    have he' := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i)
      ⟨i,Finset.mem_univ i,h⟩
    omega
  exact ⟨T,ht,hm'.symm ▸ hR⟩

theorem mixed_seven_bound {inst : VLSAInstance F M 1 7} (H : AdaptedBasis inst 2)
    (ha : Arc (point H)) (hs : Secants H) {P : Plane F}
    (hc : Curve (point H) P (omitted 6) 2) : 3/5 ≤ inst.R_Z_lin_star := by
  have he (j : Fin 15) := auxiliary H ha hs (by decide) hc (conics7 j)
    (by revert j;decide) (by revert j;decide) (by revert j;decide)
  choose T ht hr using he
  exact mixed_seven H hr

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
