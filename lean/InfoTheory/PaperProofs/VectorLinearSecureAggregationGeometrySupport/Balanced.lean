import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicRegion
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Caps

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K M : ℕ}
    {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

lemma stack_many {ι : Type} (L : ι → ℕ) (a : ι → Fin K → ℝ)
    (ha : ∀ j, (fun i => a j i / L j) ∈ inst.R_lin_single (L j))
    (s : Finset ι) (hs : s.Nonempty) :
    (fun i => (∑ j ∈ s, a j i) / (∑ j ∈ s, (L j:ℝ))) ∈ inst.R_lin_single (∑ j ∈ s, L j) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using ha j
  | cons j s hj _ ih =>
    obtain ⟨_,⟨u,hu,rfl⟩,hle⟩ := ha j
    obtain ⟨_,⟨v,hv,rfl⟩,hle'⟩ := ih
    obtain ⟨w,hw,hw'⟩ := (R_lin_structure inst).2.2 u hu v hv
    simp only [Finset.sum_cons]
    refine ⟨_,⟨w,hw,rfl⟩,fun i => ?_⟩
    have hl : (0:ℝ) < L j := Nat.cast_pos.mpr u.hL
    have hl' : (0:ℝ) < ∑ j ∈ s, (L j:ℝ) := by exact_mod_cast v.hL
    have ht := hw' i
    push_cast at ht
    refine ht.trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (hle i) (by positivity))
      (mul_le_mul_of_nonneg_left (hle' i) (by positivity))).trans_eq ?_
    dsimp only
    field_simp
    <;> ring

lemma balanced {n D : ℕ} (hn : 0 < n) (a : Fin n → Fin K → ℝ) (b : ℝ)
    (ha : ∀ j, (fun i => a j i / D) ∈ inst.R_lin_single D)
    (hb : ∀ i, ∑ j, a j i = b) :
    (fun _ => b / ((n*D:ℕ):ℝ)) ∈ inst.R_lin_single (n*D) := by
  letI : NeZero n := ⟨hn.ne'⟩
  simpa [hb] using stack_many (fun _ => D) a ha Finset.univ Finset.univ_nonempty

lemma attained {L : ℕ} {r : ℝ} (h : (fun _ => r) ∈ inst.R_lin_single L)
    (hl : r ≤ inst.R_Z_lin_star) (hne : 0 < K) :
    inst.R_Z_lin_star = r := by
  have hn : BddBelow {t : ℝ | (fun _ => t) ∈ inst.R_lin} := by
    refine ⟨0,fun t ht => ?_⟩
    have hu : inst.R_lin ⊆ {R : Fin K → ℝ | 0 ≤ R ⟨0,hne⟩} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (continuous_apply _))
      intro R hr
      obtain ⟨ℓ,_,⟨s,_,rfl⟩,hle⟩ := Set.mem_iUnion.mp hr
      refine le_trans ?_ (hle _)
      unfold DetSection.coordEntropyVec Hq
      exact div_nonneg (div_nonneg (H2_nonneg _ _) (log2_pos_of_two_le Fintype.one_lt_card).le)
        (Nat.cast_nonneg _)
    exact hu ht
  exact le_antisymm (csInf_le hn (subset_closure (Set.mem_iUnion.mpr ⟨L,h⟩))) hl

lemma conic_single {Q : Plane F} (hodd : Odd (Fintype.card F))
    (hQ : Q.IsHomogeneous 2) (h0 : eval (basePoint 2) Q = 1) (hs : IsSmoothAtFqPoints Q)
    (hp : ∀ i, point H i ≠ 0) (m : Fin K → ℝ)
    (hm : ∀ i, m i = 2 ∨ m i = 1 ∧ eval (point H i) Q = 0) :
    (fun i => m i / 2) ∈ inst.R_lin_single 2 := by
  obtain ⟨A,_,ha⟩ := thm_syzygy_c_conic_odd hodd Q hQ h0 hs
  apply square_achieves H (by decide) A
  intro i
  rcases hm i with hh|⟨hh,he⟩
  · have hr := Matrix.rank_le_height ((linearPencil A).map (eval (point H i)))
    rw [hh,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (by norm_num)
  · rw [ha _ (hp i) he,hh]; norm_num

theorem six_exact {inst : VLSAInstance F M 1 6} (H : AdaptedBasis inst 2)
    {Q : Fin 6 → Plane F} (hodd : Odd (Fintype.card F))
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 0 else 1) 2)
    (h0 : ∀ j, eval (basePoint 2) (Q j) = 1) (hs : ∀ j, IsSmoothAtFqPoints (Q j))
    (hp : ∀ i, point H i ≠ 0) :
    (fun _ => 7/12) ∈ inst.R_lin_single 12 ∧ inst.R_Z_lin_star = 7/12 := by
  let a (j i : Fin 6) : ℝ := if i = j then 2 else 1
  have ha (j : Fin 6) : (fun i => a j i / (2:ℕ)) ∈ inst.R_lin_single 2 := by
    rw [Nat.cast_ofNat]
    apply conic_single H hodd (hQ j).hom (h0 j) (hs j) hp
    intro i
    by_cases hij : i = j
    · exact Or.inl (if_pos hij)
    · exact Or.inr ⟨if_neg hij,(mvPolyMult_pos_iff (hQ j).ne).mp (by rw [(hQ j).profile,if_neg hij])⟩
  have hb (i : Fin 6) : ∑ j, a j i = 7 := by
    fin_cases i <;> norm_num [a,Fin.sum_univ_succ]
  have he : (fun _ => 7/12) ∈ inst.R_lin_single 12 := by
    simpa using balanced (by decide) a 7 ha hb
  exact ⟨he,attained he (six_rates H hQ).2 (by decide)⟩

theorem seven_exact {inst : VLSAInstance F M 1 7} (H : AdaptedBasis inst 2)
    {Q : Fin 7 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 2 else 1) 3)
    (hpen : ∀ j, ∃ A : Fin 2 → Matrix (Fin 3) (Fin 3) F,
      ((linearPencil A).map (eval (point H j))).rank = 1 ∧
      ∀ p, eval p (Q j) = 0 → ((linearPencil A).map (eval p)).rank ≤ 2) :
    (fun _ => 13/21) ∈ inst.R_lin_single 21 ∧ inst.R_Z_lin_star = 13/21 := by
  let a (j i : Fin 7) : ℝ := if i = j then 1 else 2
  have ha (j : Fin 7) : (fun i => a j i / (3:ℕ)) ∈ inst.R_lin_single 3 := by
    obtain ⟨A,hj,hr⟩ := hpen j
    apply square_achieves H (by decide) A
    intro i
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases hij : i = j
    · subst i; simp [a,hj]
    · have he := hr (point H i) ((mvPolyMult_pos_iff (hQ j).ne).mp
        (by rw [(hQ j).profile,if_neg hij]))
      unfold a; rw [if_neg hij]; exact_mod_cast he
  have hb (i : Fin 7) : ∑ j, a j i = 13 := by
    fin_cases i <;> norm_num [a,Fin.sum_univ_succ]
  have he : (fun _ => 13/21) ∈ inst.R_lin_single 21 := by
    simpa using balanced (by decide) a 13 ha hb
  exact ⟨he,attained he (seven_rates H hQ).2 (by decide)⟩

theorem eight_exact {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)
    {Q : Fin 8 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 3 else 2) 6)
    (hpen : ∀ j, ∃ A : Fin 2 → Matrix (Fin 6) (Fin 6) F,
      ∀ p : Fin 3 → F, p ≠ 0 →
        6 - ((linearPencil A).map (eval p)).rank = mvPolyMult (Q j) p)
    (hp : ∀ i, point H i ≠ 0) :
    (fun _ => 31/48) ∈ inst.R_lin_single 48 ∧ inst.R_Z_lin_star = 31/48 := by
  let a (j i : Fin 8) : ℝ := if i = j then 3 else 4
  have ha (j : Fin 8) : (fun i => a j i / (6:ℕ)) ∈ inst.R_lin_single 6 := by
    obtain ⟨A,hr⟩ := hpen j
    apply square_achieves H (by decide) A
    intro i
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he := hr _ (hp i)
    rw [(hQ j).profile] at he
    unfold a
    split <;> split_ifs at he <;> first | contradiction | exact_mod_cast (by omega : ((linearPencil A).map (eval (point H i))).rank ≤ 3) | exact_mod_cast (by omega : ((linearPencil A).map (eval (point H i))).rank ≤ 4)
  have hb (i : Fin 8) : ∑ j, a j i = 31 := by
    fin_cases i <;> norm_num [a,Fin.sum_univ_succ]
  have he : (fun _ => 31/48) ∈ inst.R_lin_single 48 := by
    simpa using balanced (by decide) a 31 ha hb
  exact ⟨he,attained he (eight_rates H hQ).2 (by decide)⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
