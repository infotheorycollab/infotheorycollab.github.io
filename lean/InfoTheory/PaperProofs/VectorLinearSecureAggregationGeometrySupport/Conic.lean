import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ArcRates

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {K M : ℕ}

lemma conic_factor {Q : Plane F} {p : Fin K → Fin 3 → F}
    (hQ : Curve p Q (fun _ => 1) 2)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    ∃ s : ℕ, 2*s ≤ L ∧ (0 < s → Q ∣ P) ∧
      (∀ i, mvPolyMult P (p i) ≤ L-s) ∧
      ∑ i, (mvPolyMult P (p i) - s) ≤ 2*(L-2*s) := by
  induction L using Nat.strong_induction_on generalizing P with
  | ind L ih =>
    by_cases hd : Q ∣ P
    · obtain ⟨R,hl,h2,rfl,hr,hh⟩ := divide p hQ hP hL hd
      obtain ⟨s,hs,_,hu,ht⟩ := ih _ hl R hr hh
      refine ⟨s+1,by omega,fun _ => dvd_mul_right _ _,fun i => ?_,?_⟩
      · rw [mvPolyMult_mul hQ.ne hr,hQ.profile]
        have := hu i
        omega
      · simp_rw [mvPolyMult_mul hQ.ne hr,hQ.profile,Nat.add_comm 1,Nat.add_sub_add_right]
        exact ht.trans_eq (by congr 1; omega)
    · refine ⟨0,by omega,by omega,fun i => ?_,?_⟩
      · rw [Nat.sub_zero]
        exact (mvPolyMult_le_totalDegree hP).trans_eq (hL.totalDegree hP)
      · simpa using hQ.bezout P L hP hL hd

def conicSet (K : ℕ) (onCurve : Prop) : Set (Fin K → ℝ) :=
  {R | ∃ t : ℝ, t ∈ Set.Icc 0 (1/2) ∧ (onCurve → t = 0) ∧ (∀ i, t ≤ R i) ∧
    ∑ i, max 0 (1-R i-t) ≤ 2*(1-2*t)}

lemma conic_closed (onCurve : Prop) : IsClosed (conicSet K onCurve) := by
  let T := Set.Icc (0:ℝ) (1/2)
  let S : Set ((Fin K → ℝ) × T) :=
    {x | (onCurve → (x.2:ℝ) = 0) ∧ (∀ i, (x.2:ℝ) ≤ x.1 i) ∧
      ∑ i, max 0 (1-x.1 i-(x.2:ℝ)) ≤ 2*(1-2*(x.2:ℝ))}
  have he : conicSet K onCurve = Prod.fst '' S := by
    ext R
    constructor
    · rintro ⟨t,ht,h⟩
      exact ⟨(R,⟨t,ht⟩),h,rfl⟩
    · rintro ⟨⟨R,t⟩,h,rfl⟩
      exact ⟨t,t.property,h⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  simp only [S,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
    (IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop))
      (isClosed_le (by fun_prop) (by fun_prop)))

variable [Fintype F] [DecidableEq F] {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

lemma conic_outer {Q : Plane F} (hQ : Curve (point H) Q (fun _ => 1) 2) :
    inst.R_lin ⊆ conicSet K (eval (basePoint 2) Q = 0) := by
  refine closure_minimal ?_ (conic_closed _)
  intro R h
  obtain ⟨L,hr⟩ := Set.mem_iUnion.mp h
  obtain ⟨P,hP,hL,hl,he,hd⟩ := single_deficit H hr
  obtain ⟨s,hs,hf,hu,ht⟩ := conic_factor hQ L P hP hL
  have hl' : (0:ℝ) < L := Nat.cast_pos.mpr hl
  have hs' : (2:ℝ)*s ≤ L := by exact_mod_cast hs
  refine ⟨(s:ℝ)/L,⟨by positivity,(div_le_iff₀ hl').mpr (by linarith)⟩,?_,?_,?_⟩
  · intro hz
    have hsz : s = 0 := by
      by_contra hn
      obtain ⟨g,rfl⟩ := hf (Nat.pos_of_ne_zero hn)
      rw [map_mul,hz,zero_mul] at he
      exact zero_ne_one he
    simp [hsz]
  · intro i
    have hh := (mul_le_mul_of_nonneg_left (le_max_right _ _) hl'.le).trans (hd i)
    have hle : (mvPolyMult P (point H i) : ℝ) ≤ (L:ℝ)-s := by
      rw [← Nat.cast_sub (show s ≤ L by omega)]
      exact_mod_cast hu i
    apply (div_le_iff₀ hl').mpr
    nlinarith
  · apply le_of_mul_le_mul_left _ hl'
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, ((mvPolyMult P (point H i) - s : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_max_of_nonneg _ _ hl'.le]
        refine max_le (by simp) ?_
        have hh := (mul_le_mul_of_nonneg_left (le_max_right _ _) hl'.le).trans (hd i)
        rw [mul_sub,mul_div_cancel₀ _ hl'.ne']
        by_cases hm : s ≤ mvPolyMult P (point H i)
        · rw [Nat.cast_sub hm]; linarith
        · have hlm : (mvPolyMult P (point H i) : ℝ) ≤ s := by exact_mod_cast (show mvPolyMult P (point H i) ≤ s by omega)
          exact (sub_nonpos.mpr (hh.trans hlm)).trans (Nat.cast_nonneg _)
      _ ≤ ((2*(L-2*s) : ℕ):ℝ) := by exact_mod_cast ht
      _ = _ := by rw [Nat.cast_mul,Nat.cast_sub hs]; push_cast; field_simp

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
