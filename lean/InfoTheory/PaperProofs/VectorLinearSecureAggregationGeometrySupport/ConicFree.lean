import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SixClass

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M K : ℕ}

def ConicFree (x : Fin K → Fin 3 → F) : Prop :=
  ∀ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 →
    (Finset.univ.filter fun i => eval (x i) (linSubst T Q) = 0).card ≤ 5

lemma through_five {x : Fin K → Fin 3 → F} (ha : Arc x) (S : Finset (Fin K)) (hs : S.card = 5) :
    ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧
      ∀ i ∈ S, eval (x i) (linSubst T Q) = 0 := by
  let e := S.equivFinOfCardEq hs
  let f (i : Fin 5) := (e.symm i).val
  have hf : Function.Injective f := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hh : Arc (fun i => x (f i)) := fun i j k a b c => ha _ _ _ (hf.ne a) (hf.ne b) (hf.ne c)
  obtain ⟨T,ht,he⟩ := five_points hh
  exact ⟨T,ht,fun i hi => by simpa [f] using he (e ⟨i,hi⟩)⟩

variable {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

lemma five_support (ha : Arc (point H)) (hs : Secants H) (hk : 2 ≤ K)
    (hf : ConicFree (point H)) (m : Fin K → ℕ) (hm : ∀ i, m i ≤ 1) (hc : ∑ i, m i = 5) :
    ∃ P, Curve (point H) P m 2 := by
  let S := Finset.univ.filter fun i => m i = 1
  have hS : S.card = 5 := by
    have he (i : Fin K) : (if m i = 1 then 1 else 0) = m i := by split <;> have := hm i <;> omega
    simpa [S,Finset.sum_filter,he] using (show ∑ _i ∈ S, 1 = 5 from by
      unfold S;rw [Finset.sum_filter];simpa only [he] using hc)
  obtain ⟨T,ht,he⟩ := through_five ha S hS
  have hh := Finset.eq_of_subset_of_card_le (show S ⊆
      Finset.univ.filter fun i => eval (point H i) (linSubst T Q) = 0 from
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he i hi⟩) ((hf _ ht).trans_eq hS.symm)
  refine ⟨_,split_image (secants_ne H hs hk) (secants_sep H hs) ht m (fun i => ?_)⟩
  by_cases h : m i = 1
  · exact Or.inl ⟨h,he i (by simp [S,h])⟩
  refine Or.inr ⟨by have := hm i;omega,fun hz => h ?_⟩
  exact (Finset.mem_filter.mp (show i ∈ S from hh.symm ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hz⟩)).2

/-- Cyclic translates of one five-subset suffice, since their incidence
matrix has constant row and column sums. -/
theorem free_rates (ha : Arc (point H)) (hs : Secants H) (hk : 7 ≤ K)
    (hf : ConicFree (point H)) :
    (∀ R ∈ inst.R_lin, 3*(K:ℝ)/5 ≤ ∑ i, R i) ∧ 3/5 ≤ inst.R_Z_lin_star := by
  letI : NeZero K := ⟨by omega⟩
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (show 5 ≤ (Finset.univ : Finset (Fin K)).card
    by simp;omega)
  let m (j i : Fin K) : ℕ := if i+j ∈ S then 1 else 0
  have hr (j : Fin K) : ∑ i, m j i = 5 := by
    rw [Fintype.sum_equiv (Equiv.addRight j) (m j) (fun i => if i ∈ S then 1 else 0)
      (fun _ => rfl)]
    simp [← Finset.sum_filter,hS]
  have hc (i : Fin K) : ∑ j, m j i = 5 := by simpa [m,add_comm] using hr i
  choose P hp using fun j => five_support H ha hs (by omega) hf (m j)
    (by intro i;unfold m;split <;> decide) (hr j)
  have hb := total_bound H (2*K/5) (by
    intro L R hR hL
    have hu := uniform_bound _ hp (a := 5) (b := 2*K) hc (by decide)
      (fun j => by rw [← Finset.mul_sum,hr];omega) (by rw [Fintype.card_fin];omega) L R hR hL
    have he : (5:ℝ)*∑ i, (mvPolyMult R (point H i):ℝ) ≤ 2*K*L := by exact_mod_cast hu
    linarith)
  have hz := symm_bound H (2*K/5) (by omega) hb
  have hpos : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  refine ⟨fun R hR => le_trans (by linarith) (hb R hR),le_trans ?_ hz⟩
  field_simp;linarith

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
