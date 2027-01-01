import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SixConics
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FivePoints

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 2200000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M K : ℕ}

def augmented {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2) :
    Fin (K+1) → Fin 3 → F := Fin.cons (basePoint 2) (point H)

lemma augmented_split {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)
    (hs : Secants H) (hk : 2 ≤ K) {T : Matrix (Fin 3) (Fin 3) F} (ht : T.det ≠ 0)
    {m : Fin K → ℕ} (hm : ∀ i, (m i = 1 ∧ eval (point H i) (linSubst T Q) = 0) ∨
      (m i = 0 ∧ eval (point H i) (linSubst T Q) ≠ 0))
    (ho : eval (basePoint 2) (linSubst T Q) = 0) :
    Curve (augmented H) (linSubst T Q) (Fin.cons 1 m) 2 := by
  have hne (i : Fin K) : ∃ v, H.H2 i v ≠ 0 := by
    have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.mpr hk
    by_contra! hz
    obtain ⟨j,hj⟩ := exists_ne i
    have h := hs i j hj.symm
    simp [hz] at h
  refine split_image ?_ ?_ ht _ ?_
  · intro i
    refine Fin.cases ?_ (secants_ne H hs hk) i
    exact Function.ne_iff.mpr ⟨0,by simp [augmented,basePoint]⟩
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp
    · rename_i j
      obtain ⟨v,hv⟩ := hne j
      exact fun _ => ⟨0,v.succ,by simpa [augmented,basePoint,point] using hv⟩
    · rename_i i
      obtain ⟨v,hv⟩ := hne i
      exact fun _ => ⟨v.succ,0,by simpa [augmented,basePoint,point] using hv⟩
    · rename_i i j
      exact fun h => secants_sep H hs i j (fun he => h (congrArg Fin.succ he))
  · intro i
    exact Fin.cases (Or.inl ⟨rfl,ho⟩) hm i

variable {inst : VLSAInstance F M 1 6} (H : AdaptedBasis inst 2)

lemma omission (ha : Arc (point H)) (j : Fin 6) :
    ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧
      ∀ i, i ≠ j → eval (point H i) (linSubst T Q) = 0 := by
  have hx : Arc (fun i => point H (j.succAbove i)) := by
    intro a b c hab hac hbc
    exact ha _ _ _ (Fin.succAbove_right_injective.ne hab)
      (Fin.succAbove_right_injective.ne hac) (Fin.succAbove_right_injective.ne hbc)
  obtain ⟨T,ht,he⟩ := five_points hx
  refine ⟨T,ht,fun i hi => ?_⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
  exact he k

/-- A non-conic six-arc has one of two values. Each of the six conics
is constructed from the arc. The incidence test is performed on these forms. -/
theorem six_class (ha : Arc (point H)) (hs : Secants H)
    (hn : ∀ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 → ¬∀ i,
      eval (point H i) (linSubst T Q) = 0) :
    ∃ T : Fin 6 → Matrix (Fin 3) (Fin 3) F, (∀ j, (T j).det ≠ 0) ∧
      (∀ i j, eval (point H i) (linSubst (T j) Q) = 0 ↔ i ≠ j) ∧
      ((∀ j, eval (basePoint 2) (linSubst (T j) Q) ≠ 0) →
        (∀ R ∈ inst.R_lin, 7/2 ≤ ∑ i, R i) ∧
        (fun _ => 7/12) ∈ inst.R_lin_single 12 ∧ inst.R_Z_lin_star = 7/12) ∧
      (∀ j, eval (basePoint 2) (linSubst (T j) Q) = 0 →
        (∀ k, k ≠ j → eval (basePoint 2) (linSubst (T k) Q) ≠ 0) ∧
        (∀ R ∈ inst.R_lin, 3 ≤ ∑ i ∈ Finset.univ.erase j, R i) ∧
        sixBoundary j ∈ inst.R_lin_single 10 ∧ inst.R_Z_lin_star = 3/5) := by
  choose T ht he using omission H ha
  let P (j : Fin 6) := linSubst (T j) Q
  have hd (j : Fin 6) : eval (point H j) (P j) ≠ 0 := by
    intro h
    exact hn _ (ht j) (fun i => if hi : i = j then hi.symm ▸ h else he j i hi)
  have hm (j i : Fin 6) : (sixProfile j i = 1 ∧ eval (point H i) (P j) = 0) ∨
      (sixProfile j i = 0 ∧ eval (point H i) (P j) ≠ 0) := by
    by_cases hij : i = j
    · subst i; exact Or.inr ⟨by simp [sixProfile],hd _⟩
    exact Or.inl ⟨by simp [sixProfile,hij],he _ _ hij⟩
  have hc (j : Fin 6) := split_image (secants_ne H hs (by decide)) (secants_sep H hs)
    (ht j) _ (hm j)
  have hp (j : Fin 6) (ho : eval (basePoint 2) (P j) ≠ 0) :
      (fun i => sixRank j i / (2:ℕ)) ∈ inst.R_lin_single 2 := by
    rw [Nat.cast_ofNat]
    apply split_single H _ ho
    intro i
    by_cases hij : i = j
    · exact Or.inl (if_pos hij)
    exact Or.inr ⟨if_neg hij,he _ _ hij⟩
  refine ⟨T,ht,fun i j => ⟨fun h hij => ?_,he _ _⟩,six_avoids H hc hp,fun j hj => ?_⟩
  · subst i;exact hd _ h
  have hu (k : Fin 6) (hk : k ≠ j) : eval (basePoint 2) (P k) ≠ 0 := by
    intro ho
    have a := augmented_split H hs (by decide) (ht j) (hm j) hj
    have b := augmented_split H hs (by decide) (ht k) (hm k) ho
    have hnd : ¬ P j ∣ P k := by
      rintro ⟨g,hg⟩
      exact hd k (by rw [hg,map_mul,show eval (point H k) (P j) = 0 from he _ _ hk,zero_mul])
    have hh := a.bezout _ _ b.ne b.hom hnd
    simp_rw [b.profile] at hh
    have hl : 5 ≤ ∑ i : Fin 7, (Fin.cons 1 (sixProfile j) i) * (Fin.cons 1 (sixProfile k) i) := by
      fin_cases j <;> fin_cases k <;> decide
    exact absurd (hl.trans hh) (by decide)
  exact ⟨hu,six_meets H hc hp j hj hu⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
