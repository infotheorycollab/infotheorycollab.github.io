import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Intersections
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.MixedExact

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds ConicModel VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K M : ℕ}

theorem smooth_rates {I : VLSAInstance F M 1 K} (H : AdaptedBasis I 2)
    (hx : ∀ i, point H i ≠ 0) (hs : Separate (point H))
    {P : Plane F} (hp : P.IsHomogeneous 3) (hi : Irreducible P) (hk : 9 ≤ K)
    (hm : ∀ i,mvPolyMult P (point H i) = 1) :
    ((∀ R ∈ I.R_lin, 2*(K:ℝ)/3 ≤ ∑ i,R i) ∧ 2/3 ≤ I.R_Z_lin_star) ∧
    (eval (basePoint 2) P = 0 → (∀ R ∈ I.R_lin, (K:ℝ)-3 ≤ ∑ i,R i) ∧
      1-3/(K:ℝ) ≤ I.R_Z_lin_star) := by
  have hc := curve hx hs hp hi (by decide)
  rw [show profile (point H) P = fun _ => 1 from funext hm] at hc
  refine ⟨cubic_rates H hk hc,fun h0 => ?_⟩
  have hb (R) (hr : R ∈ I.R_lin) : (K:ℝ)-3 ≤ ∑ i,R i := by
    have hh := through_base H hc h0 R hr
    simp only [Nat.cast_one,one_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    norm_num at hh; linarith
  exact ⟨hb,symm_bound H 3 (by omega) hb⟩

theorem free_seven {I : VLSAInstance F M 1 7} (H : AdaptedBasis I 2)
    (ha : Arc (point H)) (hs : Secants H) (hf : ConicFree (point H)) :
    (∀ R ∈ I.R_lin, 13/3 ≤ ∑ i,R i) ∧ 13/21 ≤ I.R_Z_lin_star ∧
      9/14 ≤ I.R_Z_lin_cap 2 := by
  choose Q hq hc using fun j => seven_exists (secants_ne H hs (by decide))
    (secants_sep H hs) ha (free_admits hf j)
  exact ⟨(seven_rates H hc).1,(seven_rates H hc).2,seven_cap H hc⟩

theorem free_seven_exact {I : VLSAInstance F M 1 7} (H : AdaptedBasis I 2)
    (ha : Arc (point H)) (hs : Secants H) (hf : ConicFree (point H))
    (Q : Fin 7 → Plane F) (hh : ∀ j,(Q j).IsHomogeneous 3)
    (h0 : ∀ j,eval (basePoint 2) (Q j) = 1)
    (hm : ∀ j i,(if i=j then 2 else 1) ≤ mvPolyMult (Q j) (point H i))
    (ht : ∀ j,Cubic.Transverse (Q j) (point H j))
    (hp : ∀ j,point H j 1 ≠ 0 ∨ point H j 2 ≠ 0) :
    (fun _ => 13/21) ∈ I.R_lin_single 21 ∧ I.R_Z_lin_star = 13/21 := by
  refine seven_exact H (Q:=Q) (fun j => ?_) (fun j => ?_)
  · have hn : Q j ≠ 0 := by intro hz;have := h0 j;simp [hz] at this
    exact (seven_curve (secants_ne H hs (by decide)) (secants_sep H hs) ha (free_admits hf j)
      hn (hh j) (hm j)).2
  obtain ⟨A,_,hd,hr⟩ := Cubic.double_pencil (hh j) (h0 j) (hp j)
    (by simpa using hm j j) (ht j)
  exact ⟨A,hd,hr⟩

variable {x : Fin 8 → Fin 3 → F} (hx : ∀ i,x i ≠ 0) (hs : Separate x) (ha : Arc x)
  {Q : Plane F} (hc : Curve x Q (omitted 7) 2)

include hx hs ha hc in
theorem missing (j : Fin 7) :
    ∃ P : Plane F, Curve x P (curves8 j.castSucc) 3 := by
  let f : Fin 7 → Fin 8 := j.castSucc.succAbove
  let y (i) := x (f i)
  have hi : Function.Injective f := Fin.succAbove_right_injective
  have he : ∀ i,omitted 7 (f i) = omitted 6 i :=
    (by decide : ∀ k : Fin 7, ∀ i,omitted 7 (k.castSucc.succAbove i) = omitted 6 i) j
  have hy : ∀ i,y i ≠ 0 := fun i => hx _
  have hsep : Separate y := fun _ _ h => hs _ _ (hi.ne h)
  have harc : Arc y := fun _ _ _ a b c => ha _ _ _ (hi.ne a) (hi.ne b) (hi.ne c)
  have hcy : Curve y Q (omitted 6) 2 := by
    refine ⟨hc.pos,hc.ne,hc.hom,fun i => (hc.profile _).trans (he i),?_⟩
    intro P D hn hh hd
    have hb := hc.bezout P D hn hh hd
    rw [Fin.sum_univ_succAbove _ j.castSucc] at hb
    simp_rw [← he]
    exact (Nat.le_add_left _ _).trans hb
  obtain ⟨P,hP,hc'⟩ := seven_exists hy hsep harc (mixed_admits hy hsep hcy)
  have hd : ¬ Q ∣ P := by
    rintro ⟨A,hA⟩
    have hn : A ≠ 0 := fun h => hP.ne_zero (by rw [hA,h,mul_zero])
    rcases hP.isUnit_or_isUnit hA with hu|hu
    · have he := (hu.map (eval (x 0))).ne_zero
      exact he ((mvPolyMult_pos_iff hc.ne).mp (by rw [hc.profile];decide))
    obtain ⟨B,hB⟩ := hu.exists_right_inv
    have hb : B ≠ 0 := by intro h;simp [h] at hB
    have ht := totalDegree_mul_eq hn hb
    rw [hB,totalDegree_one] at ht
    have hs' := hc'.hom.totalDegree hP.ne_zero
    rw [hA,totalDegree_mul_eq hc.ne hn,hc.hom.totalDegree hc.ne] at hs'
    omega
  have hz := hc.bezout _ _ hP.ne_zero hc'.hom hd
  rw [Fin.sum_univ_succAbove _ j.castSucc] at hz
  have hrest : ∑ i, omitted 7 (j.castSucc.succAbove i) *
      mvPolyMult P (x (j.castSucc.succAbove i)) = 6 := by
    change ∑ i,omitted 7 (f i)*mvPolyMult P (y i) = 6
    simp_rw [he,hc'.profile]
    decide
  rw [hrest,show omitted 7 j.castSucc = 1 from (by decide : ∀ k : Fin 7, omitted 7 k.castSucc = 1) j] at hz
  have hm : profile x P = curves8 j.castSucc := by
    ext k
    by_cases hk : k = j.castSucc
    · rw [hk];unfold profile curves8;rw [if_pos rfl];omega
    obtain ⟨i,rfl⟩ := (by decide : ∀ j : Fin 7, ∀ k : Fin 8, k ≠ j.castSucc →
      ∃ i,j.castSucc.succAbove i = k) j k hk
    exact (hc'.profile i).trans ((by decide : ∀ j : Fin 7, ∀ i : Fin 7,
      (if i=6 then 2 else 1) = curves8 j.castSucc (j.castSucc.succAbove i)) j i)
  exact ⟨P,by rw [← hm];exact curve hx hs hc'.hom hP (by decide)⟩

theorem mixed_eight_bound {I : VLSAInstance F M 1 8} (H : AdaptedBasis I 2)
    (ha : Arc (point H)) (hs : Secants H) {Q : Plane F}
    (hc : Curve (point H) Q (omitted 7) 2) :
    (∀ R ∈ I.R_lin, 23 ≤ 9*R 7 + 4*∑ i : Fin 7,R i.castSucc) ∧
      23/37 ≤ I.R_Z_lin_star := by
  have h (j : Fin 8) : ∃ P, Curve (point H) P (curves8 j) (degrees8 j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact ⟨Q,by rw [show curves8 (Fin.last 7) = omitted 7 from funext (by decide)];exact hc⟩
    · rw [show degrees8 k.castSucc = 3 from (by decide : ∀ k : Fin 7,degrees8 k.castSucc=3) k]
      exact missing (secants_ne H hs (by decide)) (secants_sep H hs) ha hc k
  choose P hp using h
  exact mixed_eight H hp

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
