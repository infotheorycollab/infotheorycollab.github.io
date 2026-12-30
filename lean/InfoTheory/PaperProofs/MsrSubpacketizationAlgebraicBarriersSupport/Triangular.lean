module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Graded
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section

/-! Triangular example. Elementary shears work even for small fields. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence
open Module Finset Matrix

variable {F : Type} [Field F] {k s : ℕ}

def lastCols (k s : ℕ) : Finset (Fin (k*(s+1))) :=
  univ.image (fun b => finProdFinEquiv (b,Fin.last s))

theorem col_mem (b : Fin k) (t : Fin (s+1)) :
    finProdFinEquiv (b,t) ∈ lastCols k s ↔ t = Fin.last s := by
  simp [lastCols,eq_comm]

theorem col_card (k s : ℕ) : (lastCols k s).card = k := by
  rw [lastCols,card_image_of_injective]
  · simp
  · intro b c h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem alt_eq (k : ℕ) : lastCols k 1 = alternate k := by
  ext i
  obtain ⟨⟨b,t⟩,rfl⟩ := (finProdFinEquiv (m := k) (n := 2)).surjective i
  rw [col_mem]
  simp [alternate,finProdFinEquiv,Fin.ext_iff]
  omega

def shear (F : Type) [Field F] (k : ℕ) (t : Fin s) :
    Matrix (Fin (k*(s+1))) (Fin (k*(s+1))) F :=
  Matrix.of fun i j =>
    let z := finProdFinEquiv.symm i
    if z.2 = t.castSucc ∧ j = finProdFinEquiv (z.1,Fin.last s) then 1 else 0

theorem shear_mem (t : Fin s) : shear F k t ∈ alg F (Fin (k*(s+1))) := by
  intro i j h
  obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [shear,Matrix.of_apply,Equiv.symm_apply_apply] at h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  exact Nat.add_le_add_right t.isLt.le _

theorem shear_apply (t : Fin s) (v : Fin (k*(s+1)) → F) (b : Fin k) (u : Fin (s+1)) :
    (shear F k t *ᵥ v) (finProdFinEquiv (b,u)) =
      if u = t.castSucc then v (finProdFinEquiv (b,Fin.last s)) else 0 := by
  simp only [Matrix.mulVec,dotProduct,shear,Matrix.of_apply,Equiv.symm_apply_apply]
  by_cases h : u = t.castSucc <;> simp [h]

theorem shear_sq (F : Type) [Field F] (k : ℕ) (t : Fin s) :
    shear F k t * shear F k t = 0 := by
  ext i j
  obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h := shear_apply t (fun a => shear F k t a j) b u
  change (shear F k t *ᵥ fun a => shear F k t a j) _ = 0
  rw [h]
  have hh : Fin.last s ≠ t.castSucc := Ne.symm (Fin.castSucc_ne_last t)
  simp only [shear,Matrix.of_apply,Equiv.symm_apply_apply]
  simp [hh]

def translate (F : Type) [Field F] (k : ℕ) (t : Fin (s+1)) : (alg F (Fin (k*(s+1))))ˣ :=
  Fin.cases 1 (fun u =>
    let y : alg F (Fin (k*(s+1))) := ⟨shear F k u,shear_mem u⟩
    have hz : y * y = 0 := Subtype.ext (shear_sq F k u)
    ⟨1+y,1-y,by rw [add_mul,mul_sub,mul_sub,hz,one_mul,one_mul,mul_one]; abel,
      by rw [sub_mul,one_mul,mul_add y,mul_one,hz]; abel⟩) t

theorem translate_unipotent (F : Type) [Field F] (k : ℕ) (t : Fin (s+1)) :
    (translate F k t).val - 1 = 0 ∨
    ((translate F k t).val - 1)^2 = 0 := by
  cases t using Fin.cases with
  | zero => left; simp [translate]
  | succ t =>
    right
    change (1 + (⟨shear F k t,shear_mem t⟩ : alg F _) - 1)^2 = _
    rw [add_sub_cancel_left,pow_two]
    exact Subtype.ext (shear_sq F k t)

def moved (F : Type) [Field F] (k s : ℕ) (t : Fin (s+1)) :=
  (coord F (lastCols k s)).map (act (translate F k t)).toLinearMap

theorem repair_full (F : Type) [Field F] (k s : ℕ) : (⨆ t, moved F k s t) = ⊤ := by
  let W := ⨆ t, moved F k s t
  have hh (b : Fin k) : Pi.single (finProdFinEquiv (b,Fin.last s)) (1:F) ∈ coord F (lastCols k s) := by
    intro i hi
    exact Pi.single_eq_of_ne (fun e : i = finProdFinEquiv (b,Fin.last s) => hi (e.symm ▸ (col_mem b _).mpr rfl)) _
  have he (b : Fin k) : Pi.single (finProdFinEquiv (b,Fin.last s)) (1:F) ∈ W := by
    apply le_iSup (moved F k s) 0
    exact ⟨_,hh b,act_one _⟩
  have hw (i : Fin (k*(s+1))) : Pi.single i (1:F) ∈ W := by
    obtain ⟨⟨b,t⟩,rfl⟩ := finProdFinEquiv.surjective i
    cases t using Fin.lastCases with
    | last => exact he b
    | cast t =>
      let v : Fin (k*(s+1)) → F := Pi.single (finProdFinEquiv (b,Fin.last s)) (1:F)
      have hv : v + shear F k t *ᵥ v ∈ W := by
        apply le_iSup (moved F k s) t.succ
        refine ⟨v, hh b, ?_⟩
        change ((1 : Matrix _ _ F) + shear F k t) *ᵥ v = _
        rw [Matrix.add_mulVec, Matrix.one_mulVec]
      have h' : shear F k t *ᵥ v = Pi.single (finProdFinEquiv (b,t.castSucc)) (1:F) := by
        funext j
        obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective j
        rw [shear_apply]
        simp [v,Pi.single_apply]
        split_ifs <;> grind
      rw [h'] at hv
      exact (W.add_mem_iff_right (he b)).mp hv
  apply top_unique
  intro x _
  have hx : x = ∑ i, x i • Pi.single i (1:F) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  exact W.sum_mem fun i _ => W.smul_mem _ (hw i)

theorem repair (F : Type) [Field F] (k s : ℕ) :
    translate F k (0 : Fin (s+1)) = 1 ∧
    iSupIndep (moved F k s) ∧ (⨆ t, moved F k s t) = ⊤ := by
  refine ⟨rfl,independent_of_full _ (repair_full F k s) ?_,repair_full F k s⟩
  have he (t : Fin (s+1)) : finrank F (moved F k s t) = k := by
    unfold moved
    rw [LinearEquiv.finrank_map_eq,coord_dim,col_card]
  simp [he,mul_comm]

theorem sum_triangular (k : ℕ) : 2 * (∑ i : Fin k, (i.val+1)) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [mul_add,ih]
    ring

theorem triangle_dim (F : Type) [Field F] (k : ℕ) :
    2 * finrank F (alg F (Fin k)) = k*(k+1) := by
  rw [alg_dim,count_by_col]
  have hh (j : Fin k) : #{i | i ≤ j} = j.val+1 := by
    rw [← Fin.card_Iic]
    congr 1
    ext
    simp
  simp_rw [hh]
  exact sum_triangular k

open scoped Classical in
theorem retained_last (i : Fin k) (s : ℕ) :
    #{x | retained (lastCols k s) x (finProdFinEquiv (i,Fin.last s))} = i.val+1 := by
  classical
  rw [← Fin.card_Iic i]
  symm
  apply card_bij (fun j _ => finProdFinEquiv (j,Fin.last s))
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_,fun _ => (col_mem j _).mpr rfl⟩
    have h : j.val ≤ i.val := (show j ≤ i from mem_Iic.mp hj)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  · intro j _ l _ e
    exact congrArg Prod.fst (finProdFinEquiv.injective e)
  · intro y hy
    obtain ⟨h,h'⟩ := (mem_filter.mp hy).2
    obtain ⟨⟨j,u⟩,rfl⟩ := finProdFinEquiv.surjective y
    obtain rfl := (col_mem j _).mp (h' ((col_mem i _).mpr rfl))
    refine ⟨j,mem_Iic.mpr ?_,rfl⟩
    change s+(s+1)*j.val ≤ s+(s+1)*i.val at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) (by omega)

open scoped Classical in
theorem triangular_drop (F : Type) [Field F] (k s : ℕ) :
    2 * finrank F (alg F (Fin (k*(s+1)))) =
      2 * finrank F (cut F (coord F (lastCols k s))) + s*k*(k+1) := by
  classical
  let U := lastCols k s
  let d : Fin (k*(s+1)) → ℕ := fun j => #{i | retained U i j}
  have he (j : Fin (k*(s+1))) : j.val+1 = d j + if j ∈ U then s*d j else 0 := by
    by_cases hj : j ∈ U
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      rw [ite_eq_left hj,show d _ = i.val+1 from retained_last i s]
      change s+(s+1)*i.val+1 = _
      ring
    · rw [ite_eq_right hj,add_zero,← Fin.card_Iic]
      unfold d
      congr 1
      ext i
      simp [retained,hj]
  have hk : ∑ j ∈ U, d j = ∑ i : Fin k, (i.val+1) := by
    unfold U lastCols
    rw [sum_image]
    · apply sum_congr rfl
      intro i _
      exact retained_last i s
    · exact fun i _ j _ hh => congrArg Prod.fst (finProdFinEquiv.injective hh)
  rw [triangle_dim,← sum_triangular,cut_dim,count_by_col]
  change 2 * (∑ j : Fin (k*(s+1)), (j.val+1)) = 2 * (∑ j, d j) + _
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter, show univ.filter (· ∈ U) = U by ext; simp,
    ← mul_sum,hk,mul_add]
  have h := sum_triangular k
  rw [show 2 * (s * ∑ i : Fin k, (i.val+1)) = s * (2 * ∑ i : Fin k, (i.val+1)) by ring,h]
  ring

theorem triangle_ratio (F : Type) [Field F] (s : ℕ) (hk : 0 < k) :
    (finrank F (cut F (coord F (lastCols k s))) : ℝ) / finrank F (alg F (Fin (k*(s+1)))) =
      1 - (s:ℝ)*(k+1)/((s+1)*(k*(s+1)+1)) := by
  let a := (finrank F (alg F (Fin (k*(s+1)))) : ℝ)
  let b := (finrank F (cut F (coord F (lastCols k s))) : ℝ)
  have h1 : 2*a = 2*b + (s:ℝ)*k*(k+1) := by unfold a b; exact_mod_cast triangular_drop F k s
  have h2 : 2*a = (k:ℝ)*(s+1)*(k*(s+1)+1) := by unfold a; exact_mod_cast triangle_dim F (k*(s+1))
  have ha : 0 < a := by have h : 0 < 2*a := by rw [h2];positivity
                        linarith
  change b/a = _
  apply (div_eq_iff ha.ne').mpr
  have h : (k:ℝ) ≠ 0 := by positivity
  rw [show a = (k:ℝ)*(s+1)*(k*(s+1)+1)/2 by linarith]
  field_simp
  linear_combination h2 - h1

open Filter Topology

theorem ratio_limit (F : Type) [Field F] (s : ℕ) :
    Tendsto (fun k : ℕ => (finrank F (cut F (coord F (lastCols k s))) : ℝ) /
      finrank F (alg F (Fin (k*(s+1))))) atTop
      (𝓝 ((((s:ℝ)+1)^2-(s+1)+1)/(s+1)^2)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he := (((hn.const_add 1).const_mul (s:ℝ)).div
    ((hn.const_add ((s:ℝ)+1)).const_mul ((s:ℝ)+1)) (by positivity)).const_sub 1
  rw [show 1 - (s:ℝ)*(1+0)/((s+1)*(s+1+0)) =
    ((s+1)^2-(s+1)+1)/(s+1)^2 by field_simp;ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  rw [triangle_ratio F s hn']
  simp only [Pi.div_apply]
  congr 1
  field_simp

variable {L : ℕ} {ι : Type}

theorem obstruction (hL : 3 ≤ L) (C : Family F (Fin L → F) ι s k) (S : Set ι) :
    ¬ ∀ x : Matrix (Fin L) (Fin L) F, x ∈ alg F (Fin L) ↔ C.Stabilizes S (action F (Fin L) x) := by
  intro he
  let z : Fin L := ⟨0,by omega⟩
  let o : Fin L := ⟨1,by omega⟩
  let t : Fin L := ⟨2,by omega⟩
  let E := fun i : Fin L => (Pi.single i 1 : Fin L → F)
  have move (i j : Fin L) (h : i ≤ j) (a : ι) (ha : a ∈ S) (v : Fin L → F)
      (hv : v ∈ C.H a) (hn : v j ≠ 0) : E i ∈ C.H a := by
    have hx : Matrix.single i j (v j)⁻¹ ∈ alg F (Fin L) := single_pattern _ _ _ h _
    have hm := (he _).mp hx a ha (Submodule.mem_map_of_mem hv)
    change Matrix.single i j (v j)⁻¹ *ᵥ v ∈ C.H a at hm
    rwa [Matrix.single_mulVec,inv_mul_cancel₀ hn] at hm
  have fail (i j : Fin L) (h : j < i) :
      ∃ a ∈ S, (∃ v ∈ C.H a, v j ≠ 0) ∧ E i ∉ C.H a := by
    by_contra! hf
    have hx : Matrix.single i j (1:F) ∈ alg F (Fin L) := by
      apply (he _).mpr
      intro a ha
      rintro _ ⟨v,hv,rfl⟩
      change Matrix.single i j (1:F) *ᵥ v ∈ C.H a
      rw [Matrix.single_mulVec,one_mul]
      by_cases hn : v j = 0
      · rw [hn]
        simp
      have hh : Function.update (0 : Fin L → F) i (v j) = v j • E i := by
        ext l
        simp [E,Pi.single_apply,Function.update_apply]
      rw [hh]
      exact (C.H a).smul_mem _ (hf a ha ⟨v,hv,hn⟩)
    exact h.not_ge (hx i j (by simp))
  obtain ⟨a,ha,_,hna⟩ := fail o z (by exact (show (0:ℕ) < 1 by decide))
  obtain ⟨b,hb,⟨w,hw,hn⟩,_⟩ := fail t o (by exact (show (1:ℕ) < 2 by decide))
  have hl : C.H a ≤ C.H b := by
    intro v hv
    have eq : v = v z • E z := by
      ext j
      by_cases e : j = z
      · simp [e,E]
      have hz : v j = 0 := of_not_not fun hn' =>
        hna (move o j (by change 1 ≤ j.val; have : j.val ≠ 0 := fun h => e (Fin.ext h); omega) a ha _ hv hn')
      simp [E,hz,e]
    rw [eq]
    exact (C.H b).smul_mem _ (move z o (by exact (show (0:ℕ) ≤ 1 by decide)) b hb _ hw hn)
  have eq := Submodule.eq_of_le_of_finrank_eq hl ((C.dimH a).trans (C.dimH b).symm)
  exact hna (eq.symm ▸ move o o le_rfl b hb _ hw hn)

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence
