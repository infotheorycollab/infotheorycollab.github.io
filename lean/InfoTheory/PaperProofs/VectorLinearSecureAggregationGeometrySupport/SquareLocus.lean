import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Intersections

/-! The weak square bound holds off a countable union of proper algebraic
sets. Each exceptional set is given by one determinant, nonzero on the
same grid. The argument uses all profiles and all matrix sizes. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
noncomputable section
variable {F : Type} [Field F] {m K D : ℕ}

def grid (e : Fin K ≃ Fin m × Fin m) (t : Fin m ↪ F) (i : Fin K) : Fin 3 → F :=
  ![t (e i).1,t (e i).2,1]

lemma grid_curve (e : Fin K ≃ Fin m × Fin m) (t : Fin m ↪ F) (j : Fin m) :
    Curve (grid e t) (X 0-C (t j)*X 2) (fun i => if (e i).1 = j then 1 else 0) 1 := by
  let P : Plane F := X 0-C (t j)*X 2
  have hh : P.IsHomogeneous 1 := (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)
  have hn : P ≠ 0 := by
    intro h
    have := congrArg (eval ![(1:F),0,0]) h
    simp [P] at this
  have hd := hh.totalDegree hn
  have hi : Irreducible P := by
    refine ⟨fun hu => ?_,?_⟩
    · have h := (hu.map (eval ![t j,0,1])).ne_zero
      simp [P] at h
    intro A B he
    by_contra! hu
    have hA : A ≠ 0 := fun h => hn (by rw [he,h,zero_mul])
    have hB : B ≠ 0 := fun h => hn (by rw [he,h,mul_zero])
    have := pos_degree hA hu.1
    have := pos_degree hB hu.2
    rw [he,totalDegree_mul_eq hA hB] at hd
    omega
  have hx (i) : grid e t i ≠ 0 := fun h => one_ne_zero (α:=F) (congrFun h 2)
  have hs : ConicModel.Separate (grid e t) := by
    intro i k hik
    by_cases h : (e i).1 = (e k).1
    · have h2 : (e i).2 ≠ (e k).2 := fun h2 => hik (e.injective (Prod.ext h h2))
      exact ⟨1,2,by simp [grid,sub_ne_zero.mpr (t.injective.ne h2)]⟩
    exact ⟨0,2,by simp [grid,sub_ne_zero.mpr (t.injective.ne h)]⟩
  have hp : profile (grid e t) P = fun i => if (e i).1 = j then 1 else 0 := by
    ext i
    unfold profile
    have hl := (mvPolyMult_le_totalDegree (p:=grid e t i) hn).trans_eq hd
    have he := mvPolyMult_pos_iff (p:=grid e t i) hn
    have h0 : eval (grid e t i) P = 0 ↔ (e i).1 = j := by
      simp [grid,P,sub_eq_zero,t.injective.eq_iff]
    rw [h0] at he;split <;> omega
  rw [← hp]
  exact curve hx hs hh hi (by decide)

theorem grid_bound (e : Fin K ≃ Fin m × Fin m) (t : Fin m ↪ F)
    (P : Plane F) (hn : P ≠ 0) (hh : P.IsHomogeneous D) :
    ∑ i, mvPolyMult P (grid e t i) ≤ m*D := by
  have hrow (j : Fin m) : ∑ i,1 * (if (e i).1 = j then 1 else 0) ≤ m*1 := by
    rw [Fintype.sum_equiv e _ (fun u => 1 * if u.1=j then 1 else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type];simp
  simpa using uniform_bound _ (grid_curve e t) (r:=1) (by simp) (by decide) hrow
    (by simp) D P hn hh

/-- A left inverse at one specialization gives an explicit determinant
whose nonvanishing suffices to preserve injectivity. -/
lemma generic_inj {σ W J : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Fintype J] (a : (σ → F) → W →ₗ[F] (J → F))
    (p : W → J → MvPolynomial σ F) (he : ∀ z v j, eval z (p v j) = a z v j)
    (y : σ → F) (hy : Function.Injective (a y)) :
    ∃ P : MvPolynomial σ F, eval y P = 1 ∧ ∀ z, eval z P ≠ 0 → Function.Injective (a z) := by
  classical
  obtain ⟨g,hg⟩ := (a y).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hy)
  let b := Module.finBasis F W
  let A : Matrix (Fin (Module.finrank F W)) (Fin (Module.finrank F W)) (MvPolynomial σ F) :=
    Matrix.of fun i j => ∑ k,C (b.repr (g (Pi.single k 1)) i) * p (b j) k
  have hA (z) : (eval z).mapMatrix A = LinearMap.toMatrix b b (g.comp (a z)) := by
    ext i j
    change eval z (A i j) = _
    rw [LinearMap.toMatrix_apply,LinearMap.comp_apply]
    have hsum : a z (b j) = ∑ k,a z (b j) k • (Pi.single k (1:F) : J → F) := by
      ext k;simp [Pi.single_apply]
    conv_rhs => rw [hsum]
    simp [A,he,map_sum,mul_comm]
  refine ⟨A.det,?_,?_⟩
  · rw [RingHom.map_det,hA,hg];simp
  intro z hz
  rw [RingHom.map_det,hA] at hz
  intro u v huv
  apply b.repr.injective
  apply DFunLike.coe_injective
  apply Matrix.mulVec_injective_of_det_ne_zero hz
  rw [LinearMap.toMatrix_mulVec_repr,LinearMap.toMatrix_mulVec_repr]
  simp only [LinearMap.comp_apply,huv]

abbrev Tests (K D : ℕ) := Fin K × {m : Fin 3 →₀ ℕ // m.degree ≤ D}
abbrev Vars (K : ℕ) := Fin K × Fin 3

def conditions (D : ℕ) (r : Fin K → ℕ) (z : Vars K → F) : H F D →ₗ[F] (Tests K D → F) where
  toFun P a := if a.2.val.degree < r a.1 then
    (shiftPoly P.val (fun j => z (a.1,j))).coeff a.2.val else 0
  map_add' P R := by
    ext i;by_cases hi : i.2.val.degree < r i.1 <;> simp [hi,shiftPoly]
  map_smul' c P := by ext i;split <;> simp_all [shiftPoly]

def formula (r : Fin K → ℕ) (P : H F D) (a : Tests K D) : MvPolynomial (Vars K) F :=
  if a.2.val.degree < r a.1 then
    (aeval (fun j => X j + C (X (a.1,j) : MvPolynomial (Vars K) F))
      (MvPolynomial.map (C : F →+* MvPolynomial (Vars K) F) P.val)).coeff a.2.val else 0

lemma formula_eval (r : Fin K → ℕ) (z : Vars K → F) (P : H F D) (a : Tests K D) :
    eval z (formula r P a) = conditions D r z P a := by
  have h (Q : Plane F) :
      MvPolynomial.map (eval z) (aeval (fun j => X j + C (X (a.1,j) : MvPolynomial (Vars K) F))
        (MvPolynomial.map (C : F →+* MvPolynomial (Vars K) F) Q)) = shiftPoly Q (fun j => z (a.1,j)) := by
    induction Q using MvPolynomial.induction_on with
    | C => simp [shiftPoly]
    | add p q h k => simp only [map_add,h,k,shiftPoly_add]
    | mul_X p i h => simp only [shiftPoly_mul,shiftPoly_X,map_mul,map_X,aeval_X,map_add,map_C,eval_X,h]
  have he := congrArg (fun Q : Plane F => Q.coeff a.2.val) (h P.val)
  rw [coeff_map] at he
  simp only [formula,conditions,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> first | exact he | exact map_zero _

lemma conditions_zero (r : Fin K → ℕ) (z : Vars K → F) (P : H F D) (hn : P.val ≠ 0) :
    conditions D r z P = 0 ↔ ∀ i, r i ≤ mvPolyMult P.val (fun j => z (i,j)) := by
  constructor
  · intro h i
    rw [le_mvPolyMult_iff hn]
    intro m hm
    by_contra! hb
    have hd : m.degree ≤ D := (le_totalDegree hm).trans ((totalDegree_shiftPoly_le _ _).trans_eq
      ((show P.val.IsHomogeneous D from P.property).totalDegree hn))
    have hh := congrFun h (i,⟨m,hd⟩)
    exact (mem_support_iff.mp hm) (by simpa [conditions,show m.degree < r i from hb] using hh)
  intro h
  ext a
  simp only [conditions,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
  split
  · rename_i ht
    by_contra hc
    exact ht.not_ge ((le_mvPolyMult_iff hn).mp (h a.1) _ (mem_support_iff.mpr hc))
  · rfl

theorem locus (e : Fin K ≃ Fin m × Fin m) (t : Fin m ↪ F) (D : ℕ) (r : Fin K → ℕ)
    (hr : m*D < ∑ i,r i) :
    ∃ P : MvPolynomial (Vars K) F, eval (Function.uncurry (grid e t)) P = 1 ∧
      ∀ z, eval z P ≠ 0 → Function.Injective (conditions D r z) := by
  classical
  letI := (Finsupp.finite_of_degree_le (σ:=Fin 3) D).fintype
  apply generic_inj (conditions D r) (formula r) (formula_eval r)
  rw [injective_iff_map_eq_zero]
  intro P h
  by_contra hn
  have hn' : P.val ≠ 0 := fun hz => hn (Subtype.ext hz)
  have hb := (conditions_zero r _ P hn').mp h
  exact hr.not_ge ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)).trans
    (grid_bound e t _ hn' P.property))

theorem very_general [Infinite F] (m : ℕ) :
    ∃ (y : Vars (m^2) → F) (P : (ℕ × (Fin (m^2) → ℕ)) → MvPolynomial (Vars (m^2)) F),
      (∀ a, eval y (P a) = 1) ∧
      ∀ z, (∀ a, eval z (P a) ≠ 0) → ∀ L (A : Fin 2 → Matrix (Fin L) (Fin L) F),
        (m^2-m)*L ≤ ∑ i, ((linearPencil A).map (eval (fun j => z (i,j)))).rank := by
  classical
  let e : Fin (m^2) ≃ Fin m × Fin m := Fintype.equivOfCardEq (by simp [pow_two])
  let t : Fin m ↪ F := (⟨Fin.val,Fin.val_injective⟩ : Fin m ↪ ℕ).trans (Infinite.natEmbedding F)
  let y := Function.uncurry (grid e t)
  let P (a : ℕ × (Fin (m^2) → ℕ)) : MvPolynomial (Vars (m^2)) F :=
    if h : m*a.1 < ∑ i,a.2 i then (locus e t _ _ h).choose else 1
  refine ⟨y,P,fun a => ?_,?_⟩
  · unfold P;split
    · rename_i h;exact (locus e t _ _ h).choose_spec.1
    · exact map_one _
  intro z hz L A
  let r (i) := L - ((linearPencil A).map (eval (fun j => z (i,j)))).rank
  have hb : ∑ i,r i ≤ m*L := by
    by_contra! hr
    have he := hz (L,r)
    simp only [P,dif_pos hr] at he
    have hi := (locus e t L r hr).choose_spec.2 z he
    obtain ⟨hh,h1,hm⟩ := thm_syzygy_a A
    let B : H F L := ⟨(linearPencil A).det,hh⟩
    have hn : B.val ≠ 0 := by
      intro h; change (linearPencil A).det = 0 at h; simp [h] at h1
    have hh := (conditions_zero r z B hn).mpr (fun i => hm _)
    exact hn (congrArg Subtype.val (hi (hh.trans (map_zero _).symm)))
  have he : ∑ i,r i + ∑ i, ((linearPencil A).map (eval (fun j => z (i,j)))).rank = m^2*L := by
    rw [← Finset.sum_add_distrib]
    have hh (i : Fin (m^2)) : r i + ((linearPencil A).map (eval (fun j => z (i,j)))).rank = L :=
      Nat.sub_add_cancel (by simpa using Matrix.rank_le_card_width ((linearPencil A).map (eval (fun j => z (i,j)))))
    simp [hh]
  rw [Nat.sub_mul];omega
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
