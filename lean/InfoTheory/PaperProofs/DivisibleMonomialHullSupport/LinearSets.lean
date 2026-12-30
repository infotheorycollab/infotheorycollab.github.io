module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.SchurDual

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {L : Subfield F} {I : Type*} [Fintype I]

/-- Include zero during counting. Each projective point accounts for q−1 nonzero vectors. -/
def sat (U : Submodule L (I → F)) : Set (I → F) :=
  {x | ∃ z : Fˣ, (z : F) • x ∈ U}

def core (U : Submodule L (I → F)) : Submodule L (I → F) where
  carrier := {x | ∀ z : F, z • x ∈ U}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy z; rw [smul_add]; exact U.add_mem (hx z) (hy z)
  smul_mem' := by
    intro a x hx z
    rw [smul_comm]
    exact U.smul_mem _ (hx z)

def linearSize (U : Submodule L (I → F)) := (Nat.card (sat U)-1)/(Fintype.card F-1)

omit [DecidableEq F] in
theorem extension_degree (hq : Fintype.card F = 9) (hl : Nat.card L = 3) :
    finrank L F = 2 := by
  have h := Module.natCard_eq_pow_finrank (K := L) (V := F)
  rw [hl,Nat.card_eq_fintype_card,hq] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) h.symm

omit [DecidableEq F] in
theorem quadratic_decompose (hq : Fintype.card F = 9) (hl : Nat.card L = 3) :
    ∃ a : F, a ≠ 0 ∧ ∀ z : F, ∃ c d : L, z = c.val+d.val*a := by
  have hex : ∃ a : F, a ∉ L := by
    by_contra! h
    let f : F → L := fun x => ⟨x,h x⟩
    have H := Fintype.card_le_of_injective f (fun x y he => congrArg Subtype.val he)
    rw [Nat.card_eq_fintype_card] at hl
    omega
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,fun h => ha (h.symm ▸ L.zero_mem),?_⟩
  let f : L × L → F := fun b => b.1.val + b.2.val*a
  have hfi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    change x.val+y.val*a=x'.val+y'.val*a at h
    have hy : y = y' := by
      by_contra hne
      have hd : y.val-y'.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
      have he : a = (x'.val-x.val)/(y.val-y'.val) := by
        rw [eq_div_iff hd]
        linear_combination h
      exact ha (he.symm ▸ L.div_mem (L.sub_mem x'.property x.property)
        (L.sub_mem y.property y'.property))
    subst y'
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have hc : Fintype.card (L × L) = Fintype.card F := by
    rw [Fintype.card_prod,← Nat.card_eq_fintype_card,hl,hq]
  intro z
  obtain ⟨b,hb⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hc⟩).2 z
  exact ⟨b.1,b.2,hb.symm⟩

omit [DecidableEq F] in
theorem core_dim (hq : Fintype.card F = 9) (hl : Nat.card L = 3)
    (U : Submodule L (I → F)) (hs : Submodule.span F (U : Set (I → F)) = ⊤) :
    2*Fintype.card I + finrank L (core U) = 2*finrank L U := by
  obtain ⟨a,ha,hdec⟩ := quadratic_decompose hq hl
  let f : (I → F) →ₗ[L] (I → F) :=
    { toFun := fun x => a • x
      map_add' := smul_add a
      map_smul' := fun b x => smul_comm a b x }
  have hinj : Function.Injective f := by
    intro x y h
    have hr : a⁻¹ • f x = a⁻¹ • f y := congrArg (a⁻¹ • ·) h
    simpa [f,inv_smul_smul₀ ha] using hr
  let W := U.map f
  have hW : finrank L U = finrank L W := (U.equivMapOfInjective f hinj).finrank_eq
  have ht : U ⊔ W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hx : x ∈ Submodule.span F (U : Set (I → F)) := by rw [hs]; trivial
    suffices ∀ z : F, z • x ∈ U ⊔ W by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro z
      obtain ⟨c,d,rfl⟩ := hdec z
      apply Submodule.mem_sup.mpr
      refine ⟨c.val • x,U.smul_mem c hx,a • (d.val • x),⟨d.val • x,U.smul_mem d hx,rfl⟩,?_⟩
      rw [add_smul,mul_smul,smul_comm a]
    | zero => simp
    | add x y _ _ hx hy =>
      intro z
      rw [smul_add]
      exact Submodule.add_mem _ (hx trivial z) (hy trivial z)
    | smul b x _ hx =>
      intro z
      rw [← mul_smul]
      exact hx trivial _
  have hi : U ⊓ W = core U := by
    apply le_antisymm
    · rintro x ⟨hx,y,hy,rfl⟩ z
      obtain ⟨c,d,hcd⟩ := hdec (z*a)
      change z • a • y ∈ U
      rw [← mul_smul,hcd,add_smul,mul_smul]
      exact U.add_mem (U.smul_mem c hy) (U.smul_mem d hx)
    · intro x hx
      refine ⟨by simpa using hx 1, a⁻¹ • x,hx a⁻¹,?_⟩
      exact smul_inv_smul₀ ha x
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [ht,hi,finrank_top,← hW,← Module.finrank_mul_finrank L F,
    extension_degree hq hl,finrank_pi,← two_mul] at h
  exact h

def lineFactors (U : Submodule L (I → F)) (x : I → F) : Submodule L F where
  carrier := {z | z • x ∈ U}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change (a+b) • x ∈ U; rw [add_smul]; exact U.add_mem ha hb
  smul_mem' := by
    intro a z hz
    change (a.val*z) • x ∈ U
    rw [mul_smul]
    exact U.smul_mem a hz

omit [DecidableEq F] [Fintype I] in
theorem line_fiber (hq : Fintype.card F = 9) (hl : Nat.card L = 3)
    (U : Submodule L (I → F)) (x : I → F) :
    Nat.card (lineFactors U x) =
      1 + (if x ∈ sat U then 2 else 0) + (if x ∈ core U then 6 else 0) := by
  let B := lineFactors U x
  have ht : B = ⊤ ↔ x ∈ core U :=
    ⟨fun h z => show z ∈ B by rw [h]; trivial,fun h => eq_top_iff.mpr fun z _ => h z⟩
  have hb : B ≠ ⊥ ↔ x ∈ sat U := by
    constructor
    · intro h
      obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      exact ⟨Units.mk0 _ hn,hz⟩
    · rintro ⟨z,hz⟩ h
      have H : (z : F) ∈ B := hz
      rw [h,Submodule.mem_bot] at H
      exact z.ne_zero H
  have h1 : finrank L B ≤ 2 := B.finrank_le.trans_eq (extension_degree hq hl)
  have h2 : finrank L B = 2 ↔ B = ⊤ :=
    ⟨fun h => Submodule.eq_top_of_finrank_eq (h.trans (extension_degree hq hl).symm),
      fun h => by rw [h,finrank_top,extension_degree hq hl]⟩
  change Nat.card B = _
  rw [Module.natCard_eq_pow_finrank (K := L),hl,← ht,← hb,← h2,ne_eq,
    ← Submodule.finrank_eq_zero]
  interval_cases finrank L B <;> norm_num

theorem sum_card_set {X : Type*} [Fintype X] (S : X → Prop) [DecidablePred S] (m : ℕ) :
    (∑ x : X, if S x then m else 0) = Nat.card {x // S x} * m := by
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem count_sat (hq : Fintype.card F = 9) (hl : Nat.card L = 3)
    (U : Submodule L (I → F)) :
    Nat.card (sat U) * 2 + Nat.card (core U) * 6 = 8 * Nat.card U := by
  have hx (x : I → F) :
      (∑ z : F, if z • x ∈ U then (1 : ℕ) else 0) =
      1 + (if x ∈ sat U then 2 else 0) + (if x ∈ core U then 6 else 0) := by
    rw [← line_fiber hq hl]
    have h := sum_card_set (fun z : F => z • x ∈ U) 1
    rw [mul_one] at h
    exact h
  have hz (z : F) (hne : z ≠ 0) :
      (∑ x : I → F, if z • x ∈ U then (1 : ℕ) else 0) = Nat.card U := by
    let E : (I → F) ≃ₗ[F] (I → F) := LinearEquiv.smulOfNeZero F (I → F) z hne
    have h := E.toEquiv.sum_comp (fun x : I → F => if x ∈ U then (1 : ℕ) else 0)
    rw [sum_card_set (fun i => i ∈ U),mul_one] at h
    exact h
  have H := sum_congr (s₁ := (univ : Finset (I → F))) rfl (fun x _ => hx x)
  rw [sum_comm,← sum_erase_add _ _ (mem_univ (0 : F)),
    sum_const_nat (fun z h => hz z (mem_erase.mp h).1),card_erase_of_mem (mem_univ _),
    card_univ,hq,sum_add_distrib,sum_add_distrib,sum_card_set (fun i => i ∈ sat U),
    sum_card_set (fun i => i ∈ core U)] at H
  simp only [zero_smul,Submodule.zero_mem,ite_true] at H
  change 8 * Nat.card U + ∑ _ : I → F, (1 : ℕ) =
    (∑ _ : I → F, (1 : ℕ)) + Nat.card (sat U) * 2 + Nat.card (core U) * 6 at H
  omega

theorem linear_sizes (hq : Fintype.card F = 9) (hl : Nat.card L = 3)
    (U : Submodule L (Fin 4 → F)) (hs : Submodule.span F (U : Set (Fin 4 → F)) = ⊤) :
    linearSize U ∈ ({40,118,334,820} : Set ℕ) := by
  have h := count_sat hq hl U
  rw [Module.natCard_eq_pow_finrank (K := L) (V := U),
    Module.natCard_eq_pow_finrank (K := L) (V := core U),hl] at h
  have hc := core_dim hq hl U hs
  rw [Fintype.card_fin] at hc
  have hle := U.finrank_le
  rw [← Module.finrank_mul_finrank L F (Fin 4 → F),extension_degree hq hl,finrank_pi,
    Fintype.card_fin] at hle
  have hlo : 4 ≤ finrank L U := by omega
  rw [show finrank L (core U) = 2*finrank L U-8 by omega] at h
  unfold linearSize
  rw [hq]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  interval_cases finrank L U <;> norm_num at h ⊢ <;> omega

/-- Choose one representative from each antipodal pair by the enumeration order. -/
def pgReps (L : Subfield F) : Finset (Fin 4 → L) :=
  let E := Fintype.equivFin (Fin 4 → L)
  univ.filter fun x => E x < E (-x)

def pgEval (L : Subfield F) : (Fin 4 → F) →ₗ[F] (pgReps L → F) where
  toFun a x := ∑ i, a i * (x.val i : F)
  map_add' _ _ := by ext; simp [add_mul,sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum,mul_assoc]

omit [DecidableEq F] in
theorem pg_select [CharP F 3] (L : Subfield F) (x : Fin 4 → L) (hx : x ≠ 0) :
    (x ∈ pgReps L ∧ -x ∉ pgReps L) ∨ (-x ∈ pgReps L ∧ x ∉ pgReps L) := by
  let E := Fintype.equivFin (Fin 4 → L)
  have h : E x ≠ E (-x) := by
    intro he
    have hneg := E.injective he
    have hc := char_ternary L
    have h2 : (2 : L) ≠ 0 := fun h => (by decide : ¬3 ∣ 2)
      ((CharP.cast_eq_zero_iff L 3 2).mp (by simpa using h))
    exact hx ((smul_eq_zero.mp (show (2 : L) • x = 0 by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg)).resolve_left h2)
  simp only [pgReps,mem_filter,mem_univ,true_and,neg_neg]
  exact (lt_or_gt_of_ne h).imp (fun hl => ⟨hl,not_lt_of_ge hl.le⟩)
    (fun hl => ⟨hl,not_lt_of_ge hl.le⟩)

omit [DecidableEq F] in
theorem double_reps [CharP F 3] (L : Subfield F) {A : Type*} [AddCommMonoid A]
    (f : (Fin 4 → L) → A) (hz : f 0 = 0) (hneg : ∀ x, f (-x) = f x) :
    (∑ x ∈ pgReps L, f x) + (∑ x ∈ pgReps L, f x) = ∑ x, f x := by
  let g := fun x => if x ∈ pgReps L then f x else 0
  have hg : ∑ x, g x = ∑ x ∈ pgReps L, f x := by
    unfold g
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have H : ∑ x, g (-x) = ∑ x, g x := Equiv.sum_comp (Equiv.neg _) _
  rw [← hg]
  conv_lhs => rhs; rw [← H]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : x = 0
  · simp [g,h,hz]
  rcases pg_select L x h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [g,h1,h2,hneg]

omit [DecidableEq F] in
theorem rep_count [CharP F 3] (L : Subfield F) (hl : Nat.card L = 3) :
    Fintype.card (pgReps L) = 40 := by
  let f := fun x : Fin 4 → L => if x = 0 then (0 : ℕ) else 1
  have h := double_reps L f (by simp [f]) (by simp [f])
  have hm : ∑ x ∈ pgReps L, f x = (pgReps L).card := by
    rw [sum_const_nat (m := 1),mul_one]
    exact fun x hx => ite_eq_right (fun h => by simp [h,pgReps] at hx)
  rw [hm,← sum_erase_add _ _ (mem_univ 0),sum_const_nat (m := 1)
    (fun x hx => ite_eq_right (mem_erase.mp hx).1),card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,hl] at h
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  rw [Fintype.card_coe]
  omega

omit [DecidableEq F] in
theorem pg_gram [CharP F 3] (L : Subfield F) (hl : Nat.card L = 3) (i j : Fin 4) :
    ∑ x : pgReps L, (x.val i : F) * (x.val j : F) = 0 := by
  have h : ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by revert i j; decide
  obtain ⟨k,hi,hj⟩ := h
  let f := fun x : Fin 4 → L => (x i : F) * (x j : F)
  have htotal : ∑ x, f x = 0 := by
    let E := Equiv.funSplitAt k L
    rw [← E.symm.sum_comp f,Fintype.sum_prod_type,sum_comm]
    apply sum_eq_zero
    intro x _
    have he (a : L) : f (E.symm (a,x)) = (x ⟨i,hi⟩ : F) * (x ⟨j,hj⟩ : F) := by
      simp [E,f,Equiv.funSplitAt,Equiv.piSplitAt,hi,hj]
    simp_rw [he]
    rw [sum_const,card_univ,← Nat.card_eq_fintype_card,hl,nsmul_eq_mul,CharP.cast_eq_zero F 3,zero_mul]
  have H := double_reps L f (by simp [f]) (by simp [f])
  rw [htotal,← two_mul,sum_subtype _ (p := fun x => x ∈ pgReps L) (fun _ => Iff.rfl)] at H
  have h2 : (2 : F) ≠ 0 := fun h => (by decide : ¬3 ∣ 2)
    ((CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h))
  exact (mul_eq_zero.mp H).resolve_left h2

omit [DecidableEq F] in
theorem pg_eval_injective [CharP F 3] (L : Subfield F) : Function.Injective (pgEval L) := by
  intro x y h
  ext i
  let z : Fin 4 → L := Pi.single i 1
  have hz : z ≠ 0 := by intro he; have := congrFun he i; simp [z] at this
  rcases pg_select L z hz with h1|h2
  · have hh := congrFun h ⟨z,h1.1⟩
    simpa [pgEval,z,Pi.single_apply,apply_ite] using hh
  · have hh := congrFun h ⟨-z,h2.1⟩
    simpa [pgEval,z,Pi.single_apply,apply_ite] using hh

omit [Fintype F] [DecidableEq F] in
theorem embed_span (L : Subfield F) :
    Submodule.span F ((embedWord (I := Fin 4) L).range : Set (Fin 4 → F)) = ⊤ := by
  let U := (embedWord (I := Fin 4) L).range
  apply eq_top_iff.mpr
  intro x _
  have h : x = ∑ i : Fin 4, x i • (embedWord L (Pi.single i 1)) := by
    ext j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · simp [embedWord]
    intro i _ hi
    simp [embedWord,Pi.single_apply,Ne.symm hi]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (show embedWord L (Pi.single i 1) ∈ U from ⟨_,rfl⟩))

theorem pg33_full_hull [CharP F 3] (hq : Fintype.card F = 9) :
    let L := fixed (frobeniusEquiv F 3)
    let U := (embedWord (I := Fin 4) L).range
    let C := (pgEval L).range
    Submodule.span F (U : Set (Fin 4 → F)) = ⊤ ∧ linearSize U = 40 ∧
      Fintype.card (pgReps L) = 40 ∧ finrank F C = 4 ∧ hMax 3 C = 4 := by
  intro L U C
  have hl : Nat.card L = 3 := fixed_three
  have hd : finrank F C = 4 := by
    unfold C
    rw [LinearMap.finrank_range_of_inj (pg_eval_injective L),finrank_pi,Fintype.card_fin]
  refine ⟨embed_span L,?_,rep_count L hl,hd,?_⟩
  · have hi : Function.Injective (embedWord (I := Fin 4) L) :=
      fun x y h => funext fun i => Subtype.ext (congrFun h i)
    have hr : finrank L U = 4 := by
      unfold U
      rw [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]
    have hc := core_dim hq hl U (embed_span L)
    rw [hr,Fintype.card_fin] at hc
    have h := count_sat hq hl U
    rw [Module.natCard_eq_pow_finrank (K := L) (V := U),
      Module.natCard_eq_pow_finrank (K := L) (V := core U),hl,hr,
      show finrank L (core U) = 0 by omega] at h
    unfold linearSize
    rw [hq]
    omega
  refine Eq.trans ?_ hd
  apply (hMax_eq_iff _ _).mpr
  refine ⟨1,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  let σ := frobeniusEquiv F 3
  have h (z : L) : σ (z : F) = z := z.property
  change ∑ t : pgReps L, (↑((1 : pgReps L → Fˣ) t) : F)^(1+3) *
    (∑ i, x i * (t.val i : F)) * σ (∑ j, y j * (t.val j : F)) = 0
  simp only [Pi.one_apply,Units.val_one,one_pow,one_mul,map_sum,map_mul,h,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have H := congrArg (fun z => (x j * σ (y i))*z) (pg_gram L hl i j)
  rw [mul_sum,mul_zero] at H
  refine Eq.trans (sum_congr rfl fun t _ => ?_) H
  ring
end
end InfoTheory.PaperProofs.DivisibleMonomialHull
