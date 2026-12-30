import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SystematicProjectionRank

/-! Actual systematic projections on independent codeword fibers. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Each suffix fiber is an independent word of the same outer code. -/
def productFiberCode {K R T : Type*} [Field K] (D : Submodule K (R → K)) :
    Submodule K (R × T → K) where
  carrier := {x | ∀ t, (fun r => x (r,t)) ∈ D}
  zero_mem' _ := D.zero_mem
  add_mem' hx hy t := D.add_mem (hx t) (hy t)
  smul_mem' a _ hx t := D.smul_mem a (hx t)

/-- Selecting an information set of the outer code independently in each
fiber gives an information set of the product code. -/
theorem productFiber_restriction_bijective {K R T : Type*} [Field K]
    (D : Submodule K (R → K)) (selected : T → R → Prop)
    (hselected : ∀ t, Function.Bijective ((coordinateRead (selected t)).comp D.subtype)) :
    Function.Bijective
      ((coordinateRead (fun i : R × T => selected i.2 i.1)).comp (productFiberCode D).subtype) := by
  let e (t : T) := LinearEquiv.ofBijective ((coordinateRead (selected t)).comp D.subtype) (hselected t)
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    let x' : D := ⟨fun r => x.val (r,i.2), x.property i.2⟩
    let y' : D := ⟨fun r => y.val (r,i.2), y.property i.2⟩
    have h' : e i.2 x' = e i.2 y' := by
      funext j
      exact congrFun h ⟨(j.val, i.2), j.property⟩
    exact congrFun (congrArg Subtype.val ((e i.2).injective h')) i.1
  · intro u
    let data (t : T) (j : {r // selected t r}) := u ⟨(j.val,t), j.property⟩
    let word : R × T → K := fun i => ((e i.2).symm (data i.2)).val i.1
    have hword : word ∈ productFiberCode D := fun t => ((e t).symm (data t)).property
    refine ⟨⟨word, hword⟩, ?_⟩
    funext j
    exact congrFun ((e j.val.2).apply_symm_apply (data j.val.2)) ⟨j.val.1, j.property⟩

/-- The actual product-code projection at the selected coordinates is exactly
the independent outer projection in each fiber. -/
theorem productFiber_systematic_projection {K R T : Type*} [Field K]
    (D : Submodule K (R → K)) (selected : T → R → Prop)
    (hselected : ∀ t, Function.Bijective ((coordinateRead (selected t)).comp D.subtype))
    (x : R × T → K) (i : R × T) :
    coordinateSystematicProjection (productFiberCode D) (fun j => selected j.2 j.1)
      (productFiber_restriction_bijective D selected hselected) x i =
    coordinateSystematicProjection D (selected i.2) (hselected i.2) (fun r => x (r,i.2)) i.1 := by
  let e (t : T) := LinearEquiv.ofBijective ((coordinateRead (selected t)).comp D.subtype) (hselected t)
  let all := LinearEquiv.ofBijective
    ((coordinateRead (fun j : R × T => selected j.2 j.1)).comp (productFiberCode D).subtype)
    (productFiber_restriction_bijective D selected hselected)
  let data (t : T) (j : {r // selected t r}) := x (j.val, t)
  let word : R × T → K := fun j => ((e j.2).symm (data j.2)).val j.1
  let y : productFiberCode D := ⟨word, fun t => ((e t).symm (data t)).property⟩
  have h : all.symm (coordinateRead (fun j : R × T => selected j.2 j.1) x) = y := by
    apply all.injective
    rw [all.apply_symm_apply]
    funext j
    exact (congrFun ((e j.val.2).apply_symm_apply (data j.val.2)) ⟨j.val.1, j.property⟩).symm
  exact congrFun (congrArg Subtype.val h) i


/-- Every information set of a product code restricts to an information set
in each fiber. Injectivity follows on words supported in one fiber, and
surjectivity uses data supported on its selected coordinates. -/
theorem productFiber_restriction_each_bijective {K R T : Type*} [Field K]
    (D : Submodule K (R → K)) (selected : T → R → Prop)
    (hselected : Function.Bijective
      ((coordinateRead (fun i : R × T => selected i.2 i.1)).comp (productFiberCode D).subtype)) (t : T) :
    Function.Bijective ((coordinateRead (selected t)).comp D.subtype) := by
  classical
  constructor
  · intro x y hxy
    let embed (u : D) : productFiberCode (T := T) D := ⟨fun i => if i.2 = t then u.val i.1 else 0, by
      intro v
      by_cases hv : v = t
      · simp only [hv, ite_true]
        exact u.property
      · simp only [hv, ite_false]
        change (0 : R → K) ∈ D
        exact D.zero_mem⟩
    have he : (coordinateRead (fun i : R × T => selected i.2 i.1)).comp (productFiberCode D).subtype (embed x) =
        (coordinateRead (fun i : R × T => selected i.2 i.1)).comp (productFiberCode D).subtype (embed y) := by
      funext w
      change (if w.val.2 = t then x.val w.val.1 else 0) =
        (if w.val.2 = t then y.val w.val.1 else 0)
      by_cases hw : w.val.2 = t
      · have h := congrFun hxy ⟨w.val.1, hw ▸ w.property⟩
        change x.val w.val.1 = y.val w.val.1 at h
        simpa only [hw, ite_true] using h
      · simp [hw]
    have h := hselected.injective he
    apply Subtype.ext
    funext i
    simpa [embed] using congrFun (congrArg Subtype.val h) (i,t)
  · intro y
    let input (i : {w : R × T // selected w.2 w.1}) :=
      if h : i.val.2 = t then y ⟨i.val.1, h ▸ i.property⟩ else 0
    obtain ⟨x,hx⟩ := hselected.surjective input
    refine ⟨⟨fun i => x.val (i,t), x.property t⟩, ?_⟩
    funext i
    have h := congrFun hx ⟨(i.val,t), i.property⟩
    change x.val (i.val,t) = input ⟨(i.val,t), i.property⟩ at h
    change x.val (i.val,t) = y i
    simpa [input] using h


end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
