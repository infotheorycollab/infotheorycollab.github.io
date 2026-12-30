module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Moments
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Shifts

/-! Product Haar witness for scalar expected sidelobes and for permutation
blocks of the degree-four moment relaxation. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate Classical

variable {K N L m : ℕ} (μ : Measure Circle) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

def pairWord (i j : Fin m) : Fin 2 → Fin m := ![i,j]

theorem mixed {i j k l : Fin m} (h : i ≠ k) (h' : i ≠ l) :
    ∫ z, (z i : ℂ) * z j * conj ((z k : ℂ) * z l) ∂(iid m μ) = 0 := by
  have hn : ¬ Same (pairWord i j) (pairWord k l) := by
    rintro ⟨σ,he⟩
    have hh := congrFun he (σ.symm 0)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hh
    generalize (σ.symm 0) = u at hh
    fin_cases u
    · exact h hh.symm
    · exact h' hh.symm
  have he := word_integral μ (pairWord i j) (pairWord k l)
  rw [ite_eq_right hn] at he
  simpa only [word,Fin.prod_univ_two,pairWord, Matrix.cons_val_zero,
    Matrix.cons_val_one] using he

def iidSignal (z : Fin (K*N) → Circle) (i : Fin K) (n : Fin N) :=
  (z (finProdFinEquiv (i,n)) : ℂ)

theorem iid_energy [NeZero N] (i j : Fin K) (t : ℤ) (v : ZMod N)
    (hne : ¬ (i = j ∧ t = 0)) :
    (∫ z, ‖row (iidSignal z i) (iidSignal z j) t v‖ ^ 2 ∂(iid (K*N) μ)) =
      ((N-t.natAbs : ℕ) : ℝ) := by
  let D := Fin (N-t.natAbs)
  let l := fun x : D => finProdFinEquiv (i,left (N := N) t x)
  let r := fun x : D => finProdFinEquiv (j,right (N := N) t x)
  let c := fun x : D => ZMod.stdAddChar (-(ZMod.finEquiv N (left (N := N) t x)*v))
  let g := fun (x : D) (z : Fin (K*N) → Circle) =>
    (z (l x) : ℂ) * conj (z (r x) : ℂ) * c x
  have hi (x y : D) : Integrable (fun z => g x z * conj (g y z)) (iid (K*N) μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold g
    fun_prop
  have ho (x y : D) :
      (∫ z, g x z * conj (g y z) ∂(iid (K*N) μ)) = if y = x then 1 else 0 := by
    split_ifs with h
    · subst y
      simp_rw [Complex.mul_conj']
      simp [g,c,ZMod.stdAddChar_apply]
    have hl : l x ≠ l y := by
      intro he
      have hh := congrArg (fun q => q.2.val) (finProdFinEquiv.injective he)
      exact h (Fin.ext (Nat.add_right_cancel hh).symm)
    have hr : l x ≠ r x := by
      intro he
      have hh := finProdFinEquiv.injective he
      have ha := align (N := N) t x
      rw [show left (N := N) t x = right (N := N) t x from congrArg Prod.snd hh] at ha
      exact hne ⟨congrArg Prod.fst hh,by omega⟩
    have he (z) : g x z * conj (g y z) = (c x * conj (c y)) *
        ((z (l x) : ℂ) * z (r y) * conj ((z (l y) : ℂ) * z (r x))) := by
      simp only [g,map_mul,starRingEnd_self_apply]
      ring
    simp_rw [he, integral_const_mul, mixed μ hl hr, mul_zero]
  have he (z : Fin (K*N) → Circle) :
      ((‖row (iidSignal z i) (iidSignal z j) t v‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : D, ∑ y : D, g x z * conj (g y z) := by
    change ((‖∑ x : D, g x z‖ ^ 2 : ℝ) : ℂ) = _
    rw [Complex.ofReal_pow,← Complex.mul_conj',_root_.map_sum,sum_mul]
    simp_rw [mul_sum]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),ho]
  simp [D]

omit [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] in
theorem iid_spike [NeZero N] (i : Fin K) (v : ZMod N) (hv : v ≠ 0) :
    (∫ z, ‖row (iidSignal z i) (iidSignal z i) 0 v‖ ^ 2 ∂(iid (K*N) μ)) = 0 := by
  have h (z : Fin (K*N) → Circle) := spike (x := iidSignal z i)
    (fun n => by simp [iidSignal]) v
  simp [h,hv]

variable {r : ℕ}

def Inside (N : ℕ) (a : Fin L) (n : Fin (L+N)) := a.val ≤ n.val ∧ n.val < a.val + N

def InWord (N : ℕ) (a : Fin L) (x : Fin r → Fin (L+N)) := ∀ u, Inside N a (x u)

theorem same_inside (a : Fin L) {x y : Fin r → Fin (L+N)} (h : Same x y) :
    InWord N a x ↔ InWord N a y := by
  rcases h with ⟨σ,rfl⟩
  constructor
  · exact fun hx u => hx (σ u)
  · intro hy u
    simpa using hy (σ.symm u)

theorem both_inside (a b : Fin L) (n : Fin (L+N)) :
    Inside N a n ∧ Inside N b n ↔ ∃ i, posn N a b i = n := by
  unfold Inside
  constructor
  · rintro ⟨⟨ha,ha'⟩,hb,hb'⟩
    let x : Fin N := ⟨n.val-a.val,by omega⟩
    let y : Fin N := ⟨n.val-b.val,by omega⟩
    obtain ⟨i,hi,_⟩ := cover ((a.val : ℤ)-b.val) x y (by simp only [x,y]; omega)
    exact ⟨i,Fin.ext (by simp only [posn,hi,x]; omega)⟩
  · rintro ⟨i,rfl⟩
    have h := posn_right (N := N) a b i
    have h' : (posn N a b i).val = a.val + (left (N := N) ((a.val : ℤ)-b.val) i).val :=
      rfl
    omega

theorem both_count (a b : Fin L) (N r : ℕ) :
    (∑ x : Fin r → Fin (L+N), ∑ y : Fin r → Fin (L+N),
      if Same x y ∧ InWord N a x ∧ InWord N b x then (1 : ℝ) else 0) =
      P r (overlap N a b) := by
  let f := fun x : Fin r → Fin (overlap N a b) => posn N a b ∘ x
  have hf : Function.Injective f := fun x y h => funext fun u => posn_inj a b (congrFun h u)
  let g := fun p : (Fin r → Fin (overlap N a b)) × (Fin r → Fin (overlap N a b)) =>
    (f p.1, f p.2)
  have hg : Function.Injective g := fun x y h =>
    Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  let F := fun p : (Fin r → Fin (L+N)) × (Fin r → Fin (L+N)) =>
    if Same p.1 p.2 ∧ InWord N a p.1 ∧ InWord N b p.1 then (1 : ℝ) else 0
  have he (x y : Fin r → Fin (overlap N a b)) :
      F (g (x,y)) = if Same x y then 1 else 0 := by
    have hh (u) := (both_inside (N := N) a b (f x u)).mpr ⟨x u,rfl⟩
    have hs : Same (f x) (f y) ↔ Same x y := by
      constructor
      · rintro ⟨σ,h⟩
        exact ⟨σ,hf h⟩
      · rintro ⟨σ,rfl⟩
        exact ⟨σ,rfl⟩
    simp only [F,g,hs,show InWord N a (f x) from fun u => (hh u).1,
      show InWord N b (f x) from fun u => (hh u).2,and_true]
  calc
    _ = ∑ p, F p := (Fintype.sum_prod_type F).symm
    _ = ∑ p ∈ univ.image g, F p := by
      symm
      refine sum_subset (subset_univ _) ?_
      rintro ⟨x,y⟩ _ h
      unfold F
      refine ite_eq_right ?_
      rintro ⟨⟨σ,hσ⟩,ha,hb⟩
      change y = x ∘ σ at hσ
      subst y
      have hw (u) := (both_inside a b (x u)).mp ⟨ha u,hb u⟩
      choose v hv using hw
      have h' : f v = x := funext hv
      exact h (mem_image.mpr ⟨(v,v ∘ σ),mem_univ _,Prod.ext h' (congrArg (· ∘ σ) h')⟩)
    _ = _ := by
      rw [sum_image hg.injOn,Fintype.sum_prod_type]
      simp_rw [he]
      rfl

def localWord (i : Fin K) (a : Fin L) (x : Fin r → Fin (L+N)) (h : InWord N a x) :
    Fin r → Fin (K*N) :=
  fun u => finProdFinEquiv (i, ⟨(x u).val - a.val, by
    have hh := h u
    unfold Inside at hh
    omega⟩)

theorem same_local (i : Fin K) (a : Fin L) (x y : Fin r → Fin (L+N))
    (hx : InWord N a x) (hy : InWord N a y) :
    Same (localWord i a x hx) (localWord i a y hy) ↔ Same x y := by
  constructor
  · rintro ⟨σ,he⟩
    refine ⟨σ,funext fun u => Fin.ext ?_⟩
    have hh := congrArg (fun q => q.2.val) (finProdFinEquiv.injective (congrFun he u))
    have h₁ := (hx (σ u)).1
    have h₂ := (hy u).1
    change (y u).val - a.val = (x (σ u)).val - a.val at hh
    simp only [Function.comp_apply]
    omega
  · rintro ⟨σ,rfl⟩
    exact ⟨σ,rfl⟩

abbrev Moment (r m : ℕ) := (Fin r → Fin m) → (Fin r → Fin m) → ℂ

def iidMoment (r m : ℕ) : Moment r m :=
  fun x y => ∫ z, word x z * conj (word y z) ∂(iid m μ)

def modulation [NeZero N] (v : ZMod N) (x : Fin r → Fin (L+N)) :=
  ∏ u, ZMod.stdAddChar ((↑(x u).val : ZMod N)*v)

variable [NeZero N]

def shiftMoment (K : ℕ) (R : Moment r (K*N)) (i : Fin K) (a : Fin L) (v : ZMod N)
    (x y : Fin r → Fin (L+N)) :=
  if h : InWord N a x ∧ InWord N a y then
    modulation v x * conj (modulation v y) *
      R (localWord i a x h.1) (localWord i a y h.2)
  else 0

def aggregate (K N : ℕ) [NeZero N] (R : Moment r (K*N)) (w : Fin L → ℝ)
    (x y : Fin r → Fin (L+N)) :=
  ∑ a, ∑ i, ∑ v : ZMod N, (w a : ℂ) * shiftMoment K R i a v x y

def momentEnergy (K N : ℕ) [NeZero N] (R : Moment r (K*N)) (w : Fin L → ℝ) :=
  ∑ x, ∑ y, ‖aggregate K N R w x y‖^2

theorem shift_perm (R : Moment r (K*N)) (hR : ∀ x y, Same x y → R x y = 1)
    (i : Fin K) (a : Fin L) (v : ZMod N) {x y : Fin r → Fin (L+N)}
    (h : Same x y) :
    shiftMoment K R i a v x y = if InWord N a x then 1 else 0 := by
  unfold shiftMoment
  have hm : modulation v y = modulation v x := by
    obtain ⟨σ,rfl⟩ := h
    exact Equiv.prod_comp σ (fun u => ZMod.stdAddChar ((↑(x u).val : ZMod N)*v))
  by_cases hx : InWord N a x
  · have hy := (same_inside a h).mp hx
    rw [dite_eq_left ⟨hx,hy⟩,ite_eq_left hx,hR _ _ ((same_local _ _ _ _ _ _).mpr h),
      hm,Complex.mul_conj']
    simp [modulation,norm_prod,ZMod.stdAddChar_apply]
  simp [hx]

theorem aggregate_perm (R : Moment r (K*N)) (w : Fin L → ℝ)
    (hR : ∀ x y, Same x y → R x y = 1)
    {x y : Fin r → Fin (L+N)} (h : Same x y) :
    aggregate K N R w x y = ↑((K : ℝ)*N*∑ a, if InWord N a x then w a else 0) := by
  simp only [aggregate,shift_perm R hR _ _ _ h,mul_ite,mul_one,mul_zero,
    sum_const,card_univ,ZMod.card,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by by_cases h : InWord N i x <;> simp [h] ; ring

theorem iid_zero (w : Fin L → ℝ) {x y : Fin r → Fin (L+N)} (h : ¬Same x y) :
    aggregate K N (iidMoment μ r (K*N)) w x y = 0 := by
  unfold aggregate
  refine sum_eq_zero fun a _ => sum_eq_zero fun i _ => sum_eq_zero fun v _ => ?_
  unfold shiftMoment
  split_ifs with hh
  · have hn := mt (same_local i a x y hh.1 hh.2).mp h
    simp [iidMoment, word_integral, hn]
  simp

theorem energy_minimum (R : Moment r (K*N)) (w : Fin L → ℝ)
    (hR : ∀ x y, Same x y → R x y = 1) :
    momentEnergy K N (iidMoment μ r (K*N)) w ≤ momentEnergy K N R w := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : Same x y
  · have hi (u v : Fin r → Fin (K*N)) (huv : Same u v) : iidMoment μ r _ u v = 1 := by
      simp [iidMoment,word_integral,huv]
    rw [aggregate_perm _ w hi h,aggregate_perm R w hR h]
  rw [iid_zero μ w h]
  simp

theorem product_energy (w : Fin L → ℝ) (r : ℕ) :
    momentEnergy K N (iidMoment μ r (K*N)) w = (K : ℝ)^2*N^2 * weighted w N (P r) := by
  have hi (u v : Fin r → Fin (K*N)) (huv : Same u v) : iidMoment μ r _ u v = 1 := by
    simp [iidMoment,word_integral,huv]
  have he (a b : Fin L) : P r (overlap N a b) =
      ∑ x : Fin r → Fin (L+N), ∑ y : Fin r → Fin (L+N),
        if Same x y ∧ InWord N a x ∧ InWord N b x then (1 : ℝ) else 0 :=
    (both_count a b N r).symm
  simp only [momentEnergy,weighted,he,mul_sum]
  conv_rhs => rw [swap_four]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : Same x y
  · rw [aggregate_perm _ w hi h,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp only [h,true_and,sq,sum_mul,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : InWord N a x <;> by_cases hb : InWord N b x <;> simp [ha,hb] ; ring
  simp [iid_zero μ w h,h]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
