module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.BlockCodes
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Simplex
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Classification

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I J E : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [Fintype J]
  [AddCommGroup E] [Module F E] {C : Submodule F (I → F)}

/-- A splitting projection acts as either zero or the identity at each coordinate. -/
def Mask (U : E →ₗ[F] (I → F)) (P : E →ₗ[F] E) :=
  ∀ i, (∀ x, U (P x) i = 0) ∨ (∀ x, U (P x) i = U x i)

def Connected (U : E →ₗ[F] (I → F)) :=
  ∀ P, Mask U P → P = 0 ∨ P = LinearMap.id

def IndecomposableCode (C : Submodule F (I → F)) := Connected C.subtype

omit [Fintype I] [Fintype F] [DecidableEq F] in
theorem connected_range (U : E →ₗ[F] (I → F)) (hi : Function.Injective U)
    (hu : Connected U) : IndecomposableCode U.range := by
  let B := LinearEquiv.ofInjective U hi
  intro P hp
  let M := B.symm.toLinearMap.comp (P.comp B.toLinearMap)
  have hm (x : E) : U (M x) = (P (B x)).val :=
    congrArg Subtype.val (B.apply_symm_apply (P (B x)))
  have h : Mask U M := by
    intro i
    rcases hp i with h|h
    · exact .inl fun x => (congrFun (hm x) i).trans (h _)
    exact .inr fun x => (congrFun (hm x) i).trans (h _)
  rcases hu M h with h0|h1
  · left
    ext y i
    obtain ⟨x,rfl⟩ := B.surjective y
    exact congrFun ((hm x).symm.trans (by rw [h0,LinearMap.zero_apply,map_zero]; rfl)) i
  right
  ext y i
  obtain ⟨x,rfl⟩ := B.surjective y
  exact congrFun ((hm x).symm.trans (by rw [h1]; rfl)) i

omit [Fintype F] [DecidableEq F] in
theorem coord_span (C : Submodule F (I → F)) : ⊤ ≤ Submodule.span F (Set.range (coord C)) := by
  let W := Submodule.span F (Set.range (coord C))
  have h : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (show x = 0 from (Subtype.ext (funext fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx (coord C i)
        (Submodule.subset_span (Set.mem_range_self _)))))
  change ⊤ ≤ W
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),h]
  simp

def Rigid (C : Submodule F (I → F)) (v : Dual F C) :=
  ∀ P : C →ₗ[F] C, Mask C.subtype P → (∀ x, v (P x) = 0) → P = 0

omit [Fintype I] [Fintype F] [DecidableEq F] in
theorem rigid_vector (b : Basis J F (Dual F C)) (hb : Set.range b ⊆ Set.range (coord C))
    (a : J → Fˣ) : Rigid C (∑ j, (a j:F) • b j) := by
  intro P hp hv
  have hm (j : J) : ∃ k : F, P.dualMap (b j) = k • b j := by
    obtain ⟨i,hi⟩ := hb (Set.mem_range_self j)
    rw [← hi]
    rcases hp i with h|h
    · exact ⟨0,by rw [zero_smul]; exact LinearMap.ext h⟩
    exact ⟨1,by rw [one_smul]; exact LinearMap.ext h⟩
  choose k hk using hm
  have hz : ∑ j, ((a j:F)*k j) • b j = 0 := by
    have h : P.dualMap (∑ j, (a j:F) • b j) = 0 := LinearMap.ext hv
    simpa only [map_sum,map_smul,hk,smul_smul] using h
  have he : P.dualMap = 0 := by
    apply b.ext
    intro j
    have hj := Fintype.linearIndependent_iff.mp b.linearIndependent _ hz j
    rw [hk,(mul_eq_zero.mp hj).resolve_left (a j).ne_zero,zero_smul,LinearMap.zero_apply]
  ext x i
  exact LinearMap.congr_fun (LinearMap.congr_fun he (coord C i)) x

theorem avoid_small {A B J : Type*} [Fintype A] [Fintype J] (f : A → B) (g : J → B)
    (hi : Function.Injective f) (hc : Fintype.card J < Fintype.card A) :
    ∃ a, ∀ j, f a ≠ g j := by
  by_contra! h
  choose φ hφ using h
  have hφ' : Function.Injective φ := by
    intro x y e
    apply hi
    rw [hφ x,hφ y,e]
  exact hc.not_ge (Fintype.card_le_of_injective _ hφ')

theorem choose_rigid (C : Submodule F (I → F))
    (h : Fintype.card I * Fintype.card F < (Fintype.card F-1)^finrank F C) :
    ∃ v : Dual F C, Rigid C v ∧ ∀ i (a : F), v ≠ a • coord C i := by
  let b := Basis.ofSpan (coord_span C)
  let J := (linearIndepOn_empty F (id : Dual F C → Dual F C)).extend
    (Set.empty_subset (Set.range (coord C)))
  let := FiniteDimensional.fintypeBasisIndex b
  let f (a : J → Fˣ) := ∑ j, (a j:F) • b j
  have hf : Function.Injective f := by
    intro x y h
    have he : ∑ j, ((x j:F) - (y j:F)) • b j = 0 := by
      rw [sum_congr rfl (fun j _ => sub_smul (x j:F) (y j:F) (b j))]
      simp only [sum_sub_distrib]
      exact sub_eq_zero.mpr h
    exact funext fun j => Units.ext (sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ he j))
  have hc : Fintype.card (I × F) < Fintype.card (J → Fˣ) := by
    have hh : Fintype.card J = finrank F C :=
      (finrank_eq_card_basis b).symm.trans Subspace.dual_finrank_eq
    rw [Fintype.card_fun,hh,Fintype.card_prod,Fintype.card_units]
    exact h
  obtain ⟨a,ha⟩ := avoid_small f (fun x : I × F => x.2 • coord C x.1) hf hc
  exact ⟨f a,rigid_vector b (Basis.ofSpan_subset _) a,fun i t => ha (i,t)⟩

def Apart (v w : Dual F C) := ∀ a b : F, a • v + b • w = 0 → a = 0 ∧ b = 0

def Fresh (v w : Dual F C) := ∀ i (a b : F), coord C i ≠ a • v + b • w

theorem choose_fresh [Nonempty I] (hc : Effective C)
    (hr : Fintype.card I * Fintype.card F < (Fintype.card F-1)^finrank F C)
    (hs : Fintype.card I * (Fintype.card F * Fintype.card F) < Fintype.card F^finrank F C) :
    ∃ v w : Dual F C, Rigid C v ∧ Apart v w ∧ Fresh v w := by
  obtain ⟨v,hv,ha⟩ := choose_rigid C hr
  let := Fintype.ofInjective (fun f : Dual F C => (f : C → F))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let g (p : I × F × F) := p.2.1 • v + p.2.2 • coord C p.1
  have h : Fintype.card (I × F × F) < Fintype.card (Dual F C) := by
    rw [Fintype.card_prod,Fintype.card_prod,Module.card_eq_pow_finrank (K := F) (V := Dual F C),
      Subspace.dual_finrank_eq]
    exact hs
  obtain ⟨w,hw⟩ := avoid_small id g Function.injective_id h
  let i := Classical.arbitrary I
  have hv0 : v ≠ 0 := by simpa using ha i 0
  refine ⟨v,w,hv,?_,?_⟩
  · intro a b e
    by_cases hb : b = 0
    · rw [hb,zero_smul,add_zero] at e
      exact ⟨(smul_eq_zero.mp e).resolve_right hv0,hb⟩
    exfalso
    apply hw (i,-(b⁻¹*a),0)
    have h' := congrArg (fun u => b⁻¹ • u) e
    simp only [smul_add,smul_smul,inv_mul_cancel₀ hb,one_smul,smul_zero] at h'
    simpa [g,neg_smul (b⁻¹*a) v] using eq_neg_of_add_eq_zero_right h'
  intro j a b e
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at e
    have h1 : a ≠ 0 := fun h => coord_ne hc j (by rw [e,h,zero_smul])
    exact ha j a⁻¹ (by rw [e,inv_smul_smul₀ h1])
  apply hw (j,-(b⁻¹*a),b⁻¹)
  change w = -(b⁻¹*a) • v + b⁻¹ • coord C j
  rw [e,smul_add,inv_smul_smul₀ hb,smul_smul,neg_smul (b⁻¹*a) v,neg_add_cancel_left]

def addLine (v w : Dual F C) : C →ₗ[F] (I ⊕ Option F → F) :=
  concatenate C (simplex F) |>.comp
    ((LinearMap.id : C →ₗ[F] C).prod ((lineEval F).rangeRestrict.comp (v.prod w)))

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem line_inj (v w : Dual F C) : Function.Injective (addLine v w) :=
  fun _ _ e => Subtype.ext (funext fun i => congrFun e (.inl i))

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem line_connect {v w : Dual F C} (hv : Rigid C v) :
    IndecomposableCode (addLine v w).range := by
  apply connected_range _ (line_inj v w)
  intro P hp
  have hm : Mask C.subtype P := fun i => hp (.inl i)
  have he (x : C) : addLine v w x (.inr (some 0)) = v x := by
    change v x + 0*w x = v x
    simp
  rcases hp (.inr (some 0)) with h|h
  · exact .inl (hv _ hm (fun x => by rw [← he]; exact h x))
  right
  let Q := (LinearMap.id : C →ₗ[F] C) - P
  have hQ : Mask C.subtype Q := by
    intro i
    rcases hm i with hi|hi
    · right; intro x; exact sub_eq_self.mpr (hi x)
    left; intro x; exact sub_eq_zero.mpr (hi x).symm
  have hq : Q = 0 := hv _ hQ (fun x => by
    change v (x - P x) = 0
    rw [map_sub,← he,← he (P x),h,sub_self])
  exact (sub_eq_zero.mp hq).symm

theorem addLine_dvd {d : ℕ} (hd : DivisibleBy C d) (hq : d ∣ Fintype.card F)
    (v w : Dual F C) : DivisibleBy (addLine v w).range d := by
  rintro _ ⟨x,rfl⟩
  unfold wt
  rw [Fintype.sum_sum_type]
  exact dvd_add (hd _ x.property) (dvd_trans hq (simplex_dvd _ ⟨(v x,w x),rfl⟩))

def coeffs (t : Option F) : F × F :=
  match t with
  | none => (0,1)
  | some a => (1,a)

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem line_coord (v w : Dual F C) (t : Option F) (x : C) :
    addLine v w x (.inr t) = ((coeffs t).1 • v + (coeffs t).2 • w) x := by
  change lineEval F (v x,w x) t = _
  cases t <;> simp [lineEval,coeffs]

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem addLine_proj {v w : Dual F C} (hp : Projective C) (ha : Apart v w) (hf : Fresh v w) :
    Projective (addLine v w).range := by
  have hc (i : I) (t : Option F) (a : F) : ¬ ∀ x : C,
      x.val i = a * addLine v w x (.inr t) := by
    intro he
    apply hf i (a*(coeffs t).1) (a*(coeffs t).2)
    ext x
    change x.val i = _
    rw [he,line_coord]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  constructor
  · rintro (i|t)
    · obtain ⟨x,hx,hxi⟩ := hp.1 i
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,hxi⟩
    by_contra! h
    have hh := ha (coeffs t).1 (coeffs t).2 (LinearMap.ext (fun x =>
      (line_coord v w t x).symm.trans (h _ ⟨x,rfl⟩)))
    cases t <;> simp [coeffs] at hh
  rintro (i|s) (j|t) hn ⟨a,he⟩
  · apply hp.2 i j (fun h => hn (by rw [h]))
    exact ⟨a,fun x hx => he _ ⟨⟨x,hx⟩,rfl⟩⟩
  · exact hc i t a fun x => he _ ⟨x,rfl⟩
  · exact hc j s (a:F)⁻¹ fun x => by rw [he _ ⟨x,rfl⟩,inv_mul_cancel_left₀ a.ne_zero]; rfl
  have hh := ha ((coeffs s).1 - a*(coeffs t).1) ((coeffs s).2 - a*(coeffs t).2) (by
    ext x
    have h := he _ ⟨x,rfl⟩
    rw [line_coord,line_coord] at h
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at h ⊢
    linear_combination h)
  apply hn
  rcases hh with ⟨h1,h2⟩
  cases s <;> cases t <;> simp [coeffs,a.ne_zero,sub_eq_zero] at h1 h2 ⊢
  rwa [← h1,one_mul] at h2

theorem addLine_hull (v w : Dual F C) (e : ℕ) :
    hMax e (addLine v w).range ≤ hMax e C + 2 := by
  let U := addLine v w
  let B := LinearEquiv.ofInjective U (line_inj _ _)
  obtain ⟨z,hz⟩ := hMax_attained e U.range
  let H := (scaledHull e U.range z).map B.symm.toLinearMap
  let L : H →ₗ[F] (F × F) := (v.prod w).comp H.subtype
  let G := scaledHull e C (z ∘ Sum.inl)
  have h : L.ker.map H.subtype ≤ G := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    have h0 : (v x.val,w x.val) = (0,0) := hx
    have hv := congrArg Prod.fst h0
    have hw := congrArg Prod.snd h0
    change v x.val = 0 at hv
    change w x.val = 0 at hw
    have hm : B x.val ∈ scaledHull e U.range z := by
      obtain ⟨a,ha,hxa⟩ := x.property
      change B.symm a = x.val at hxa
      rw [← hxa,B.apply_symm_apply]
      exact ha
    have hh := hm (U ⟨y,hy⟩) ⟨_,rfl⟩
    change form e _ (addLine v w x.val) _ = 0 at hh
    unfold form at hh
    rw [Fintype.sum_sum_type] at hh
    have hzero (t : Option F) : addLine v w x.val (.inr t) = 0 := by
      rw [line_coord]
      simp [hv,hw]
    simp only [hzero,mul_zero,zero_mul,sum_const_zero,add_zero] at hh
    exact hh
  have hker := Submodule.finrank_mono h
  rw [Submodule.finrank_map_subtype_eq] at hker
  have h1 := hker.trans (hull_le_max _ _ _)
  have h2 := LinearMap.finrank_range_add_finrank_ker (K := F) (V := H) (V₂ := F × F) L
  have h3 := L.range.finrank_le
  rw [Module.finrank_prod,finrank_self] at h3
  have h4 : finrank F H = hMax e U.range := by
    rw [hz]
    exact LinearEquiv.finrank_map_eq _ _
  change hMax e U.range ≤ _
  omega

theorem connect_projective [Nonempty I] {d e : ℕ} (hc : Projective C) (hd : DivisibleBy C d)
    (hq : d ∣ Fintype.card F)
    (hr : Fintype.card I * Fintype.card F < (Fintype.card F-1)^finrank F C)
    (hs : Fintype.card I * (Fintype.card F * Fintype.card F) < Fintype.card F^finrank F C) :
    ∃ D : Submodule F (I ⊕ Option F → F), Projective D ∧ IndecomposableCode D ∧
      DivisibleBy D d ∧ finrank F D = finrank F C ∧ hMax e D ≤ hMax e C + 2 := by
  obtain ⟨v,w,hv,ha,hf⟩ := choose_fresh hc.1 hr hs
  exact ⟨_,addLine_proj hc ha hf,line_connect hv,addLine_dvd hd hq _ _,
    LinearMap.finrank_range_of_inj (line_inj v w),addLine_hull _ _ _⟩
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module Exposure
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  {C : Submodule F (I → F)} {k q n t m p l : ℕ} [CharP F p]

omit [DecidableEq F] in
theorem frob_short (hq : Fintype.card F = p^m) (hl : l < m)
    (h : ∀ z : F, z^(p^l) = z) : l = 0 := by
  by_contra hl0
  have hp := CharP.char_is_prime F p
  have he := one_lt_pow₀ hp.one_lt hl0
  have hlt := Nat.pow_lt_pow_right hp.one_lt hl
  have hu (u : Fˣ) : u^(p^l-1) = 1 := by
    apply mul_right_cancel (b := u)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),one_mul]
    exact Units.ext (by simpa using h (u:F))
  have := Nat.le_of_dvd (by omega : 0 < p^l-1)
    ((FiniteField.forall_pow_eq_one_iff F _).mp hu)
  omega

omit [DecidableEq F] in
theorem frob_width (hq : Fintype.card F = p^m) (hl : l < m)
    [ExpChar F p] : width (iterateFrobeniusEquiv F p l) =
      if l = 0 ∨ m = 2*l then 1 else 2 := by
  have he (z : F) : (z^(p^l))^(p^l) = z^(p^(2*l)) := by
    rw [← pow_mul,← pow_add,two_mul]
  unfold width
  change (if ∀ z : F, (z^(p^l))^(p^l) = z then 1 else 2) = _
  simp only [he]
  by_cases hh : l = 0 ∨ m = 2*l
  · rw [ite_eq_left hh,ite_eq_left]
    intro z
    rcases hh with h|h
    · simp [h]
    rw [← h,← hq,FiniteField.pow_card]
  rw [ite_eq_right hh,ite_eq_right]
  intro h
  by_cases ht : 2*l < m
  · have := frob_short hq ht h
    omega
  have h' (z : F) : z^(p^(2*l-m)) = z := by
    have hz := h z
    conv_lhs at hz => rw [← Nat.sub_add_cancel (show m ≤ 2*l by omega),pow_add,pow_mul,← hq,
      FiniteField.pow_card]
    exact hz
  have := frob_short hq (by omega) h'
  omega

theorem sparse_blocks (hq : 3 < q) (hk : 10 ≤ k) (ht : t ≤ 9*k)
    (hn : 9*n*(q*q) ≤ k) :
    t*n*q < (q-1)^k ∧ t*n*(q*q) < q^k := by
  have hs : t*n*(q*q) ≤ k^2 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n ht)).trans
      ((show 9*k*n*(q*q) = k*(9*n*(q*q)) by ring).le.trans
        ((Nat.mul_le_mul_left k hn).trans_eq (sq k).symm))
  have h1 : k^2 < 2^k := (show k^2 ≤ k^3 by
    exact Nat.pow_le_pow_right (by omega) (by decide)).trans_lt (cube_lt hk)
  have h2 : t*n*q ≤ t*n*(q*q) := Nat.mul_le_mul_left _ (by nlinarith)
  exact ⟨((h2.trans hs).trans_lt h1).trans_le (Nat.pow_le_pow_left (by omega) _),
    (hs.trans_lt h1).trans_le (Nat.pow_le_pow_left (by omega) _)⟩

theorem delta_divides (hq : 3 < p^m) : delta p l ∣ p^m := by
  have hm : m ≠ 0 := by intro h; simp [h] at hq
  unfold delta
  split
  next h =>
    rw [h.1] at hq ⊢
    exact pow_dvd_pow 2 (show 2 ≤ m from by
      by_contra! h
      rw [show m = 1 by omega] at hq
      omega)
  exact dvd_pow_self _ hm

def mainTerm (q N m l k : ℕ) :=
  if l = 0 ∨ m = 2*l then Real.sqrt (2 * rate q N * k)
  else Real.sqrt (rate q N * k)

omit [DecidableEq F] in
theorem leading_eq [ExpChar F p] (hq : Fintype.card F = p^m) (hl : l < m) (N k : ℕ) :
    leading (rate (Fintype.card F) N) (width (iterateFrobeniusEquiv F p l)) k =
      mainTerm (Fintype.card F) N m l k := by
  rw [frob_width hq hl]
  unfold mainTerm leading
  split <;> simp only [Nat.cast_one,Nat.cast_ofNat,div_one]
  congr 1
  ring

/-- Every failing seed gives the stated constants. The projective branch
constructs witnesses directly, even without assuming an indecomposable seed. -/
theorem seed_dichotomy (hq : Fintype.card F = p^m) (hl : l < m)
    (hq' : 3 < Fintype.card F) (hc : Effective C) (hd : DivisibleBy C (delta p l))
    (hb : hMax (p^l) C < finrank F C) :
    let N := (grams (p^l) C).card
    let a := rate (Fintype.card F) N
    let q := Fintype.card F
    let r := Fintype.card I
    1 ≤ N ∧ ∀ k ≥ start q r N + 9*r*(q*q),
      (muStar F p l k : ℝ) ≤ mainTerm q N m l k + offset a + 1 ∧
      (Projective C → ∃ t, ∃ D : Submodule F ((Fin t × I) ⊕ Option F → F),
        Projective D ∧ IndecomposableCode D ∧ DivisibleBy D (delta p l) ∧
        finrank F D = k ∧ (hMax (p^l) D : ℝ) ≤ mainTerm q N m l k + offset a + 3) := by
  intro N a q r
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  refine ⟨gram_positive _ _,?_⟩
  intro k hk
  have hk' : start q r N ≤ k := by omega
  have hk10 : 10 ≤ k := by unfold start at hk; omega
  obtain ⟨t,ht,D,hE,hD,hkD,hH,hP⟩ := large_codes (e := p^l)
    (σ := iterateFrobeniusEquiv F p l) (fun _ => rfl) hq' hb hc hd hk'
  rw [leading_eq hq hl] at hH
  constructor
  · exact (Nat.cast_le.mpr (upper_witness D hE hD hkD le_rfl)).trans hH
  intro hproj
  obtain ⟨hr,hs⟩ := sparse_blocks hq' hk10 ht (n := r) (by change 9*r*(q*q) ≤ k; omega)
  have hq0 : delta p l ∣ Fintype.card F := by rw [hq]; exact delta_divides (hq ▸ hq')
  let : Nonempty (Fin t × I) := by
    by_contra! h
    have := D.finrank_le
    rw [finrank_pi,Fintype.card_eq_zero,hkD] at this
    omega
  obtain ⟨D',hP',hI,hD',hk',hH'⟩ := connect_projective (e := p^l) (hP hproj) hD hq0
    (by rw [Fintype.card_prod,Fintype.card_fin,hkD]; exact hr)
    (by rw [Fintype.card_prod,Fintype.card_fin,hkD]; exact hs)
  refine ⟨t,D',hP',hI,hD',hk'.trans hkD,?_⟩
  have H : (hMax (p^l) D' : ℝ) ≤ hMax (p^l) D + (2:ℝ) := by exact_mod_cast hH'
  change (hMax (p^l) D : ℝ) ≤ mainTerm q N m l k + offset a + 1 at hH
  linarith

/-- Failure of universal fullness is equivalent to existence of a failing seed.
Apply seed_dichotomy to any such seed. -/
theorem dichotomy (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p l : ℕ) [CharP F p] :
    (¬ ∀ k ≥ 1, muStar F p l k = k) ↔
    ∃ n, ∃ C : Submodule F (Fin n → F), Effective C ∧ DivisibleBy C (delta p l) ∧
      hMax (p^l) C < finrank F C := by
  constructor
  · intro h
    push Not at h
    obtain ⟨k,_,hk⟩ := h
    obtain ⟨n,C,hc,hd,hk',hh⟩ := Nat.sInf_mem (candidates (F := F) (p := p) l k)
    refine ⟨n,C,hc,hd,?_⟩
    rw [hk',hh]
    exact lt_of_le_of_ne (muStar_le _ _) hk
  rintro ⟨n,C,hc,hd,hh⟩ h
  have hm := upper_witness C hc hd rfl le_rfl
  rw [h _ (by omega)] at hm
  omega

omit [Fintype F] [DecidableEq F] in
theorem simplex_proj : Projective (simplex F) := by
  refine ⟨simplex_eff,?_⟩
  rintro i j hn ⟨a,ha⟩
  have h1 := ha _ ⟨(1,0),rfl⟩
  have h2 := ha _ ⟨(0,1),rfl⟩
  apply hn
  cases i <;> cases j <;> simp [lineEval] at h1 h2 ⊢
  · exact a.ne_zero h1.symm
  · rw [← h1,one_mul] at h2; exact h2
end
end InfoTheory.PaperProofs.DivisibleMonomialHull
