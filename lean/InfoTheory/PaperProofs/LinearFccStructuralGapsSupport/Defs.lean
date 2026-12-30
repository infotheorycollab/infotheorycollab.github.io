module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Proposition 1 for arbitrary projectively equivalent column families. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

abbrev V (K : Type) (k : ℕ) := Fin k → K
variable {K : Type} [Field K] [DecidableEq K] {k n l r t : ℕ}

def Valid (F : V K k →ₗ[K] V K l) (t : ℕ) (p : V K k → V K r) : Prop :=
  ∀ x y, F x ≠ F y → 2*t+1 ≤ hammingDist x y + hammingDist (p x) (p y)

inductive Mode where
  | unrestricted | linear | coset | cosetLinear | free

def Feasible (F : V K k →ₗ[K] V K l) (t r : ℕ) : Mode → Prop
  | .unrestricted => ∃ p : V K k → V K r, Valid F t p
  | .linear => ∃ p : V K k →ₗ[K] V K r, Valid F t p
  | .coset => ∃ p : V K l → V K r, Valid F t (p ∘ F)
  | .cosetLinear => ∃ p : V K l →ₗ[K] V K r, Valid F t (p.comp F)
  | .free => ∃ e : V K k →ₗ[K] V K (k+r), Function.Injective e ∧
      ∀ x y, F x ≠ F y → 2*t+1 ≤ hammingDist (e x) (e y)

def red (F : V K k →ₗ[K] V K l) (t : ℕ) (m : Mode) :=
  sInf {r : ℕ | Feasible F t r m}

def gaps (F : V K k →ₗ[K] V K l) (t : ℕ) : ℕ × ℕ :=
  (red F t .coset - red F t .unrestricted, red F t .linear - red F t .free)

def syndromeBall (F : V K k →ₗ[K] V K l) (s : ℕ) : Set (V K l) :=
  {z | ∃ x, F x = z ∧ hammingNorm x ≤ s}

def axis (i : Fin k) : V K k := fun j => if i = j then 1 else 0

/-- For a zero column any target index works with c = 0 when n > 0. -/
def Covered (F : V K k →ₗ[K] V K l) (G : V K n →ₗ[K] V K l) : Prop :=
  ∀ i, ∃ j : Fin n, ∃ c : K, F (axis i) = c • G (axis j)

def scatter (a : Fin k → Fin n) (c : V K k) : V K k →ₗ[K] V K n where
  toFun x := ∑ i, x i • (c i • axis (a i))
  map_add' x y := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' b x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_smul, Finset.smul_sum]

theorem scatter_dist (a : Fin k → Fin n) (c x y : V K k) :
    hammingDist (scatter a c x) (scatter a c y) ≤ hammingDist x y := by
  unfold hammingDist
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := a)
    (s := univ.filter fun i => x i ≠ y i))
  intro j hj
  by_contra hn
  apply (mem_filter.mp hj).2
  change (∑ i, x i • (c i • axis (a i))) j = (∑ i, y i • (c i • axis (a i))) j
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  by_cases ha : a i = j
  · have he : x i = y i := by
      by_contra hne
      exact hn (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hne⟩, ha⟩)
    rw [he]
  · simp [Pi.smul_apply, axis, ha]

theorem compress {F : V K k →ₗ[K] V K l} {G : V K n →ₗ[K] V K l}
    (h : Covered F G) :
    ∃ L : V K k →ₗ[K] V K n, (∀ x, G (L x) = F x) ∧
      ∀ x y, hammingDist (L x) (L y) ≤ hammingDist x y := by
  choose a c hc using h
  refine ⟨scatter a c, ?_, scatter_dist a c⟩
  intro x
  have expand : ∑ i, x i • (axis i : V K k) = x := by
    funext j
    simp only [Finset.sum_apply]
    simp [Pi.smul_apply, axis, mul_ite]
  change G (∑ i, x i • (c i • axis (a i))) = F x
  calc
    _ = ∑ i, x i • F (axis i) := by simp only [map_sum, map_smul, hc]
    _ = F (∑ i, x i • (axis i : V K k)) := by simp only [map_sum, map_smul]
    _ = F x := congrArg F expand

variable {F : V K k →ₗ[K] V K l} {G : V K n →ₗ[K] V K l}

theorem covered_of_nonzero (hn : 0 < n)
    (h : ∀ i, F (axis i) ≠ 0 → ∃ j : Fin n, ∃ c : K, F (axis i) = c • G (axis j)) :
    Covered F G := by
  intro i
  by_cases hi : F (axis i) = 0
  · exact ⟨⟨0, hn⟩, 0, by rw [hi, zero_smul]⟩
  exact h i hi

theorem covered_surjective (h : Covered F G) (hf : Function.Surjective F) :
    Function.Surjective G := by
  obtain ⟨L, he, _⟩ := compress h
  intro z
  obtain ⟨x, hx⟩ := hf z
  exact ⟨L x, (he x).trans hx⟩

theorem transfer (h : Covered F G) {m : Mode} (hm : m ≠ .free)
    (hg : Feasible G t r m) : Feasible F t r m := by
  obtain ⟨L, hL, hd⟩ := compress h
  have pull (p : V K n → V K r) (hp : Valid G t p) : Valid F t (p ∘ L) := by
    intro x y hxy
    exact (hp (L x) (L y) (by simpa only [hL] using hxy)).trans
      (Nat.add_le_add_right (hd x y) _)
  have factor (p : V K l → V K r) (hp : Valid G t (p ∘ G)) : Valid F t (p ∘ F) := by
    have he : (p ∘ G) ∘ L = p ∘ F := by funext x; simp only [Function.comp_apply, hL]
    rw [← he]
    exact pull _ hp
  cases m with
  | free => exact False.elim (hm rfl)
  | unrestricted =>
    obtain ⟨p, hp⟩ := hg
    exact ⟨p ∘ L, pull p hp⟩
  | linear =>
    obtain ⟨p, hp⟩ := hg
    exact ⟨p.comp L, pull p hp⟩
  | coset =>
    obtain ⟨p, hp⟩ := hg
    exact ⟨p, factor p hp⟩
  | cosetLinear =>
    obtain ⟨p, hp⟩ := hg
    exact ⟨p, factor p hp⟩

theorem dup_inv_sys (h : Covered F G) (h' : Covered G F) {m : Mode} (hm : m ≠ .free) :
    red F t m = red G t m := by
  unfold red
  apply congrArg sInf
  apply Set.ext
  intro r
  exact ⟨transfer h' hm, transfer h hm⟩

theorem dup_inv_balls (h : Covered F G) (h' : Covered G F) (s : ℕ) :
    syndromeBall F s = syndromeBall G s := by
  have fwd {u v : ℕ} {A : V K u →ₗ[K] V K l} {B : V K v →ₗ[K] V K l}
      (hc : Covered A B) : syndromeBall A s ⊆ syndromeBall B s := by
    obtain ⟨L, he, hd⟩ := compress hc
    rintro z ⟨x, hx, hs⟩
    refine ⟨L x, (he x).trans hx, le_trans ?_ hs⟩
    simpa only [map_zero, hammingDist_zero_right] using hd x 0
  exact Set.Subset.antisymm (fwd h) (fwd h')

open Module

omit [Field K] in
theorem dist_sum (x y : V K k) :
    hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := card_filter _ _

def join {M : Type} [AddCommGroup M] [Module K M]
    (u : M →ₗ[K] V K k) (v : M →ₗ[K] V K n) : M →ₗ[K] V K (k+n) where
  toFun x := Fin.addCases (motive := fun _ => K) (u x) (v x)
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' a x := by
    funext i
    cases i using Fin.addCases <;> simp

theorem join_dist {M : Type} [AddCommGroup M] [Module K M]
    (u : M →ₗ[K] V K k) (v : M →ₗ[K] V K n) (x y : M) :
    hammingDist (join u v x) (join u v y) =
      hammingDist (u x) (u y) + hammingDist (v x) (v y) := by
  rw [dist_sum, Fin.sum_univ_add, dist_sum, dist_sum]
  simp [join]

theorem linear_free (h : Feasible F t r .linear) : Feasible F t r .free := by
  obtain ⟨p, hp⟩ := h
  refine ⟨join LinearMap.id p, ?_, ?_⟩
  · intro x y he
    have hh := join_dist LinearMap.id p x y
    rw [he, hammingDist_self] at hh
    exact hammingDist_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hh.symm)
  · intro x y hxy
    rw [join_dist]
    exact hp x y hxy

/-- A classical linear code on the output symbols at redundancy r. -/
def ClassicalCode (K : Type) [Field K] [DecidableEq K] (l t r : ℕ) : Prop :=
  ∃ g : V K l →ₗ[K] V K (l+r), ∀ x y, x ≠ y → 2*t+1 ≤ hammingDist (g x) (g y)

omit [DecidableEq K] in
theorem rank_ker {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (f : M →ₗ[K] V K l) (hf : Function.Surjective f) :
    l + finrank K (LinearMap.ker f) = finrank K M := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf] at h
  simpa [V] using h

/-- Shorten at a nonzero coordinate of a kernel word. The shortened subspace
still maps onto the output, and deleting its common zero preserves distance. -/
theorem shorten {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (f : M →ₗ[K] V K l) (hf : Function.Surjective f)
    (e : M →ₗ[K] V K n) (he : Function.Injective e)
    (hd : ∀ x y, f x ≠ f y → 2*t+1 ≤ hammingDist (e x) (e y))
    (hn : n = finrank K M + r) : ClassicalCode K l t r := by
  induction n generalizing M
  all_goals
    by_cases hdim : finrank K M = l
    · rw [hdim] at hn
      obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
      have inv (x : V K l) : f (g x) = x := DFunLike.congr_fun hg x
      unfold ClassicalCode
      rw [← hn]
      refine ⟨e.comp g, fun x y hxy => hd _ _ ?_⟩
      rwa [inv, inv]
    have hl := rank_ker f hf
    have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      simp only [V, finrank_pi, Fintype.card_fin]; omega)
    obtain ⟨z, hz, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have hz0 : f z = 0 := hz
    have hnz : e z ≠ 0 := by rw [← map_zero e]; exact he.ne hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hnz
    change e z j ≠ 0 at hj
    try exact Fin.elim0 j
  · rename_i m ih _ _ _
    let a : M →ₗ[K] K := (LinearMap.proj j).comp e
    have sa : Function.Surjective a := by
      intro u
      refine ⟨(u / e z j) • z, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ hj
    let U := LinearMap.ker a
    have hU : 1 + finrank K U = finrank K M := by
      have h := a.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr sa] at h
      simpa [U] using h
    have hs : Function.Surjective (f.domRestrict U) := by
      intro w
      obtain ⟨x, rfl⟩ := hf w
      obtain ⟨u, hu⟩ : ∃ u : K, u * a z = a x := ⟨a x / a z, div_mul_cancel₀ _ hj⟩
      exact ⟨⟨x - u • z, by
        change a (x - u • z) = 0
        rw [map_sub, map_smul, smul_eq_mul, hu, sub_self]⟩, by
          change f (x - u • z) = f x
          rw [map_sub, map_smul, hz0, smul_zero, sub_zero]⟩
    let g : U →ₗ[K] V K m := LinearMap.pi fun i =>
      (LinearMap.proj (j.succAbove i)).comp (e.domRestrict U)
    have de (x y : U) : hammingDist (e x) (e y) = hammingDist (g x) (g y) := by
      have hx : e x j = 0 := x.property
      have hy : e y j = 0 := y.property
      rw [dist_sum, Fin.sum_univ_succAbove _ j, dist_sum, hx, hy]
      simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
      rfl
    refine ih _ hs g ?_ ?_ (by omega)
    · intro x y h
      have hh := de x y
      rw [h, hammingDist_self] at hh
      exact Subtype.ext (he (hammingDist_eq_zero.mp hh))
    · intro x y h
      rw [← de]
      exact hd _ _ h

theorem free_iff (hf : Function.Surjective F) :
    Feasible F t r .free ↔ ClassicalCode K l t r := by
  constructor
  · rintro ⟨e, he, hd⟩
    exact shorten F hf e he hd (by simp [V])
  rintro ⟨g, hg⟩
  obtain ⟨u, hu⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have inv (x : V K l) : F (u x) = x := DFunLike.congr_fun hu x
  let d := finrank K (LinearMap.ker F)
  let b := LinearEquiv.ofFinrankEq (R := K) (LinearMap.ker F) (V K d) (by simp [V, d])
  let proj := (LinearMap.id - u.comp F).codRestrict (LinearMap.ker F)
    (by intro x; simp [LinearMap.mem_ker, inv])
  let v := b.toLinearMap.comp proj
  have hk : l + d = k := by simpa [V] using rank_ker F hf
  have hn : k + r = d + (l + r) := by omega
  unfold Feasible
  rw [hn]
  refine ⟨join v (g.comp F), ?_, ?_⟩
  · intro x y h
    have hh := join_dist v (g.comp F) x y
    rw [h, hammingDist_self] at hh
    have hxy : F x = F y := by
      by_contra hne
      have hh' := hg _ _ hne
      simp only [LinearMap.comp_apply] at hh
      omega
    have hv : v x = v y := hammingDist_eq_zero.mp (by omega)
    have he := congrArg Subtype.val (b.injective hv)
    simpa [proj, hxy] using he
  · intro x y h
    rw [join_dist]
    exact le_trans (hg _ _ h) (Nat.le_add_left _ _)

theorem dup_inv (hf : Function.Surjective F) (hg : Function.Surjective G)
    (h : Covered F G) (h' : Covered G F) (m : Mode) : red F t m = red G t m := by
  by_cases hm : m = .free
  · subst m
    simp only [red, free_iff hf, free_iff hg]
  exact dup_inv_sys h h' hm

theorem dup_inv_gaps (hf : Function.Surjective F) (hg : Function.Surjective G)
    (h : Covered F G) (h' : Covered G F) : gaps F t = gaps G t := by
  simp only [gaps, dup_inv hf hg h h']

def copies (K : Type) [Field K] (l d : ℕ) : V K l →ₗ[K] V K (l*d) :=
  LinearMap.pi fun i => LinearMap.proj (finProdFinEquiv.symm i).1

theorem copies_dist {x y : V K l} (h : x ≠ y) (d : ℕ) :
    d ≤ hammingDist (copies K l d x) (copies K l d y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have he : #(univ : Finset (Fin d)) = d := by simp
  conv_lhs => rw [← he]
  refine card_le_card_of_injOn (fun a => finProdFinEquiv (i, a)) ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [copies, LinearMap.pi_apply, LinearMap.proj_apply, Equiv.symm_apply_apply] using hi⟩
  · intro a _ b _ hab
    exact congrArg Prod.snd (finProdFinEquiv.injective hab)

theorem feasible_some (F : V K k →ₗ[K] V K l) (t : ℕ) (m : Mode) :
    Feasible F t (l*(2*t+1)) m := by
  let p := copies K l (2*t+1)
  have h : Valid F t (p.comp F) :=
    fun _ _ hxy => le_trans (copies_dist hxy _) (Nat.le_add_left _ _)
  cases m with
  | unrestricted => exact ⟨p.comp F, h⟩
  | linear => exact ⟨p.comp F, h⟩
  | coset => exact ⟨p, h⟩
  | cosetLinear => exact ⟨p, h⟩
  | free => exact linear_free ⟨p.comp F, h⟩

theorem attained (F : V K k →ₗ[K] V K l) (t : ℕ) (m : Mode) :
    Feasible F t (red F t m) m :=
  Nat.sInf_mem (s := {r : ℕ | Feasible F t r m}) ⟨_, feasible_some F t m⟩

theorem red_le {m : Mode} (h : Feasible F t r m) : red F t m ≤ r :=
  Nat.sInf_le (s := {r : ℕ | Feasible F t r m}) h

theorem basic_order (F : V K k →ₗ[K] V K l) (t : ℕ) :
    red F t .unrestricted ≤ min (red F t .linear) (red F t .coset) ∧
    red F t .free ≤ red F t .linear ∧
    max (red F t .linear) (red F t .coset) ≤ red F t .cosetLinear := by
  obtain ⟨p, hp⟩ := attained F t .linear
  obtain ⟨u, hu⟩ := attained F t .coset
  obtain ⟨v, hv⟩ := attained F t .cosetLinear
  exact ⟨le_min (red_le ⟨p,hp⟩) (red_le ⟨u ∘ F,hu⟩),
    red_le (linear_free ⟨p,hp⟩), max_le (red_le ⟨v.comp F,hv⟩) (red_le ⟨v,hv⟩)⟩

/-- Nonzero columns represent points by their one-dimensional spans. -/
def points (F : V K k →ₗ[K] V K l) : Finset (Submodule K (V K l)) := by
  classical
  exact (univ.filter fun i => F (axis i) ≠ 0).image fun i => K ∙ F (axis i)

theorem mem_points {s : Submodule K (V K l)} :
    s ∈ points F ↔ ∃ i, F (axis i) ≠ 0 ∧ K ∙ F (axis i) = s := by
  classical
  simp [points]

theorem covered_points (hn : 0 < n) (hg : points F ⊆ points G) : Covered F G := by
  apply covered_of_nonzero hn
  intro i hi
  obtain ⟨j, _, h⟩ := mem_points.mp (hg (mem_points.mpr ⟨i,hi,rfl⟩))
  have hmem : F (axis i) ∈ K ∙ G (axis j) := h.symm ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨j,c,hc.symm⟩

omit [DecidableEq K] in
theorem has_column (hl : 0 < l) (hf : Function.Surjective F) :
    ∃ i, F (axis i) ≠ 0 := by
  by_contra! h
  let j : Fin l := ⟨0, hl⟩
  obtain ⟨x, hx⟩ := hf (axis j)
  have hz : F x = 0 := by
    conv_lhs => rw [pi_eq_sum_univ x]
    simp only [map_sum, map_smul]
    change ∑ i, x i • F (axis i) = 0
    simp [h]
  have := congrFun (hx.symm.trans hz) j
  simp [axis] at this

/-- The reduced matrix is the restriction to one coordinate for each projective point. -/
def columns (F : V K k →ₗ[K] V K l) (a : Fin n → Fin k) : V K n →ₗ[K] V K l :=
  F.comp (scatter a (fun _ => 1))

omit [DecidableEq K] in
theorem columns_axis (F : V K k →ₗ[K] V K l) (a : Fin n → Fin k) (i : Fin n) :
    columns F a (axis i) = F (axis (a i)) := by
  simp [columns, scatter, axis, ite_smul]

theorem representative_columns (F : V K k →ₗ[K] V K l) :
    ∃ a : Fin (points F).card → Fin k, Function.Injective a ∧
      (∀ i, F (axis (a i)) ≠ 0) ∧
      Function.Injective (fun i => K ∙ F (axis (a i))) ∧ points (columns F a) = points F := by
  let b := (points F).equivFin.symm
  have hc (i) := mem_points.mp (b i).property
  choose a ha he using hc
  have hi : Function.Injective (fun i => K ∙ F (axis (a i))) := by
    intro i j hij
    apply b.injective
    exact Subtype.ext ((he i).symm.trans (hij.trans (he j)))
  refine ⟨a, fun _ _ h => hi (congrArg (fun j => K ∙ F (axis j)) h), ha, hi, ?_⟩
  ext s
  rw [mem_points]
  simp only [columns_axis]
  constructor
  · rintro ⟨i, hz, rfl⟩
    exact mem_points.mpr ⟨a i,hz,rfl⟩
  intro hs
  obtain ⟨i, hi'⟩ := b.surjective ⟨s,hs⟩
  exact ⟨i,ha i,(he i).trans (congrArg Subtype.val hi')⟩

/-- Proposition 1, including any rescaling or reordering of the representatives. -/
theorem duplicate_column_invariance (hl : 0 < l) (hf : Function.Surjective F)
    (h : points G = points F) (t : ℕ) :
    Function.Surjective G ∧ (∀ m, red G t m = red F t m) ∧ gaps G t = gaps F t ∧
    ∀ s, syndromeBall G s = syndromeBall F s := by
  obtain ⟨i,hi⟩ := has_column hl hf
  obtain ⟨j,_,_⟩ := mem_points.mp (h.symm ▸ (mem_points.mpr ⟨i,hi,rfl⟩ :
    K ∙ F (axis i) ∈ points F) : K ∙ F (axis i) ∈ points G)
  have fg := covered_points (Fin.pos j) h.ge
  have gf := covered_points (Fin.pos i) h.le
  have hg := covered_surjective fg hf
  exact ⟨hg, dup_inv hg hf gf fg, dup_inv_gaps hg hf gf fg, dup_inv_balls gf fg⟩

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
