module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Barriers
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem quadratic_roots (U : Finset K) (a b c : K) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hz : ∀ x ∈ U, a*x^2 + b*x + c = 0) : U.card ≤ 2 := by
  by_contra! hl
  obtain ⟨x,y,z,hx,hy,hz',hxy,hxz,hyz⟩ := two_lt_card_iff.mp hl
  have hd (t : K) (ht : t ∈ U) (hxt : x ≠ t) : a * (x+t) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxt)
    linear_combination hz x hx - hz t ht
  have ha : a = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination hd y hy hxy - hd z hz' hxz
  have hb := hd y hy hxy
  have hc := hz x hx
  simp [ha] at hb
  simp [ha,hb] at hc
  exact h.elim (· ha) (fun h' => h'.elim (· hb) (· hc))

variable (Φ : K[X] →ₗ[K] K)

def moment (S : Finset K) (r : ℕ) := Φ (X^r * Lagrange.nodal S id)
def delta (S : Finset K) (r : ℕ) :=
  moment Φ S (r+1) ^ 2 - moment Φ S r * moment Φ S (r+2)

theorem insert_moment {S : Finset K} {x : K} (hx : x ∉ S) (r : ℕ) :
    moment Φ (insert x S) r = moment Φ S (r+1) - x * moment Φ S r := by
  unfold moment
  rw [Lagrange.nodal_eq,prod_insert hx,id_eq,← Lagrange.nodal_eq,
    show X^r * ((X - C x) * Lagrange.nodal S id) =
      X^(r+1) * Lagrange.nodal S id - x • (X^r * Lagrange.nodal S id) by
        rw [← C_mul',pow_succ]; ring,map_sub,map_smul,smul_eq_mul]

theorem insert_delta {S : Finset K} {x : K} (hx : x ∉ S) (r : ℕ) :
    delta Φ (insert x S) r = delta Φ S r * x^2 +
      (moment Φ S r * moment Φ S (r+3) - moment Φ S (r+1) * moment Φ S (r+2))*x +
        delta Φ S (r+1) := by
  unfold delta
  simp_rw [insert_moment Φ hx]
  ring

def good (T : Finset K) (k j : ℕ) :=
  (T.powersetCard j).filter fun S => ∃ r, r+j+2 ≤ k ∧ delta Φ S r ≠ 0

theorem good_step {T : Finset K} {k j : ℕ} (hj : j+3 ≤ k)
    {S : Finset K} (hs : S ∈ good Φ T k j) :
    T.card - 2 - j ≤ ((good Φ T k (j+1)).bipartiteAbove (· ⊆ ·) S).card := by
  obtain ⟨hs,r,hr,hne⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
  let s := r-1
  have hs' : s+(j+1)+2 ≤ k := by unfold s; omega
  let U := T \ S
  let B := U.filter fun x => delta Φ (insert x S) s = 0
  have hb : B.card ≤ 2 := by
    apply quadratic_roots B (delta Φ S s)
      (moment Φ S s * moment Φ S (s+3) - moment Φ S (s+1)*moment Φ S (s+2))
      (delta Φ S (s+1))
    · by_cases h : r = 0
      · exact Or.inl (by simpa [s,h] using hne)
      exact Or.inr (Or.inr (by rwa [show s+1 = r by unfold s; omega]))
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rwa [← insert_delta Φ (mem_sdiff.mp hx).2]
  have hu : U.card = T.card - j := by rw [show U = T \ S from rfl,card_sdiff_of_subset hsub,hcard]
  have hl : T.card - 2 - j ≤ (U \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ U from filter_subset _ _)]
    omega
  apply hl.trans
  apply card_le_card_of_injOn (fun x => insert x S)
  · intro x hx
    obtain ⟨hu,hb⟩ := mem_sdiff.mp hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hu
    exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset ht hsub,by rw [card_insert_of_notMem hn,hcard]⟩,
       s,hs', fun h => hb (mem_filter.mpr ⟨hu,h⟩)⟩,subset_insert _ _⟩
  intro a ha b _ he
  change insert a S = insert b S at he
  have h : a ∈ insert b S := he ▸ mem_insert_self a S
  exact (mem_insert.mp h).resolve_right (mem_sdiff.mp (mem_sdiff.mp ha).1).2

/-- The telescoping lower bound directly on unordered sets. The printed
fraction times choose(N,j) simplifies to choose(N-2,j). -/
theorem good_lower {T : Finset K} {k : ℕ}
    (h : ∃ r, r+2 ≤ k ∧ delta Φ ∅ r ≠ 0) {j : ℕ} (hj : j+2 ≤ k) :
    (T.card-2).choose j ≤ (good Φ T k j).card := by
  induction j with
  | zero =>
    rw [Nat.choose_zero_right]
    exact card_pos.mpr ⟨∅,mem_filter.mpr ⟨by simp,by simpa using h⟩⟩
  | succ j ih =>
    have ha {S} (hS : S ∈ good Φ T k j) := good_step Φ (T := T) (k := k) (j := j) (by omega) hS
    have hb (R) (hr : R ∈ good Φ T k (j+1)) :
        ((good Φ T k j).bipartiteBelow (· ⊆ ·) R).card ≤ j+1 := by
      have he := (mem_powersetCard.mp (mem_filter.mp hr).1).2
      have hh : (good Φ T k j).bipartiteBelow (· ⊆ ·) R ⊆ R.powersetCard j := by
        intro S hs
        obtain ⟨hS,hsub⟩ := (mem_bipartiteBelow _).mp hs
        exact mem_powersetCard.mpr ⟨hsub,(mem_powersetCard.mp (mem_filter.mp hS).1).2⟩
      have hu := card_le_card hh
      rw [card_powersetCard,he,Nat.choose_succ_self_right] at hu
      exact hu
    have hd := card_nsmul_le_card_nsmul (fun S R : Finset K => S ⊆ R)
      (fun S hS => ha hS) hb
    simp only [smul_eq_mul] at hd
    apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
    rw [Nat.choose_succ_right_eq]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans hd


/-- H(N,P,m) by removing one pair. Either both or exactly one is selected. -/
def H : ℕ → ℕ → ℕ → ℕ
  | N, 0, m => N.choose m
  | _, _+1, 0 => 0
  | N, p+1, 1 => 2 * H (N-2) p 0
  | N, p+1, m+2 => 2 * H (N-2) p (m+1) + H (N-2) p m
termination_by _ p _ => p

theorem H_le {N p : ℕ} (hn : 2*p ≤ N) (m : ℕ) :
    H N p m ≤ 3^p * 2^(N-2*p) := by
  induction p generalizing N m with
  | zero => simpa [H] using Nat.choose_le_two_pow N m
  | succ p ih =>
    rw [pow_succ,show N-2*(p+1) = N-2-2*p by omega]
    have hb := ih (N := N-2) (by omega)
    rcases m with _ | _ | m
    · rw [H]; exact Nat.zero_le _
    · rw [H]; nlinarith [hb 0]
    · rw [H]; nlinarith [hb (m+1),hb m]

section Matching
variable {α : Type*} [DecidableEq α] (R : α → α → Prop)

def paired (T : Finset α) := T.filter fun x => ∃ y ∈ T, x ≠ y ∧ R x y
def covers (T : Finset α) (m : ℕ) := (T.powersetCard m).filter fun S =>
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → R x y → x ∈ S ∨ y ∈ S

theorem paired_erase (hs : ∀ x y, R x y → R y x)
    (hu : ∀ x y z, R x y → R x z → y = z) {T : Finset α}
    {x y : α} (hr : R x y) :
    (paired R T).card ≤ (paired R ((T.erase x).erase y)).card + 2 := by
  have he : ((paired R T).erase x).erase y ⊆ paired R ((T.erase x).erase y) := by
    intro a ha
    obtain ⟨hay,ha⟩ := mem_erase.mp ha
    obtain ⟨hax,ha⟩ := mem_erase.mp ha
    obtain ⟨ha,b,hb,hab,h⟩ := mem_filter.mp ha
    have hbx : b ≠ x := by
      rintro rfl
      exact hay (hu _ _ _ (hs _ _ h) hr)
    have hby : b ≠ y := by
      rintro rfl
      exact hax (hu _ _ _ (hs _ _ h) (hs _ _ hr))
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hay,mem_erase.mpr ⟨hax,ha⟩⟩,
      b,mem_erase.mpr ⟨hby,mem_erase.mpr ⟨hbx,hb⟩⟩,hab,h⟩
  have hl := card_le_card he
  have ha := pred_card_le_card_erase (a := x) (s := paired R T)
  have hb := pred_card_le_card_erase (a := y) (s := (paired R T).erase x)
  omega

theorem cover_remove {T S : Finset α} {m : ℕ} (hS : S ∈ covers R T (m+1))
    {x : α} (hx : x ∈ S) : S.erase x ∈ covers R (T.erase x) m := by
  obtain ⟨hS,h⟩ := mem_filter.mp hS
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
  refine mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨erase_subset_erase _ hsub,by rw [card_erase_of_mem hx,hc]; omega⟩,?_⟩
  intro a ha b hb hab hr
  obtain ⟨hax,ha⟩ := mem_erase.mp ha
  obtain ⟨hbx,hb⟩ := mem_erase.mp hb
  simpa [mem_erase,hax,hbx] using h a ha b hb hab hr

theorem cover_skip {T S : Finset α} {m : ℕ} (hS : S ∈ covers R T m)
    {x : α} (hx : x ∉ S) : S ∈ covers R (T.erase x) m := by
  obtain ⟨hS,h⟩ := mem_filter.mp hS
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨fun a ha => mem_erase.mpr ⟨fun he => hx (he ▸ ha),hsub ha⟩,hc⟩,
    fun a ha b hb => h a (mem_erase.mp ha).2 b (mem_erase.mp hb).2⟩

theorem cover_split {T : Finset α} {x y : α} (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (hxy : R x y) (m : ℕ) :
    let U := (T.erase x).erase y
    (covers R T (m+1)).card ≤ 2 * (covers R U m).card +
      if m = 0 then 0 else (covers R U (m-1)).card := by
  intro U
  let A := (covers R U m).image (insert x)
  let B := (covers R U m).image (insert y)
  let C := if m = 0 then ∅ else (covers R U (m-1)).image (fun W => insert x (insert y W))
  have he : covers R T (m+1) ⊆ A ∪ B ∪ C := by
    intro S hS
    have hh := (mem_filter.mp hS).2 x hx y hy hne hxy
    by_cases hxS : x ∈ S
    · have hu := cover_remove R hS hxS
      by_cases hyS : y ∈ S
      · have hy' := mem_erase.mpr ⟨hne.symm,hyS⟩
        have h0 : m ≠ 0 := by
          have hc := (mem_powersetCard.mp (mem_filter.mp hu).1).2
          have hp := card_pos.mpr (show (S.erase x).Nonempty from ⟨y,hy'⟩)
          omega
        rw [show m = m-1+1 by omega] at hu
        apply mem_union_right
        unfold C
        rw [ite_eq_right h0]
        exact mem_image.mpr ⟨_,cover_remove R hu hy',by rw [insert_erase hy',insert_erase hxS]⟩
      apply mem_union_left
      apply mem_union_left
      exact mem_image.mpr ⟨_,cover_skip R hu (fun h => hyS (mem_erase.mp h).2),insert_erase hxS⟩
    have hyS := hh.resolve_left hxS
    apply mem_union_left
    apply mem_union_right
    exact mem_image.mpr ⟨_,cover_remove R (cover_skip R hS hxS) hyS,insert_erase hyS⟩
  have ha : A.card ≤ (covers R U m).card := card_image_le
  have hb : B.card ≤ (covers R U m).card := card_image_le
  have hc : C.card ≤ if m = 0 then 0 else (covers R U (m-1)).card := by
    unfold C
    split
    · simp
    exact card_image_le
  have hd := card_le_card he
  have hu := card_union_le A B
  have hv := card_union_le (A ∪ B) C
  omega

theorem cover_count (hs : ∀ x y, R x y → R y x)
    (hu : ∀ x y z, R x y → R x z → y = z) {T : Finset α} {p : ℕ}
    (hp : 2*p ≤ (paired R T).card) (m : ℕ) : (covers R T m).card ≤ H T.card p m := by
  induction p generalizing T m with
  | zero =>
    rw [H,← card_powersetCard]
    exact card_filter_le _ _
  | succ p ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (paired R T).card by omega)
    obtain ⟨hx,y,hy,hne,hxy⟩ := mem_filter.mp hx
    have he := paired_erase R hs hu (T := T) hxy
    let U := (T.erase x).erase y
    have hp' : 2*p ≤ (paired R U).card := by unfold U; omega
    have hc : U.card = T.card - 2 := by
      unfold U
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩),card_erase_of_mem hx]
      omega
    cases m with
    | zero =>
      rw [H]
      have hz : covers R T 0 = ∅ := by
        ext S
        simp only [covers,mem_filter,mem_powersetCard,card_eq_zero,notMem_empty,iff_false]
        rintro ⟨⟨_,rfl⟩,h⟩
        simpa using h x hx y hy hne hxy
      simp [hz]
    | succ m =>
      apply (cover_split R hx hy hne hxy m).trans
      have hb := ih hp'
      rw [hc] at hb
      cases m with
      | zero => simpa [H] using Nat.mul_le_mul_left 2 (hb 0)
      | succ m =>
        rw [H,ite_eq_right (by omega : m+1 ≠ 0),Nat.add_sub_cancel]
        exact Nat.add_le_add (Nat.mul_le_mul_left 2 (hb (m+1))) (hb m)
end Matching

section Involutions
variable [Fintype K]

def edge (a b c x y : K) := a*x*y+b*(x+y)+c = 0

omit [Fintype K] [DecidableEq K] in
theorem edge_symm {a b c x y : K} (h : edge a b c x y) : edge a b c y x := by
  unfold edge at *
  linear_combination h

omit [Fintype K] [DecidableEq K] in
theorem edge_unique {a b c : K} (hne : b^2-a*c ≠ 0) (x y z : K)
    (hy : edge a b c x y) (hz : edge a b c x z) : y = z := by
  unfold edge at *
  have hx : a*x+b ≠ 0 := by
    intro he
    apply hne
    linear_combination (b+a*y)*he - a*hy
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hx
  linear_combination hy - hz

theorem edge_count {a b c : K} (hne : b^2-a*c ≠ 0) (h2 : (2 : K) ≠ 0) (T : Finset K) :
    2*T.card ≤ (paired (edge a b c) T).card + Fintype.card K + 3 := by
  let D := T.filter fun x => a*x+b = 0
  let L := T.filter fun x => edge a b c x x
  let U := T \ (D ∪ L ∪ paired (edge a b c) T)
  have hd : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have h := (mem_filter.mp hx).2
    have h' := (mem_filter.mp hy).2
    by_cases ha : a = 0
    · simp [ha] at h
      simp [ha,h] at hne
    exact mul_left_cancel₀ ha (add_right_cancel (h.trans h'.symm))
  have hL : L.card ≤ 2 := by
    apply quadratic_roots L a (2*b) c
    · by_cases ha : a = 0
      · have hb : b ≠ 0 := by intro hb; simp [ha,hb] at hne
        exact Or.inr (Or.inl (mul_ne_zero h2 hb))
      exact Or.inl ha
    intro x hx
    have h := (mem_filter.mp hx).2
    unfold edge at h
    linear_combination h
  let f := fun x => -(b*x+c)/(a*x+b)
  have he (x) (hx : x ∈ U) : edge a b c x (f x) := by
    obtain ⟨ht,hx⟩ := mem_sdiff.mp hx
    have h : a*x+b ≠ 0 := fun h => hx (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)))
    unfold edge
    have hf : f x * (a*x+b) = -(b*x+c) := div_mul_cancel₀ _ h
    linear_combination hf
  have hu : U.card ≤ Tᶜ.card := by
    apply card_le_card_of_injOn f
    · intro x hx
      apply mem_compl.mpr
      intro hf
      have h := he x hx
      obtain ⟨ht,hx⟩ := mem_sdiff.mp hx
      apply hx
      by_cases hx : x = f x
      · rw [← hx] at h
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,h⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨ht,f x,hf,hx,h⟩)
    intro x hx y hy h
    have hh := edge_symm (he x hx)
    rw [h] at hh
    exact edge_unique hne _ _ _ hh (edge_symm (he y hy))
  rw [card_compl] at hu
  have hh := card_union_le D L
  have hh' := card_union_le (D ∪ L) (paired (edge a b c) T)
  have h := card_le_card (show T ⊆ U ∪ (D ∪ L ∪ paired (edge a b c) T) by unfold U; grind)
  have h' := card_union_le U (D ∪ L ∪ paired (edge a b c) T)
  have := card_le_univ T
  omega

/-- The q² parameter space: assign the diagonal v=u² to the affine
maps x ↦ -x-u. The other parameters have a nonzero quadratic coefficient. -/
def rel (p : K × K) := if p.2 = p.1^2 then edge 0 1 p.1 else edge 1 p.1 p.2

omit [Fintype K] in
theorem encode_edge {a b c : K} (h : b^2-a*c ≠ 0) :
    ∃ p : K × K, ∀ x y, rel p x y → edge a b c x y := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro hb; simp [ha,hb] at h
    refine ⟨(c/b,(c/b)^2),?_⟩
    intro x y hxy
    simp [rel,edge] at hxy
    unfold edge
    rw [ha,zero_mul,zero_mul,zero_add]
    have he : b*(c/b) = c := mul_div_cancel₀ _ hb
    linear_combination b*hxy - he
  have hp : c/a ≠ (b/a)^2 := by
    intro he
    field_simp at he
    apply h
    linear_combination -he
  refine ⟨(b/a,c/a),?_⟩
  intro x y hxy
  simp [rel,hp,edge] at hxy
  unfold edge
  field_simp at hxy
  linear_combination hxy

theorem rel_upper (T : Finset K) (h2 : (2 : K) ≠ 0) {p : ℕ}
    (hp : 2*p + Fintype.card K + 3 ≤ 2*T.card) (m : ℕ) (t : K × K) :
    (covers (rel t) T m).card ≤ H T.card p m := by
  have aux (a b c : K) (h : b^2-a*c ≠ 0) : (covers (edge a b c) T m).card ≤ H T.card p m := by
    have h' := edge_count h h2 T
    exact cover_count (edge a b c) (fun _ _ => edge_symm) (edge_unique h) (by omega) _
  unfold rel
  split
  · exact aux 0 1 _ (by simp)
  · exact aux 1 _ _ (by rw [one_mul,sub_ne_zero]; exact Ne.symm (by assumption))

end Involutions

theorem good_cover {T S : Finset K} {k : ℕ} (hk : 2 ≤ k)
    (hc : FiniteColumns T k (fun f => f.natDegree ≤ k ∧ Φ f = 0)) (hs : S ∈ good Φ T k (k-2)) :
    ∃ p : K × K, S ∈ covers (rel p) T (k-2) := by
  obtain ⟨ht,r,hr,he⟩ := mem_filter.mp hs
  rw [show r = 0 by omega] at he
  have hh : (-moment Φ S 1)^2 - moment Φ S 0 * moment Φ S 2 ≠ 0 := by
    rw [neg_sq]; exact he
  obtain ⟨p,hp⟩ := encode_edge hh
  refine ⟨p,mem_filter.mpr ⟨ht,?_⟩⟩
  intro x hx y hy hne hxy
  by_contra! h
  obtain ⟨hxS,hyS⟩ := h
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
  have hx' : x ∉ insert y S := by simp [hne,hxS]
  have hu : insert x (insert y S) ∈ T.powersetCard k := mem_powersetCard.mpr
    ⟨insert_subset hx (insert_subset hy hsub),by
      rw [card_insert_of_notMem hx',card_insert_of_notMem hyS]; omega⟩
  apply no_nodal hc hu
  refine ⟨by rw [Lagrange.natDegree_nodal,(mem_powersetCard.mp hu).2],?_⟩
  have hn := hp x y hxy
  unfold edge at hn
  have hh' : moment Φ (insert x (insert y S)) 0 = 0 := by
    rw [insert_moment Φ hx',insert_moment Φ hyS,insert_moment Φ hyS]
    linear_combination hn
  simpa [moment] using hh'

theorem hankel_exact [Fintype K] {T : Finset K} {k p : ℕ}
    (hk : 2 ≤ k) (h2 : (2 : K) ≠ 0) (hp : 2*p + Fintype.card K + 3 ≤ 2*T.card)
    (hc : FiniteColumns T k (fun f => f.natDegree ≤ k ∧ Φ f = 0))
    (h : ∃ r, r+2 ≤ k ∧ delta Φ ∅ r ≠ 0) :
    (T.card-2).choose (k-2) ≤ (Fintype.card K)^2 * H T.card p (k-2) := by
  let B := fun t : K × K => covers (rel t) T (k-2)
  have he : good Φ T k (k-2) ⊆ univ.biUnion B := by
    intro S hs
    obtain ⟨t,ht⟩ := good_cover Φ hk hc hs
    exact mem_biUnion.mpr ⟨t,mem_univ _,ht⟩
  refine (good_lower Φ h (by omega)).trans ((card_le_card he).trans ?_)
  apply (card_biUnion_le).trans
  have hu : ∑ t, (B t).card ≤ ∑ _t : K × K, H T.card p (k-2) :=
    sum_le_sum fun t _ => rel_upper T h2 hp _ t
  simpa [Fintype.card_prod,sq] using hu


/-- Nondegeneracy of a defining hyperplane in monomial coordinates. The
first clause excludes the top-coefficient functional, the second excludes
evaluation at any finite point (test on (X-a)X^j). -/
def Nondegenerate (k : ℕ) : Prop :=
  (∃ j < k, moment Φ ∅ j ≠ 0) ∧
    ∀ a : K, ∃ j < k, moment Φ ∅ (j+1) ≠ a * moment Φ ∅ j

omit [DecidableEq K] in
theorem sequence_split {k : ℕ} (hk : 2 ≤ k) (u : ℕ → K)
    (h0 : ∃ j < k, u j ≠ 0)
    (hne : ∀ a : K, ∃ j < k, u (j+1) ≠ a * u j)
    (h : ∀ r, r+2 ≤ k → u (r+1)^2 = u r * u (r+2)) :
    u 0 ≠ 0 ∧ u k ≠ 0 ∧ ∀ j, 0 < j → j < k → u j = 0 := by
  have h1 : u 1 = 0 := by
    by_contra hu
    have h00 : u 0 ≠ 0 := by
      intro he
      have he' := h 0 hk
      rw [he,zero_mul] at he'
      exact hu (sq_eq_zero_iff.mp he')
    let a := u 1 / u 0
    have ha : a ≠ 0 := div_ne_zero hu h00
    have hg (j : ℕ) (hj : j < k) : u j ≠ 0 ∧ u (j+1) = a * u j := by
      induction j with
      | zero => exact ⟨h00,(div_mul_cancel₀ _ h00).symm⟩
      | succ j ih =>
        obtain ⟨hb,he⟩ := ih (by omega)
        constructor
        · rw [he]; exact mul_ne_zero ha hb
        apply mul_left_cancel₀ hb
        rw [← h j hj,← mul_assoc,mul_comm (u j),← he,sq]
    obtain ⟨j,hj,he⟩ := hne a
    exact he (hg j hj).2
  have hz (j : ℕ) (hj : 0 < j) (hl : j < k) : u j = 0 := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j = 0
      · subst j; exact h1
      apply sq_eq_zero_iff.mp
      rw [h j hl,ih (by omega) (by omega),zero_mul]
  refine ⟨?_,?_,hz⟩
  · obtain ⟨j,hj,he⟩ := h0
    by_cases hb : j = 0
    · exact hb ▸ he
    exact (he (hz _ (by omega) hj)).elim
  obtain ⟨j,hj,he⟩ := hne 0
  rw [zero_mul] at he
  by_cases hb : j+1 = k
  · exact hb ▸ he
  exact (he (hz (j+1) (by omega) (by omega))).elim

omit [DecidableEq K] in
theorem moment_expand (f : K[X]) {k : ℕ} (hf : f.natDegree ≤ k) :
    Φ f = ∑ j ∈ range (k+1), f.coeff j * moment Φ ∅ j := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf),map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [C_mul',moment]

omit [DecidableEq K] in
theorem hankel_dichotomy {k : ℕ} (hk : 2 ≤ k) (hnd : Nondegenerate Φ k) :
    (∃ r, r+2 ≤ k ∧ delta Φ ∅ r ≠ 0) ∨
    ∃ η : K, η ≠ 0 ∧ ∀ f, OneTwist k 0 η f → Φ f = 0 := by
  by_cases he : ∃ r, r+2 ≤ k ∧ delta Φ ∅ r ≠ 0
  · exact Or.inl he
  push Not at he
  obtain ⟨ha,hb,hz⟩ := sequence_split hk (moment Φ ∅) hnd.1 hnd.2
    (fun r hr => sub_eq_zero.mp (he r hr))
  refine Or.inr ⟨-moment Φ ∅ 0 / moment Φ ∅ k,div_ne_zero (neg_ne_zero.mpr ha) hb,?_⟩
  intro f hf
  rw [moment_expand Φ f hf.1,sum_range_succ,sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < k))]
  · rw [hf.2]
    field_simp
    ring
  intro j hj hne
  rw [hz j (by omega) (mem_range.mp hj),mul_zero]

theorem near_middle {N k : ℕ} (hk : 2 ≤ k) (hn : N ≤ 2*k) (hl : 2*k ≤ N+1) :
    (2:ℝ)^N ≤ 8 * ((N : ℝ)+1) * (N-2).choose (k-2) := by
  have hN : 2 ≤ N := by omega
  have hu : (N-2).choose ((N-2)/2) ≤ 2 * (N-2).choose (k-2) := by
    by_cases he : (N-2)/2 = k-2
    · rw [he]; omega
    rw [show (N-2)/2 = k-2+1 by omega]
    apply le_of_mul_le_mul_right _ (show 0 < k-2+1 by omega)
    rw [Nat.choose_succ_right_eq,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have h := middle_lower (N-2)
  have hu' : ((N-2).choose ((N-2)/2) : ℝ) ≤ 2 * (N-2).choose (k-2) := by exact_mod_cast hu
  have hp : (2:ℝ)^N = 4 * 2^(N-2) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,Nat.add_sub_of_le hN]
  rw [hp]
  have ht := h.trans (mul_le_mul (show ((N-2:ℕ):ℝ)+1 ≤ (N:ℝ)+1 by
    exact_mod_cast show N-2+1 ≤ N+1 by omega) hu' (by positivity) (by positivity))
  linarith


open Real

theorem four_thirds : 15/56 < log (4/3) ∧ log (4/3) < 1/2 := by
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4/3 by norm_num)
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 7/8 by norm_num) (by norm_num)
  have h' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6/7 by norm_num)
  have he : log (4/3) = -(log (7/8) + log (6/7)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]
    norm_num
  constructor <;> linarith

theorem hankel_log {N k q p : ℕ} (hq : 4 ≤ q) (hk : 2 ≤ k)
    (hn : N ≤ 2*k) (hl : 2*k ≤ N+1) (hp : 2*p ≤ N)
    (h : (N-2).choose (k-2) ≤ q^2 * H N p (k-2)) :
    (p:ℝ) * log (4/3) ≤ log (8 * (q:ℝ)^2 * (2*k+1)) := by
  have hu := near_middle hk hn hl
  have hq' : 0 < q := by omega
  have he : ((N-2).choose (k-2):ℝ) ≤ (q:ℝ)^2 * (3^p * 2^(N-2*p)) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (H_le hp _))
  have hv := hu.trans (mul_le_mul (show 8*((N:ℝ)+1) ≤ 8*(2*k+1:ℝ) by
    linarith [show (N:ℝ) ≤ 2*k by exact_mod_cast hn]) he (by positivity) (by positivity))
  have hpow : (2:ℝ)^N = 4^p * 2^(N-2*p) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,Nat.add_sub_of_le hp]
  rw [hpow] at hv
  have hh : (4/3:ℝ)^p ≤ 8*(q:ℝ)^2*(2*k+1) := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(N-2*p))
    exact hv.trans_eq (by ring)
  have hg := Real.log_le_log (by positivity) hh
  rwa [log_pow] at hg

theorem multiplicative_log (n q : ℝ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hb : n < (q-1)/2 + 4*log (q-1) + 2 + 2*log 2) :
    (n - (q+5)/2) * log (4/3) ≤ log (8 * q^2 * (n+1)) := by
  have hq' : 0 < q := by linarith
  have hl := Real.log_le_log (show 0 < q-1 by linarith) (show q-1 ≤ q by linarith)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hq0 := Real.log_pos (show 1 < q by linarith)
  have hn' := Real.log_nonneg (show 1 ≤ n+1 by linarith)
  have ht : n - (q+5)/2 ≤ 4*log q + 2*log 2 := by linarith
  have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ log (4/3) by linarith [four_thirds.1])
  have hu := mul_le_mul_of_nonneg_left four_thirds.2.le (show 0 ≤ 4*log q + 2*log 2 by linarith)
  rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) (by positivity),
    show (8:ℝ) = 2^3 by norm_num,log_pow,log_pow]
  norm_num
  linarith

theorem codim_log [Fintype K] {T : Finset K} {k : ℕ} (hk : 2 ≤ k)
    (h2 : (2 : K) ≠ 0) (hq : 4 ≤ Fintype.card K) (ho : Odd (Fintype.card K))
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    (hc : FiniteColumns T k (fun f => f.natDegree ≤ k ∧ Φ f = 0)) (hd : Nondegenerate Φ k) :
    let q := (Fintype.card K : ℝ)
    (2*k - (q+5)/2) * log (4/3) ≤ log (8 * q^2 * (2*k+1)) := by
  intro q
  have hk' : (2:ℝ) ≤ 2*k := by exact_mod_cast show 2 ≤ 2*k by omega
  have hq' : 4 ≤ q := by unfold q; exact_mod_cast hq
  rcases hankel_dichotomy Φ hk hd with h | ⟨η,hη,he⟩
  · by_cases ht : Fintype.card K + 3 ≤ 2*T.card
    · let p := T.card - (Fintype.card K + 3)/2
      obtain ⟨b,hb⟩ := ho
      have hle := card_le_univ T
      have he : 2*p + Fintype.card K + 3 = 2*T.card := by unfold p; omega
      have hu := hankel_exact Φ hk h2 he.le hc h
      have ha := hankel_log hq hk hn hl (by omega) hu
      have he' : 2*(p:ℝ) + q + 3 = 2*T.card := by unfold q; exact_mod_cast he
      have hl' : (2*k:ℝ) ≤ T.card + 1 := by exact_mod_cast hl
      exact (mul_le_mul_of_nonneg_right (by linarith : (2*k:ℝ)-(q+5)/2 ≤ p)
        (by linarith [four_thirds.1] : 0 ≤ log (4/3))).trans ha
    have hu : (2:ℝ)*(2*k) ≤ q+5 := by
      unfold q; exact_mod_cast show 2*(2*k) ≤ Fintype.card K + 5 by omega
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [four_thirds.1]))
    apply Real.log_nonneg
    have hq2 : 1 ≤ 8*q^2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le hq2 (by linarith)
  · exact multiplicative_log _ _ hq' hk' (multiplicative_bound hq hn hl hη
      (fun f hf => hc f ⟨hf.1,he f hf⟩))

theorem codim_large_real (n q : ℝ) (hq : 174 ≤ q) (hn : 2 ≤ n) (hnq : n+1 ≤ q)
    (hb : (n - (q+5)/2) * log (4/3) ≤ log (8 * q^2 * (n+1))) :
    n < q - √q := by
  have hq' : 0 < q := by linarith
  have hs : √q ≤ q/13 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hq'.le]
    nlinarith
  have hh := Real.log_le_sub_one_of_pos (show 0 < q/2^7 by positivity)
  rw [log_div hq'.ne' (by norm_num),log_pow] at hh
  norm_num at hh
  have hl := Real.log_le_log (mul_pos (by positivity) (show 0 < n+1 by linarith))
    (mul_le_mul_of_nonneg_left hnq (show 0 ≤ 8*q^2 by positivity))
  have hu := hb.trans hl
  rw [log_mul (by positivity) hq'.ne',log_mul (by norm_num) (by positivity),
    show (8:ℝ) = 2^3 by norm_num,log_pow,log_pow] at hu
  norm_num at hu
  by_contra! h
  have he := mul_le_mul_of_nonneg_left four_thirds.1.le (show 0 ≤ n - (q+5)/2 by linarith)
  linarith [Real.log_two_lt_d9]


/-- The printed logarithmic ceiling with 8 in place of 40/3. It comes from
applying the central binomial lower bound after the exact cancellation of
the two factors in the probability of nondegeneracy. -/
theorem codim_bound [Fintype K] {T : Finset K} {k : ℕ} (hk : 2 ≤ k)
    (h2 : (2 : K) ≠ 0) (hq : 4 ≤ Fintype.card K) (ho : Odd (Fintype.card K))
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    (hc : FiniteColumns T k (fun f => f.natDegree ≤ k ∧ Φ f = 0)) (hd : Nondegenerate Φ k) :
    let q := (Fintype.card K : ℝ)
    (2*k : ℝ) ≤ (q+5)/2 + (1 / log (4/3)) * log (8 * q^2 * (2*k+1)) ∧
      (q+5)/2 + (1 / log (4/3)) * log (8 * q^2 * (2*k+1)) ≤
      (q+5)/2 + (1 / log (4/3)) * log (8 * q^2 * (q+2)) := by
  intro q
  have hp : 0 < log (4/3) := by linarith [four_thirds.1]
  constructor
  · rw [← sub_le_iff_le_add',one_div, inv_mul_eq_div,le_div_iff₀ hp]
    exact codim_log Φ hk h2 hq ho hn hl hc hd
  have hq' : 0 < q := by unfold q; exact_mod_cast Fintype.card_pos
  have hl' : (2*k:ℝ) ≤ T.card + 1 := by exact_mod_cast hl
  have ht : (T.card : ℝ) ≤ q := by unfold q; exact_mod_cast card_le_univ T
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity))

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
