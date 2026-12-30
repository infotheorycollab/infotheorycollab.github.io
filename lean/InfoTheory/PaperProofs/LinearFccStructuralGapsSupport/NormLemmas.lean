module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Linear algebra for the norm codes. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module LinearMap.BilinForm

variable {K : Type} [Field K] {d : ℕ}

def weighted (c : V K d) : LinearMap.BilinForm K (V K d) :=
  LinearMap.mk₂ K (fun u v => ∑ i, c i * u i * v i)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp [mul_sum,mul_assoc,mul_left_comm])
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum,mul_assoc,mul_left_comm])

theorem weighted_apply (c x y : V K d) :
    weighted c x y = ∑ i, c i * x i * y i := rfl

theorem weighted_symm (c x y : V K d) : weighted c x y = weighted c y x := by
  simp [weighted_apply,mul_right_comm]

theorem weighted_nondeg {c : V K d} (hn : ∀ i, c i ≠ 0) :
    (weighted c).Nondegenerate := by
  have h (x : V K d) (hx : ∀ y, weighted c x y = 0) : x = 0 := by
    funext i
    have hi := hx (axis i)
    simpa [weighted_apply,axis,mul_ite,hn] using hi
  exact ⟨h,fun x hx => h x (fun y => (weighted_symm c x y).trans (hx y))⟩

def perp (c : V K d) := (weighted c).orthogonal (K ∙ (1 : V K d))

theorem perp_mem (c x : V K d) : x ∈ perp c ↔ ∑ i, c i * x i = 0 := by
  unfold perp
  rw [orthogonal_span_singleton_eq_toLin_ker,LinearMap.mem_ker]
  change weighted c 1 x = 0 ↔ _
  simp [weighted_apply]

theorem perp_restrict {c : V K d} (hn : ∀ i, c i ≠ 0) (hs : ∑ i, c i ≠ 0) :
    ((weighted c).restrict (perp c)).Nondegenerate := by
  apply restrict_nondegenerate_orthogonal_spanSingleton _ (weighted_nondeg hn)
  · exact fun x y hx => (weighted_symm c y x).trans hx
  simpa [weighted_apply] using hs

theorem perp_dim {c : V K d} (hn : ∀ i, c i ≠ 0) (hs : ∑ i, c i ≠ 0) :
    finrank K (perp c) = d-1 := by
  have h1 : (1 : V K d) ≠ 0 := by
    intro h
    apply hs
    have hh : weighted c 1 1 = 0 := by rw [h]; simp
    simpa [weighted_apply] using hh
  rw [perp,finrank_orthogonal (weighted_nondeg hn),finrank_span_singleton h1]
  simp [V]

theorem perp_orthogonal {c : V K d} (hd : 2 ≤ d) (hn : ∀ i, c i ≠ 0) (hs : ∑ i, c i ≠ 0)
    (w : Fin d → perp c) (ho : ∀ i j, i ≠ j → weighted c (w i) (w j) = 0) :
    ∃ i, weighted c (w i) (w i) = 0 := by
  by_contra! h
  have hi := linearIndependent_of_iIsOrtho (B := (weighted c).restrict (perp c)) (v := w) ho h
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,perp_dim hn hs] at hh
  omega

theorem perp_isotropic {c : V K d} (hn : ∀ i, c i ≠ 0) (hs : ∑ i, c i ≠ 0)
    (W : Submodule K (perp c)) (ho : ∀ x ∈ W, ∀ y ∈ W, weighted c x.val y.val = 0) :
    finrank K W ≤ (d-1)/2 := by
  have hle : W ≤ ((weighted c).restrict (perp c)).orthogonal W :=
    fun x hx y hy => ho y hy x hx
  have h := Submodule.finrank_mono hle
  rw [finrank_orthogonal (perp_restrict hn hs),perp_dim hn hs] at h
  omega

/-- Pivot coordinates on an arbitrary subspace. -/
theorem coordinate_basis {ι : Type} [Fintype ι] (W : Submodule K (ι → K)) :
    ∃ a : Fin (finrank K W) → ι, Function.Injective a ∧
      ∃ b : W ≃ₗ[K] V K (finrank K W), ∀ x i, b x i = x.val (a i) := by
  classical
  let f (i : ι) : Dual K W := (LinearMap.proj i).comp W.subtype
  have hspan : Submodule.span K (Set.range f) = ⊤ := by
    let U := Submodule.span K (Set.range f)
    have hbot : U.dualCoannihilator = ⊥ := by
      apply bot_unique
      intro x hx
      change x = 0
      apply Subtype.ext
      funext i
      exact (Submodule.mem_dualCoannihilator x).mp hx (f i)
        (Submodule.subset_span (Set.mem_range_self i))
    change U = ⊤
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U),hbot,
      Submodule.dualAnnihilator_bot]
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent K (Set.range f)
  let b : Basis s K (Dual K W) := Basis.mk hi (by rw [Subtype.range_val,he,hspan])
  let _ : Fintype s := ((Set.finite_range f).subset hs).fintype
  have hc : Fintype.card s = finrank K W := by
    rw [← finrank_eq_card_basis b,Subspace.dual_finrank_eq]
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose a ha using (fun i => hs (e i).property)
  have hai : Function.Injective a := by
    intro i j hij
    exact e.injective (Subtype.ext ((ha i).symm.trans ((congrArg f hij).trans (ha j))))
  let G : W →ₗ[K] V K (finrank K W) := LinearMap.pi fun i => f (a i)
  have hG : Function.Injective G := by
    intro x y hxy
    have ht : Submodule.span K s ≤ LinearMap.ker
        (Dual.eval K W x - Dual.eval K W y) := by
      refine Submodule.span_le.mpr fun u hu => ?_
      obtain ⟨i,hi'⟩ := e.surjective ⟨u,hu⟩
      have h : f (a i) = u := (ha i).trans (congrArg Subtype.val hi')
      rw [← h]
      change f (a i) x - f (a i) y = 0
      exact sub_eq_zero.mpr (congrFun hxy i)
    rw [he,hspan] at ht
    apply Subtype.ext
    funext i
    exact sub_eq_zero.mp (show f i x - f i y = 0 from ht (Submodule.mem_top (x := f i)))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := G) (by simp [V])).mp hG
  exact ⟨a,hai,LinearEquiv.ofBijective G ⟨hG,hsur⟩,fun _ _ => rfl⟩

section Frob
variable {L : Type} [Field L] [Algebra K L] [Fintype K] [Finite L]

theorem frob_fixed {x : L} (hx : x ^ Fintype.card K = x) :
    x ∈ Set.range (algebraMap K L) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro f
  obtain ⟨n,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 f
  have hp (m : ℕ) : (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ m) x = x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ,AlgEquiv.mul_apply,show FiniteField.frobeniusAlgEquivOfAlgebraic K L x = x
        from hx,ih]
  exact hp _

/-- Lemma 3. A coordinatewise Frobenius-stable space has a basis over the
fixed field, by uniqueness of the vectors with prescribed pivot values. -/
theorem rref_descent (W : Submodule L (V L d))
    (hs : ∀ x ∈ W, (fun i => x i ^ Fintype.card K) ∈ W) :
    ∃ b : Basis (Fin (finrank L W)) L W,
      ∀ i j, (b i).val j ∈ Set.range (algebraMap K L) := by
  obtain ⟨a,_,e,he⟩ := coordinate_basis W
  let b := (Pi.basisFun L (Fin (finrank L W))).map e.symm
  have hp (i j) : (b i).val (a j) = if i = j then 1 else 0 := by
    rw [← he]
    simp [b,Pi.single_apply,eq_comm]
  refine ⟨b,fun i j => frob_fixed ?_⟩
  let v : W := ⟨_,hs (b i).val (b i).property⟩
  have hv : v = b i := by
    apply e.injective
    funext m
    rw [he,he]
    change (b i).val (a m) ^ Fintype.card K = _
    rw [hp]
    split <;> simp [Fintype.card_ne_zero]
  exact congrFun (congrArg Subtype.val hv) j

theorem frob_conjugates {m : ℕ} (hp : m.Prime) (hd : finrank K L = m)
    {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    Function.Injective (fun i : Fin m =>
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ i.val) x) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have ho : orderOf σ = m := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L).trans hd
  have hper : Function.IsPeriodicPt σ m x := by
    change (⇑σ)^[m] x = x
    rw [← AlgEquiv.coe_pow, ← ho, pow_orderOf_eq_one]
    rfl
  have hmp : Function.minimalPeriod σ x = m := by
    rcases (Nat.dvd_prime hp).mp hper.minimalPeriod_dvd with h|h
    · exact (hx (frob_fixed (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h))).elim
    exact h
  intro i j hij
  apply Fin.ext
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (show i.val < Function.minimalPeriod σ x from hmp.symm ▸ i.isLt)
    (show j.val < Function.minimalPeriod σ x from hmp.symm ▸ j.isLt)).mp
      (by simpa only [AlgEquiv.coe_pow] using hij)

end Frob

def cycleRow (a b c : K) : V K 4 := ![1,a+b+c,a*b+b*c+a*c,a*b*c]

def cyclicMatrix (t : V K 5) : Matrix (Fin 5) (Fin 4) K :=
  fun i => cycleRow (t i) (t (i+1)) (t (i+2))

def pairRow (b c : K) (u : V K 4) := u 1 + (b+c)*u 2 + b*c*u 3

theorem cycle_diff {a b c e : K} {u : V K 4}
    (ha : a ≠ e) (h : cycleRow a b c ⬝ᵥ u = 0) (h' : cycleRow b c e ⬝ᵥ u = 0) :
    pairRow b c u = 0 := by
  apply (mul_eq_zero.mp (show (a-e)*pairRow b c u = 0 from ?_)).resolve_left (sub_ne_zero.mpr ha)
  calc
    _ = cycleRow a b c ⬝ᵥ u - cycleRow b c e ⬝ᵥ u := by
      simp [dotProduct,Fin.sum_univ_four,cycleRow,pairRow]
      ring
    _ = 0 := by rw [h,h',sub_self]

theorem pair_diff {b c e : K} {u : V K 4}
    (hb : b ≠ e) (h : pairRow b c u = 0) (h' : pairRow c e u = 0) :
    u 2 + c * u 3 = 0 := by
  apply (mul_eq_zero.mp (show (b-e)*(u 2 + c*u 3) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hb)
  calc
    _ = pairRow b c u - pairRow c e u := by unfold pairRow; ring
    _ = 0 := by rw [h,h',sub_self]

theorem cycle_kernel {t : V K 5} (ht : Function.Injective t) {u : V K 4}
    (h : ∀ i, cycleRow (t i) (t (i+1)) (t (i+2)) ⬝ᵥ u = 0) : u = 0 := by
  have h₀ := cycle_diff (ht.ne (show (0:Fin 5) ≠ 3 by decide)) (h 0) (h 1)
  have h₁ := cycle_diff (ht.ne (show (1:Fin 5) ≠ 4 by decide)) (h 1) (h 2)
  have h₂ := cycle_diff (ht.ne (show (2:Fin 5) ≠ 0 by decide)) (h 2) (h 3)
  have a : u 2 + t 2 * u 3 = 0 :=
    pair_diff (ht.ne (show (1:Fin 5) ≠ 3 by decide)) h₀ h₁
  have b : u 2 + t 3 * u 3 = 0 :=
    pair_diff (ht.ne (show (2:Fin 5) ≠ 4 by decide)) h₁ h₂
  have h3 : u 3 = 0 := by
    have hd : (t 2 - t 3)*u 3 = 0 := by
      rw [sub_mul,sub_eq_zero]
      exact add_left_cancel (a.trans b.symm)
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr (ht.ne (by decide)))
  have h2 : u 2 = 0 := by simpa [h3] using a
  have h1 : u 1 = 0 := by simpa [pairRow,h3,h2] using h₀
  have h0 : u 0 = 0 := by simpa [dotProduct,Fin.sum_univ_four,cycleRow,h1,h2,h3] using h 0
  funext i
  fin_cases i <;> assumption

theorem cycle_rank {t : V K 5} (ht : Function.Injective t) :
    (cyclicMatrix t).rank = 4 := by
  have hi : Function.Injective (cyclicMatrix t).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    exact cycle_kernel ht fun i => congrFun hu i
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]

section Cyclic
variable {L : Type} [Field L] [Algebra K L] [Fintype K] [Finite L]
theorem rank_four (hd : finrank K L = 5) {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    (cyclicMatrix (fun i => (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ i.val) x)).rank = 4 :=
  cycle_rank (frob_conjugates (by decide) hd hx)


end Cyclic

section Plane
open MvPolynomial

abbrev Plane (K : Type) := Fin 2 → K

def linePoly (u v : Plane K) : MvPolynomial (Fin 2) K :=
  C (v 0-u 0) * (X 1 - C (u 1)) - C (v 1-u 1) * (X 0 - C (u 0))

theorem line_eval (u v z : Plane K) :
    eval z (linePoly u v) = (v 0-u 0)*(z 1-u 1) - (v 1-u 1)*(z 0-u 0) := by
  simp [linePoly]

theorem line_rotate (u v z : Plane K) :
    eval z (linePoly u v) = eval u (linePoly v z) := by
  rw [line_eval,line_eval]
  ring

theorem line_degree (u v : Plane K) : totalDegree (linePoly u v) ≤ 1 := by
  unfold linePoly
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
    apply le_trans (totalDegree_mul _ _) <;>
    rw [totalDegree_C, zero_add] <;>
    exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le

theorem separator {u v : Plane K} (h : u ≠ v) :
    ∃ p : MvPolynomial (Fin 2) K, totalDegree p ≤ 1 ∧ eval u p ≠ 0 ∧ eval v p = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact ⟨X j - C (v j),(totalDegree_sub_C_le _ _).trans (totalDegree_X _).le,
    by simpa using sub_ne_zero.mpr hj,by simp⟩

theorem cubic_kill {P : Fin 6 → Plane K} {c : Fin 6 → K} (hc : ∀ i, c i ≠ 0)
    (hv : ∀ p : MvPolynomial (Fin 2) K, totalDegree p ≤ 3 →
      ∑ i, c i * eval (P i) p = 0)
    (i : Fin 6) (p : MvPolynomial (Fin 2) K) (hp : totalDegree p ≤ 3)
    (h : ∀ j, j ≠ i → eval (P j) p = 0) : eval (P i) p = 0 := by
  have hs := hv p hp
  rw [sum_eq_single i (fun j _ hj => by rw [h j hj,mul_zero]) (by simp)] at hs
  exact (mul_eq_zero.mp hs).resolve_left (hc i)

/-- Lemma 5. If all cubic moments vanished, the first four points would
have to be collinear. A second separation would put both anchors on that
same line, contrary to the existence of an off-axis point. -/
theorem planar_cubic (P : Fin 6 → Plane K) (c : Fin 6 → K) (hi : Function.Injective P)
    (hc : ∀ i, c i ≠ 0) (h₄ : P 4 = ![1,0]) (h₅ : P 5 = 0)
    (hoff : ∃ i, P i 1 ≠ 0) :
    ∃ p : MvPolynomial (Fin 2) K, totalDegree p ≤ 3 ∧ ∑ i, c i * eval (P i) p ≠ 0 := by
  by_contra! hv
  obtain ⟨i,hi'⟩ := hoff
  have hi4 : i ≠ 4 := by rintro rfl; simp [h₄] at hi'
  have hi5 : i ≠ 5 := by rintro rfl; simp [h₅] at hi'
  obtain ⟨j,hj,hj4,hj5⟩ : ∃ j : Fin 6, j ≠ i ∧ j ≠ 4 ∧ j ≠ 5 := by
    by_cases h : i = 0
    · exact ⟨1,by simp [h]⟩
    exact ⟨0,Ne.symm h,by decide,by decide⟩
  let L := linePoly (P i) (P j)
  have hon (k : Fin 6) (hk4 : k ≠ 4) (hk5 : k ≠ 5) : eval (P k) L = 0 := by
    by_cases hki : k = i
    · simp [L,hki,line_eval]
    by_cases hkj : k = j
    · simp [L,hkj,line_eval,mul_comm]
    let S : Finset (Fin 6) := {k,j,i,4,5}
    have hs : Sᶜ.card = 1 := by
      rw [card_compl]
      simp [S,hki,hkj,hk4,hk5,hj,hj4,hj5,hi4,hi5]
    obtain ⟨a,ha⟩ := card_eq_one.mp hs
    have hia : i ≠ a := by
      intro he
      have : i ∈ Sᶜ := by rw [ha,he]; simp
      simp [S] at this
    obtain ⟨p,hp,hpi,hpa⟩ := separator (hi.ne hia)
    let g := X (1 : Fin 2) * linePoly (P j) (P k) * p
    have hg : totalDegree g ≤ 3 := by
      unfold g
      refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hp)
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_X _).le (line_degree _ _))
    have he : eval (P i) g = 0 := by
      apply cubic_kill hc hv _ _ hg
      intro m hmi
      by_cases hm : m ∈ S
      · simp only [S,mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl|rfl|rfl|rfl
        · simp [g,line_eval,mul_comm]
        · simp [g,line_eval]
        · contradiction
        · simp [g,h₄]
        · simp [g,h₅]
      have hma : m = a := by simpa [ha] using (mem_compl.mpr hm : m ∈ Sᶜ)
      rw [hma]
      simp [g,hpa]
    simp only [g,map_mul,eval_X] at he
    rw [line_rotate]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpi)).resolve_left hi'
  have hanchors (a b : Fin 6) (hne : a ≠ b) (hab : ∀ k, k ≠ a → k ≠ b → eval (P k) L = 0) :
      eval (P a) L = 0 := by
    obtain ⟨p,hp,hpa,hpb⟩ := separator (hi.ne hne)
    have hdeg : totalDegree (L*p) ≤ 3 :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add (line_degree _ _) hp).trans (by decide))
    have he := cubic_kill hc hv a (L*p) hdeg (by
      intro k hk
      by_cases h : k = b
      · simp [h,hpb]
      simp [hab k hk h])
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hpa
  have ha := hanchors 4 5 (by decide) hon
  have hb := hanchors 5 4 (by decide) (fun k h h' => hon k h' h)
  unfold L at ha hb
  rw [line_eval,h₄,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_zero,zero_sub] at ha
  rw [line_eval,h₅,Pi.zero_apply,Pi.zero_apply,zero_sub,zero_sub] at hb
  have he : P j 1 = P i 1 := by
    apply sub_eq_zero.mp
    calc
      _ = -(((P j 0-P i 0)*(-P i 1) - (P j 1-P i 1)*(1-P i 0)) -
        ((P j 0-P i 0)*(-P i 1) - (P j 1-P i 1)*(-P i 0))) := by ring
      _ = 0 := by rw [ha,hb]; simp
  rw [he,sub_self,zero_mul,sub_zero] at hb
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (neg_ne_zero.mpr hi'))
  apply hj
  apply hi
  funext m
  fin_cases m <;> assumption

end Plane

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
