module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Moments
public import Mathlib.Tactic.FieldSimp

/-! Distance seven by combining the low-moment rank obstruction with
the fourth and fifth norm moments on an affine line. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K L Q E : Type} [Field K] [Field L] [Field Q] [Field E] {w m : ℕ}

theorem powers_distance {c x : V Q w} (hc : c ≠ 0) (hx : Function.Injective x)
    (h : ∀ j ≤ m, avg c (x^j) = 0) : m+2 ≤ w := by
  classical
  have hd : m+2 ≤ hammingNorm c := by
    apply squarefree_distance (L := Q) (X := fun _ : Fin m => x) (fun _ => hx) _ hc
    intro S
    have h' := h S.card (by simpa using card_le_univ S)
    simpa [vanishes,avg_apply] using h'
  exact hd.trans (by simpa using hammingNorm_le_card_fintype (x := c))

theorem avg_down [Algebra Q L] {c y : V Q w}
    (h : avg (algebraMap Q L ∘ c) (algebraMap Q L ∘ y) = 0) : avg c y = 0 := by
  apply (algebraMap Q L).injective
  simpa [avg_apply,map_sum] using h

theorem affine_norm [Fintype Q] [Fintype L] [Algebra Q L]
    (hd : finrank Q L = m) (c z : V Q w) (u v : L) (hu : u ≠ 0)
    (h : avg c (fun i => Algebra.norm Q (z i • u + v)) = 0)
    (hz : ∀ j < m, avg c (z^j) = 0) : avg c (z^m) = 0 := by
  let f := algebraMap Q L
  have hab (i : Fin w) : f (Algebra.norm Q (z i • u + v)) =
      ∏ j ∈ range m, (f (z i) * conjugate Q L j u + conjugate Q L j v) := by
    rw [show f = algebraMap Q L from rfl,FiniteField.algebraMap_norm_eq_prod_pow,hd,
      Nat.card_eq_fintype_card]
    apply prod_congr rfl
    intro j _
    rw [←conjugate_exp,map_add,Algebra.smul_def,map_mul,AlgEquiv.commutes]
  have he := congrArg f h
  rw [avg_apply,map_sum,map_zero] at he
  simp_rw [map_mul,hab,Finset.prod_add,mul_sum] at he
  rw [sum_comm] at he
  let coeff (s : Finset ℕ) :=
    (∏ j ∈ s, conjugate Q L j u) * ∏ j ∈ range m \ s, conjugate Q L j v
  have term (s : Finset ℕ) :
      (∑ i, f (c i) * ((∏ j ∈ s, f (z i) * conjugate Q L j u) *
        ∏ j ∈ range m \ s, conjugate Q L j v)) =
      f (avg c (z^s.card)) * coeff s := by
    rw [avg_apply,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    simp [prod_mul_distrib,coeff,mul_assoc]
  rw [sum_eq_single (range m)] at he
  · rw [term,card_range] at he
    have hn : coeff (range m) ≠ 0 := by
      simp [coeff,prod_ne_zero_iff,hu]
    exact f.injective (((mul_eq_zero.mp he).resolve_right hn).trans (map_zero f).symm)
  · intro s hs hne
    have hlt := card_lt_card (show s ⊂ range m from
      ⟨mem_powerset.mp hs,fun h' => hne (Subset.antisymm (mem_powerset.mp hs) h')⟩)
    rw [card_range] at hlt
    rw [term,hz _ hlt,map_zero,zero_mul]
  · simp

variable [Fintype Q] [Fintype L] [Fintype E] [Algebra Q L] [Algebra Q E]

theorem low_on_line (hd : finrank Q L = 5) (x : V L w) (c : V Q w)
    (hm : LowMoments Q (algebraMap Q L ∘ c) x) (hi : Function.Injective x)
    (hc : ∀ i, c i ≠ 0) (hw : w ≤ 6) (hw' : 2 ≤ w) :
    ∃ u v : L, u ≠ 0 ∧ ∃ z : V Q w, Function.Injective z ∧
      (∀ i, x i = z i • u + v) ∧ ∀ j < 4, avg c (z^j) = 0 := by
  let i0 : Fin w := ⟨w-1, by omega⟩
  let i1 : Fin w := ⟨w-2, by omega⟩
  let u := x i1 - x i0
  have hu : u ≠ 0 := sub_ne_zero.mpr (hi.ne (by
    intro h
    have := congrArg Fin.val h
    simp only [i0,i1] at this
    omega))
  let y := affineV u⁻¹ (-(u⁻¹ * x i0)) x
  have hyi (i) : y i = u⁻¹ * (x i - x i0) := by simp [y,affineV,mul_add,sub_eq_add_neg]
  have hy0 : y i0 = 0 := by rw [hyi,sub_self,mul_zero]
  have hy1 : y i1 = 1 := by rw [hyi];exact inv_mul_cancel₀ hu
  have hy : Function.Injective y := by
    intro i j h
    rw [hyi,hyi] at h
    exact hi (sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero hu) h))
  have hm' : LowMoments Q (algebraMap Q L ∘ c) y := orbit_shift hm _ _
  have hf := low_fixed hd hw hw' (fun i => (map_ne_zero (algebraMap Q L)).mpr (hc i))
    (fun i => ⟨c i,rfl⟩) hm' hy hy0 hy1
  choose z hz using hf
  have he (i) : orb Q y i = algebraMap Q L ∘ z := by
    funext j
    simp only [orb,Function.comp_apply,←hz j,AlgEquiv.commutes]
  refine ⟨u,x i0,hu,z,fun i j h => hy ((hz i).symm.trans ((congrArg _ h).trans (hz j))),?_,?_⟩
  · intro i
    rw [Algebra.smul_def,hz,hyi,mul_comm _ u,←mul_assoc,mul_inv_cancel₀ hu,one_mul,sub_add_cancel]
  intro j hj
  apply avg_down (L := L)
  have hpow : algebraMap Q L ∘ (z^j) = (algebraMap Q L ∘ z)^j := by
    funext i; simp
  rw [hpow]
  have h1 := hm'.one 0
  have h2 := hm'.two 0 1 (by decide)
  have h3 := hm'.three 0
  rw [he] at h1
  rw [he,he] at h2
  rw [he,he,he] at h3
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · rw [pow_zero]; exact hm'.zero
  · rw [pow_one]; exact h1
  · rw [sq]; exact h2
  · rw [pow_succ,sq]; exact h3

theorem projected_distance (hd : finrank Q L = 5) (he : finrank Q E = 4)
    (π₁ π₂ : L →ₗ[Q] E) (hp : ∀ x, π₁ x = 0 → π₂ x = 0 → x = 0)
    (x : V L w) (c : V Q w) (hi : Function.Injective x) (hc : ∀ i, c i ≠ 0)
    (hw : 0 < w) (hm : LowMoments Q (algebraMap Q L ∘ c) x)
    (h₁ : avg c (fun i => Algebra.norm Q (π₁ (x i))) = 0)
    (h₂ : avg c (fun i => Algebra.norm Q (π₂ (x i))) = 0)
    (h₃ : avg c (fun i => Algebra.norm Q (x i)) = 0) : 7 ≤ w := by
  by_contra! hn
  have hw' : 2 ≤ w := by
    by_contra! h
    obtain rfl : w = 1 := by omega
    have h0 := hm.zero
    simp [avg_apply,hc] at h0
  obtain ⟨u,v,hu,z,hz,hx,hlo⟩ := low_on_line hd x c hm hi hc (by omega) hw'
  have hproj (π : L →ₗ[Q] E) (hπ : π u ≠ 0)
      (ha : avg c (fun i => Algebra.norm Q (π (x i))) = 0) : avg c (z^4) = 0 := by
    refine affine_norm he c z (π u) (π v) hπ ?_ hlo
    simpa only [hx,map_add,map_smul] using ha
  have h4 : avg c (z^4) = 0 := by
    by_cases h : π₁ u = 0
    · exact hproj π₂ (fun h' => hu (hp u h h')) h₂
    exact hproj π₁ h h₁
  have hmid (j) (hj : j < 5) : avg c (z^j) = 0 := by
    by_cases h : j = 4
    · exact h.symm ▸ h4
    exact hlo j (by omega)
  have h5 := affine_norm hd c z u v hu (by simpa only [hx] using h₃) hmid
  have hl : 7 ≤ w := by
    apply powers_distance (m := 5) (c := c) (fun h => hc ⟨0,hw⟩ (congrFun h _)) hz
    intro j hj
    rcases hj.eq_or_lt with rfl|h
    · exact h5
    exact hmid _ h
  omega

variable [Algebra K Q] [Algebra K L] [IsScalarTower K Q L]

/-- Theorem 4(3), only joint injectivity
is needed of the two linear projections. -/
theorem projected_code [Fintype K] [DecidableEq K] (Q E L : Type)
    [Field Q] [Field E] [Field L] [Fintype Q] [Fintype E] [Fintype L]
    [Algebra K Q] [Algebra Q L] [Algebra K L] [IsScalarTower K Q L] [Algebra Q E]
    {s : ℕ} (hs : finrank K Q = s) (hd : finrank Q L = 5) (he : finrank Q E = 4)
    (π₁ π₂ : L →ₗ[Q] E) (hp : ∀ x, π₁ x = 0 → π₂ x = 0 → x = 0) :
    CodeParams K (fun x : L => ((1 : K), x, x^(Fintype.card Q+1), x^(Fintype.card Q^2+1),
      x^(Fintype.card Q^2+Fintype.card Q+1), Algebra.norm Q (π₁ x),
      Algebra.norm Q (π₂ x), Algebra.norm Q x)) (Fintype.card Q ^ 5) (23*s+1) 7 := by
  have hd' : finrank K L = s*5 := by rw [←finrank_mul_finrank K Q L,hs,hd]
  apply check_bound (by rw [Module.card_eq_pow_finrank (K := Q),hd])
  · simp only [Module.finrank_prod,finrank_self,hd',hs]
    omega
  intro v hv hn
  simp only [checks_pair,Prod.mk.injEq,Prod.zero_eq_mk] at hv
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hv
  obtain ⟨x,hi,hx,hc⟩ := support_index v rfl
  let c (i : Fin (hammingNorm v)) := algebraMap K Q (v (x i))
  have heq : algebraMap Q L ∘ c = fun i => algebraMap K L (v (x i)) := by
    funext i
    exact (IsScalarTower.algebraMap_apply K Q L _).symm
  have hnorm (f : L → Q) (h : checks K f v = 0) : avg c (fun i => f (x i)) = 0 := by
    apply avg_down (L := L)
    rw [heq]
    exact hc (algebraMap Q L ∘ f) (by
      have h' := congrArg (algebraMap Q L) ((checks_iff _ _).mp h)
      rw [map_zero,map_sum] at h'
      simpa [vanishes,IsScalarTower.algebraMap_apply K Q L] using h')
  refine projected_distance hd he π₁ π₂ hp x c hi (fun i => (map_ne_zero _).mpr (hx i))
    (hammingNorm_pos_iff.mpr hn) ?_ (hnorm _ h₅) (hnorm _ h₆) (hnorm _ h₇)
  rw [heq]
  apply moment_orbit x _ hc hd (const_moment Q h₀)
  · simpa [rotated,vanishes,conjugate_exp,checks_iff] using h₁
  · simpa [rotated,vanishes,conjugate_exp,checks_iff,pow_add,mul_comm] using h₂
  · simpa [rotated,vanishes,conjugate_exp,checks_iff,pow_add,mul_comm] using h₃
  · simpa [rotated,vanishes,conjugate_exp,checks_iff,pow_add,mul_assoc,mul_comm,mul_left_comm]
      using h₄

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
