module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Bezout

/-! Jacobian–Bézout–norm codes in large characteristic. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K L Q : Type} [Field K] [Field L] [Field Q] {w n : ℕ}

theorem avg_affine_pow {x c : V L w} (a b : L) (h : ∀ j ≤ n, avg c (x^j) = 0)
    (j : ℕ) (hj : j ≤ n) : avg c ((affineV a b x)^j) = 0 := by
  suffices ∀ k r : ℕ, k+r ≤ n → avg c (x^r * (affineV a b x)^k) = 0 by
    simpa using this j 0 (by omega)
  intro k
  induction k with
  | zero => intro r hr; simpa using h r (by omega)
  | succ k ih =>
    intro r hr
    have he : x^r * (affineV a b x)^(k+1) =
        a • (x^(r+1) * (affineV a b x)^k) + b • (x^r * (affineV a b x)^k) := by
      ext i
      simp [affineV,pow_succ]
      ring
    rw [he,map_add,map_smul,map_smul,ih _ (by omega),ih _ (by omega),smul_zero,smul_zero,add_zero]

variable [Fintype K] [Fintype Q] [Fintype L] [Algebra K Q] [Algebra Q L] [Algebra K L]
  [IsScalarTower K Q L]

theorem jbn_line (hB : SimpleBezout L) (hc : n < ringChar K)
    (hm : finrank Q L = n+1) (hs : stepSize n ∣ finrank K Q)
    (u : V K (n+2)) (hu : ∀ i, u i ≠ 0) (x : V L (n+2)) (hx : Function.Injective x)
    (h : ∀ j ≤ n, avg (algebraMap K L ∘ u) (x^j) = 0) :
    ∃ a b : L, a ≠ 0 ∧ ∃ z : V Q (n+2), Function.Injective z ∧
      (∀ i, x i = z i • a + b) ∧ ∀ j ≤ n, avg (algebraMap K Q ∘ u) (z^j) = 0 := by
  let i0 := Fin.last (n+1)
  let i1 := (Fin.last n).castSucc
  let a := x i1 - x i0
  have ha : a ≠ 0 := sub_ne_zero.mpr (hx.ne (by simp [i0,i1]))
  let y := affineV a⁻¹ (-(a⁻¹ * x i0)) x
  have hyi (i) : y i = a⁻¹ * (x i - x i0) := by simp [y,affineV,mul_add,sub_eq_add_neg]
  have hy0 : y i0 = 0 := by rw [hyi,sub_self,mul_zero]
  have hy1 : y i1 = 1 := by rw [hyi];exact inv_mul_cancel₀ ha
  have hy : Function.Injective y := by
    intro i j hij
    rw [hyi,hyi] at hij
    exact hx (sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero ha) hij))
  have hmy : ∀ j ≤ n, avg (algebraMap K L ∘ u) (y^j) = 0 := avg_affine_pow _ _ h
  have hf (i : Fin (n+2)) : y i ∈ Set.range (algebraMap Q L) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨0, (map_zero _).trans hy0.symm⟩
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact ⟨1, (map_one _).trans hy1.symm⟩
    let f : Fin n → Fin (n+2) := fun i => i.castSucc.castSucc
    refine orbit_descent hB hc hm hs (u ∘ f) (u i1) (fun _ => hu _) (y ∘ f)
      (hy.comp ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))) ?_ k
    intro l
    have hh := hmy (l.val+1) l.isLt
    rw [avg_apply,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hh
    simpa [Function.comp_apply,Pi.pow_apply,show y (Fin.last (n+1)) = 0 from hy0,
      show y (Fin.last n).castSucc = 1 from hy1,f,i1] using hh
  choose z hz using hf
  refine ⟨a,x i0,ha,z,fun i j h => hy ((hz i).symm.trans ((congrArg _ h).trans (hz j))),?_,?_⟩
  · intro i
    rw [Algebra.smul_def,hz,hyi,mul_comm _ a,←mul_assoc,mul_inv_cancel₀ ha,one_mul,sub_add_cancel]
  intro j hj
  apply avg_down (L := L)
  have heq : algebraMap Q L ∘ (algebraMap K Q ∘ u) = algebraMap K L ∘ u := by
    funext i; exact (IsScalarTower.algebraMap_apply K Q L _).symm
  rw [heq,show algebraMap Q L ∘ (z^j) = y^j by funext i; simp [hz]]
  exact hmy _ hj

theorem jbn_distance (hB : SimpleBezout L) (hc : n < ringChar K)
    (hm : finrank Q L = n+1) (hs : stepSize n ∣ finrank K Q)
    (u : V K w) (hu : ∀ i, u i ≠ 0) (x : V L w) (hx : Function.Injective x)
    (hw : 0 < w) (h : ∀ j ≤ n, avg (algebraMap K L ∘ u) (x^j) = 0)
    (hn : avg (algebraMap K Q ∘ u) (fun i => Algebra.norm Q (x i)) = 0) :
    n+3 ≤ w := by
  have hnz : algebraMap K L ∘ u ≠ 0 := by
    exact fun he => (map_ne_zero (algebraMap K L)).mpr (hu ⟨0,hw⟩) (congrFun he _)
  have hd := powers_distance hnz hx h
  by_contra! hh
  obtain rfl : w = n+2 := by omega
  obtain ⟨a,b,ha,z,hz,he,hz'⟩ := jbn_line hB hc hm hs u hu x hx h
  simp_rw [he] at hn
  have hnz' : algebraMap K Q ∘ u ≠ 0 := by
    exact fun he => (map_ne_zero (algebraMap K Q)).mpr (hu ⟨0,hw⟩) (congrFun he _)
  have hd' : n+1+2 ≤ n+2 := by
    apply powers_distance hnz' hz
    intro j hj
    rcases hj.eq_or_lt with rfl | hl
    · exact affine_norm hm _ _ a b ha hn (fun j hj => hz' j (by omega))
    exact hz' j (by omega)
  omega

theorem jbn_code [DecidableEq K] (hB : SimpleBezout L) (hc : n < ringChar K)
    (hm : finrank Q L = n+1) (hs : stepSize n ∣ finrank K Q) :
    CodeParams K (fun x : L => ((1 : K), (fun j : Fin n => x^(j.val+1)), Algebra.norm Q x))
      (Fintype.card Q ^ (n+1)) ((n*(n+1)+1)*finrank K Q+1) (n+3) := by
  have hd' : finrank K L = finrank K Q * (n+1) := by rw [←finrank_mul_finrank K Q L,hm]
  apply check_bound (by rw [Module.card_eq_pow_finrank (K := Q),hm])
  · simp only [Module.finrank_prod,finrank_self,hd',Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)
  intro v hv hn
  simp only [checks_pair,Prod.mk.injEq,Prod.zero_eq_mk] at hv
  obtain ⟨h₀,h₁,h₂⟩ := hv
  obtain ⟨x,hi,hx,hc'⟩ := support_index v rfl
  apply jbn_distance hB hc hm hs (v ∘ x) hx x hi (hammingNorm_pos_iff.mpr hn)
  · intro j hj
    cases j with
    | zero =>
      rw [pow_zero]
      have h' : ∑ i, v i = 0 := by simpa [checks] using h₀
      exact hc' (fun _ => 1) (by simp [vanishes,←map_sum,h'])
    | succ j =>
      apply hc' (fun i => i^(j+1))
      simpa [vanishes,checks,Finset.sum_apply,Algebra.smul_def] using congrFun h₁ ⟨j,hj⟩
  · apply avg_down (L := L)
    have heq : algebraMap Q L ∘ (algebraMap K Q ∘ (v ∘ x)) = fun i => algebraMap K L (v (x i)) := by
      funext i; exact (IsScalarTower.algebraMap_apply K Q L _).symm
    rw [heq]
    exact hc' (algebraMap Q L ∘ Algebra.norm Q) (by
      have h' := congrArg (algebraMap Q L) ((checks_iff _ _).mp h₂)
      rw [map_zero,map_sum] at h'
      simpa [vanishes,IsScalarTower.algebraMap_apply K Q L] using h')

end InfoTheory.PaperProofs.LinearFccStructuralGaps
