import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.CommAndAchiev
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Theorem 1, Part 2: Compressed `T`-Noise Linear Achievability

Formalizes Theorem 1, Part 2 (`thm:comm-achiev`, Eqs. 8–9) and Appendix A:
1. **Schwartz–Zippel lemma** (`mvpoly_exists_ne_zero`) over finite fields with `totalDegree < |Fq|`.
2. **Linear-entropy & linear-privacy bridge** (`rvH_linear_map_uniform`, `rvIc_linear_rank_zero`).
3. **Layers 1–3 compressed `T`-noise linear construction** over every sufficiently large finite field `Fq`
   at both vertices `b ∈ {0, r}`, attaining:
   - `R_{X_1} = R_{Y_1} = 1`, `(x, y) = (1 / L_b, m_b / L_b)`
   - `R_Z ≤ 1 + (p - 1_{T = 0}) / L_b` (and exact uniform `H(Z_i)/(L log₂ q) = 1 + p / L_b` at `T = 1`)
   - `R_Σ ≤ R^* / L_b = max(U, V + min(1, V₀ / L_b)) + T * (1 + p / L_b) ≤ p * (1 + T / L_b)`
   - Time-sharing between `b = 0` and `b = r` achieving the entire communication boundary in `R_star`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

section SchwartzZippel

/-- **Schwartz–Zippel lemma (existence of a nonvanishing point)**:
    Every nonzero multivariate polynomial `P ∈ MvPolynomial (Fin n) K` over a finite field `K`
    with `P.totalDegree < Fintype.card K` has an evaluation point `x : Fin n → K` with `eval x P ≠ 0`. -/
lemma mvpoly_exists_ne_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) K), P ≠ 0 → P.totalDegree < Fintype.card K →
      ∃ x : Fin n → K, MvPolynomial.eval x P ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP _
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hP
    ext d
    have hd : d = 0 := Finsupp.ext fun i => Fin.elim0 i
    subst hd
    rw [MvPolynomial.coeff_zero]
    rw [MvPolynomial.eval_eq'] at h0
    have hsum : ∑ s ∈ P.support, P.coeff s * ∏ i : Fin 0, Fin.elim0 i ^ s i = P.coeff 0 := by
      by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ P.support
      · have hsup : P.support = {0} := by
          ext s; simp only [Finset.mem_singleton]
          exact ⟨fun _ => Finsupp.ext fun i => Fin.elim0 i, fun hs => hs ▸ hmem⟩
        rw [hsup, Finset.sum_singleton]; simp
      · have hsup : P.support = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
          have : s = 0 := Finsupp.ext fun i => Fin.elim0 i
          exact hmem (this ▸ hs)
        rw [hsup, Finset.sum_empty]
        exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    rw [hsum] at h0; exact h0
  | succ n ih =>
    intro P hP hdeg
    let Q : Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.finSuccEquiv K n P
    have hQ : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv K n).map_eq_zero_iff.mp h)
    let c : MvPolynomial (Fin n) K := Q.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    -- Both Q.natDegree ≤ P.totalDegree and c.totalDegree ≤ P.totalDegree!
    have hdeg_le : Q.natDegree ≤ P.totalDegree ∧ c.totalDegree ≤ P.totalDegree := by
      have hmem : ∀ s ∈ c.support, (Finsupp.cons Q.natDegree s) ∈ P.support := by
        intro s hs
        rw [MvPolynomial.mem_support_iff] at hs ⊢
        have hcoeff : (Q.coeff Q.natDegree).coeff s = P.coeff (Finsupp.cons Q.natDegree s) := by
          exact MvPolynomial.finSuccEquiv_coeff_coeff s P Q.natDegree
        rw [← hcoeff]; exact hs
      have hne_c : c.support.Nonempty := MvPolynomial.support_nonempty.mpr hc
      obtain ⟨s₀, hs₀⟩ := hne_c
      have h1 : Q.natDegree ≤ P.totalDegree := by
        have hle := MvPolynomial.le_totalDegree (hmem s₀ hs₀)
        simp only [Finsupp.sum_cons] at hle
        omega
      have h2 : c.totalDegree ≤ P.totalDegree := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun s hs => ?_
        have hle := MvPolynomial.le_totalDegree (hmem s hs)
        simp only [Finsupp.sum_cons] at hle
        omega
      exact ⟨h1, h2⟩
    obtain ⟨x', hx'⟩ := ih c hc (lt_of_le_of_lt hdeg_le.2 hdeg)
    let q : Polynomial K := Q.map (MvPolynomial.eval x')
    have hq_coeff : q.coeff Q.natDegree = MvPolynomial.eval x' c := by
      dsimp only [q, c]; rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
    have hq_ne : q ≠ 0 := fun h => hx' (by rw [← hq_coeff, h, Polynomial.coeff_zero])
    have hq_deg : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    have hroots_lt : q.roots.toFinset.card < Fintype.card K := by
      calc q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ Q.natDegree := hq_deg
        _ ≤ P.totalDegree := hdeg_le.1
        _ < Fintype.card K := hdeg
    have hex_a : ∃ a : K, a ∉ q.roots.toFinset := by
      by_contra hno; push Not at hno
      have : q.roots.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr hno
      rw [this, Finset.card_univ] at hroots_lt; exact lt_irrefl _ hroots_lt
    obtain ⟨a, ha⟩ := hex_a
    have hqa : q.eval a ≠ 0 := by
      intro h0
      exact ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))
    refine ⟨Fin.cons a x', ?_⟩
    have heval : MvPolynomial.eval (Fin.cons a x') P = q.eval a := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' x' a P
      simpa [q, Q, Polynomial.eval_map] using h1
    rwa [heval]

lemma mvpoly_totalDegree_finset_prod {K ι : Type*} [CommRing K] {N : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

lemma mvpoly_totalDegree_finset_sum {K ι : Type*} [CommRing K] {N : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) K) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

/-- **Simultaneous nonvanishing for a finite family of polynomials**:
    If `P : ι → MvPolynomial (Fin N) K` is a finite family of nonzero polynomials with
    `∑ k, (P k).totalDegree < Fintype.card K`, there exists `x : Fin N → K` where every `P k` is nonzero. -/
lemma mvpoly_exists_simultaneous_ne_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {ι : Type*} [Fintype ι] {N : ℕ}
    (P : ι → MvPolynomial (Fin N) K) (hP : ∀ k, P k ≠ 0)
    (hdeg : ∑ k : ι, (P k).totalDegree < Fintype.card K) :
    ∃ x : Fin N → K, ∀ k : ι, MvPolynomial.eval x (P k) ≠ 0 := by
  let Pprod : MvPolynomial (Fin N) K := ∏ k : ι, P k
  have hprod_ne : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hP k
  have hprod_deg : Pprod.totalDegree ≤ ∑ k : ι, (P k).totalDegree :=
    mvpoly_totalDegree_finset_prod _ _
  obtain ⟨x, hx⟩ := mvpoly_exists_ne_zero N Pprod hprod_ne (lt_of_le_of_lt hprod_deg hdeg)
  refine ⟨x, fun k hk => hx ?_⟩
  simp only [Pprod, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) hk

/-- Degree bound for the determinant of a matrix of degree-`≤ 1` multivariate polynomials. -/
lemma totalDegree_det_le {K : Type*} [CommRing K] {N r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin N) K))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ r := by
  rw [Matrix.det_apply]
  refine le_trans (mvpoly_totalDegree_finset_sum _ _) (Finset.sup_le fun σ _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  calc (∏ i : Fin r, M (σ i) i).totalDegree
      ≤ ∑ i : Fin r, (M (σ i) i).totalDegree := mvpoly_totalDegree_finset_prod _ _
    _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => hM (σ i) i
    _ = r := by simp

/-- **Simultaneous generic full-row-rank via Schwartz–Zippel**:
    Given a finite family `k : ι` of matrices `M k : Matrix (Fin (r k)) (Fin (c k)) (MvPolynomial (Fin N) K)`
    whose entries have `totalDegree ≤ 1`, if each `k` admits a column injection `cols k : Fin (r k) ↪ Fin (c k)`
    and an individual witness `x k : Fin N → K` making `(M k).submatrix id (cols k)` invertible at `x k`,
    then over any finite field `K` with `∑ k, r k < Fintype.card K`, there exists a SINGLE `x : Fin N → K`
    making EVERY `((M k).map (MvPolynomial.eval x)).submatrix id (cols k)` invertible (hence full row rank `r k`). -/
lemma exists_simultaneous_full_row_rank {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {ι : Type*} [Fintype ι] {N : ℕ}
    (r c : ι → ℕ)
    (M : ∀ k : ι, Matrix (Fin (r k)) (Fin (c k)) (MvPolynomial (Fin N) K))
    (hdeg : ∀ k i j, (M k i j).totalDegree ≤ 1)
    (cols : ∀ k : ι, Fin (r k) → Fin (c k))
    (hwit : ∀ k : ι, ∃ x : Fin N → K,
      (((M k).submatrix id (cols k)).map (MvPolynomial.eval x)).det ≠ 0)
    (hcard : ∑ k : ι, r k < Fintype.card K) :
    ∃ x : Fin N → K, ∀ k : ι,
      (((M k).submatrix id (cols k)).map (MvPolynomial.eval x)).det ≠ 0 := by
  let P : ι → MvPolynomial (Fin N) K := fun k => ((M k).submatrix id (cols k)).det
  have hP_ne : ∀ k, P k ≠ 0 := fun k h0 => by
    obtain ⟨x, hx⟩ := hwit k
    apply hx
    have hmap : (((M k).submatrix id (cols k)).map (MvPolynomial.eval x)).det =
        MvPolynomial.eval x (P k) := by
      dsimp only [P]; rw [RingHom.map_det]; rfl
    rw [hmap, h0, map_zero]
  have hP_deg : ∑ k : ι, (P k).totalDegree < Fintype.card K := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => ?_) hcard
    exact totalDegree_det_le _ (fun i j => hdeg k i (cols k j))
  obtain ⟨x, hx⟩ := mvpoly_exists_simultaneous_ne_zero P hP_ne hP_deg
  refine ⟨x, fun k => ?_⟩
  have hmap : (((M k).submatrix id (cols k)).map (MvPolynomial.eval x)).det =
      MvPolynomial.eval x (P k) := by
    dsimp only [P]; rw [RingHom.map_det]; rfl
  rw [hmap]; exact hx k

end SchwartzZippel

section LinearEntropyBridge

/-- **Linear-map entropy under uniform distribution**:
    If `f : V →ₗ[Fq] E` is a linear map between finite-dimensional vector spaces over a finite field `Fq`,
    then under the uniform distribution on `V`, `rvH (ProbDist.uniform V) f = finrank(range f) * log₂ |Fq|`. -/
lemma rvH_linear_map_uniform {Fq V E : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [AddCommGroup V] [Module Fq V] [Fintype V] [DecidableEq V] [Nonempty V]
    [AddCommGroup E] [Module Fq E] [Fintype E] [DecidableEq E]
    (f : V →ₗ[Fq] E) :
    rvH (ProbDist.uniform (α := V)) f =
      (Module.finrank Fq (LinearMap.range f) : ℝ) * log2 (Fintype.card Fq : ℝ) := by
  classical
  -- Every y in range f has fiber cardinality = Fintype.card (ker f)!
  have hfib : ∀ y : E,
      (Finset.univ.filter fun x : V => f x = y).card =
        if y ∈ LinearMap.range f then Fintype.card (LinearMap.ker f) else 0 := by
    intro y
    split_ifs with hy
    · rcases hy with ⟨x₀, rfl⟩
      refine Finset.card_bij (fun x hx => (⟨x - x₀, by
        simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact (Finset.mem_filter.mp hx).2⟩ : LinearMap.ker f)) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        have : x₁ - x₀ = x₂ - x₀ := congrArg Subtype.val h
        exact sub_left_inj.mp this
      · intro ⟨k, hk⟩ _
        refine ⟨k + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp hk, zero_add]⟩, ?_⟩
        ext; simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hfx; exact hy ⟨x, hfx⟩
  -- Restrict codomain of f to LinearMap.range f so every fiber has constant cardinality Fintype.card (ker f)!
  let fR : V → LinearMap.range f := fun x => ⟨f x, LinearMap.mem_range_self f x⟩
  have hfibR : ∀ y : LinearMap.range f,
      (Finset.univ.filter fun x : V => fR x = y).card = Fintype.card (LinearMap.ker f) := by
    intro ⟨y, hy⟩
    have heq : (Finset.univ.filter fun x : V => fR x = ⟨y, hy⟩) = (Finset.univ.filter fun x : V => f x = y) := by
      ext x; simp [fR]
    rw [heq, hfib y, ite_eq_left hy]
  have hmap := uniform_map_of_const_fiber fR (Fintype.card (LinearMap.ker f)) hfibR
  have hcomp : rvH (ProbDist.uniform (α := V)) f = rvH (ProbDist.uniform (α := V)) fR := by
    apply le_antisymm
    · exact rvH_comp_le (ProbDist.uniform (α := V)) fR Subtype.val
    · let invR : E → LinearMap.range f := fun y => if hy : y ∈ LinearMap.range f then ⟨y, hy⟩ else 0
      have h1 := rvH_comp_le (ProbDist.uniform (α := V)) f invR
      have hfn : (fun x => invR (f x)) = fR := by
        funext x; simp [invR, fR]
      rwa [hfn] at h1
  rw [hcomp]
  unfold rvH
  rw [hmap]
  -- shannonEntropy (ProbDist.uniform : ProbDist (LinearMap.range f)) = log2 (Fintype.card (LinearMap.range f))
  have hunif : shannonEntropy (ProbDist.uniform (α := LinearMap.range f)) =
      log2 (Fintype.card (LinearMap.range f) : ℝ) := by
    unfold shannonEntropy ProbDist.uniform negPLogP log2
    dsimp only
    have hpos : (0 : ℝ) < (Fintype.card (LinearMap.range f) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hinv_pos : (0 : ℝ) < 1 / (Fintype.card (LinearMap.range f) : ℝ) := div_pos one_pos hpos
    have hne : ¬ (1 / (Fintype.card (LinearMap.range f) : ℝ) ≤ 0) := not_le.mpr hinv_pos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ite_eq_right hne]
    rw [one_div, Real.log_inv, neg_div]
    field_simp [ne_of_gt hpos]
  rw [hunif, Module.card_eq_pow_finrank (K := Fq) (V := LinearMap.range f)]
  unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]

/-- **Linear conditional mutual information criterion**:
    For linear maps `f, g, h` on a finite-dimensional `Fq`-vector space `V` under `ProbDist.uniform V`,
    `rvIc (ProbDist.uniform V) f g h = 0` iff
    `finrank(range (f.prod h)) + finrank(range (g.prod h)) = finrank(range (f.prod (g.prod h))) + finrank(range h)`. -/
lemma rvIc_linear_zero_iff {Fq V E₁ E₂ E₃ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [AddCommGroup V] [Module Fq V] [Fintype V] [DecidableEq V] [Nonempty V]
    [AddCommGroup E₁] [Module Fq E₁] [Fintype E₁] [DecidableEq E₁]
    [AddCommGroup E₂] [Module Fq E₂] [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup E₃] [Module Fq E₃] [Fintype E₃] [DecidableEq E₃]
    (f : V →ₗ[Fq] E₁) (g : V →ₗ[Fq] E₂) (h : V →ₗ[Fq] E₃) :
    rvIc (ProbDist.uniform (α := V)) f g h = 0 ↔
      Module.finrank Fq (LinearMap.range (f.prod h)) +
        Module.finrank Fq (LinearMap.range (g.prod h)) =
      Module.finrank Fq (LinearMap.range (f.prod (g.prod h))) +
        Module.finrank Fq (LinearMap.range h) := by
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := by
    unfold log2
    have h1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card Fq)
    exact div_pos (Real.log_pos h1) (Real.log_pos (by norm_num))
  unfold rvIc
  have h1 := rvH_linear_map_uniform (f.prod h)
  have h2 := rvH_linear_map_uniform (g.prod h)
  have h3 := rvH_linear_map_uniform (f.prod (g.prod h))
  have h4 := rvH_linear_map_uniform h
  change (rvH (ProbDist.uniform (α := V)) (f.prod h) + rvH (ProbDist.uniform (α := V)) (g.prod h) -
      rvH (ProbDist.uniform (α := V)) (f.prod (g.prod h)) - rvH (ProbDist.uniform (α := V)) h = 0) ↔ _
  rw [h1, h2, h3, h4]
  constructor
  · intro heq
    have hsub : ((Module.finrank Fq (LinearMap.range (f.prod h)) : ℝ) +
        (Module.finrank Fq (LinearMap.range (g.prod h)) : ℝ) -
        (Module.finrank Fq (LinearMap.range (f.prod (g.prod h))) : ℝ) -
        (Module.finrank Fq (LinearMap.range h) : ℝ)) * log2 (Fintype.card Fq : ℝ) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hsub).resolve_right (ne_of_gt hlog_pos)
    have hcast : ((Module.finrank Fq (LinearMap.range (f.prod h)) +
        Module.finrank Fq (LinearMap.range (g.prod h)) : ℕ) : ℝ) =
        ((Module.finrank Fq (LinearMap.range (f.prod (g.prod h))) +
        Module.finrank Fq (LinearMap.range h) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  · intro heq
    have hcast : ((Module.finrank Fq (LinearMap.range (f.prod h)) : ℝ) +
        (Module.finrank Fq (LinearMap.range (g.prod h)) : ℝ)) =
        ((Module.finrank Fq (LinearMap.range (f.prod (g.prod h))) : ℝ) +
        (Module.finrank Fq (LinearMap.range h) : ℝ)) := by exact_mod_cast heq
    nlinarith

end LinearEntropyBridge

/-! ## Part 2: Rank-Squeeze Lemma, Convexity Bound, and Vandermonde Helpers -/

private lemma finrank_range_prod_le {Fq V A B : Type*} [Field Fq]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    [AddCommGroup A] [Module Fq A] [FiniteDimensional Fq A]
    [AddCommGroup B] [Module Fq B] [FiniteDimensional Fq B]
    (f : V →ₗ[Fq] A) (g : V →ₗ[Fq] B) :
    Module.finrank Fq (LinearMap.range (f.prod g)) ≤
      Module.finrank Fq (LinearMap.range f) + Module.finrank Fq (LinearMap.range g) := by
  have hle : LinearMap.range (f.prod g) ≤ (LinearMap.range f).prod (LinearMap.range g) := by
    rintro ⟨a, b⟩ ⟨v, hv⟩
    have hv' : (f v, g v) = (a, b) := hv
    exact ⟨⟨v, (Prod.mk.inj hv').1⟩, ⟨v, (Prod.mk.inj hv').2⟩⟩
  let e : ((LinearMap.range f).prod (LinearMap.range g)) ≃ₗ[Fq]
      (LinearMap.range f × LinearMap.range g) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc Module.finrank Fq (LinearMap.range (f.prod g))
      ≤ Module.finrank Fq ((LinearMap.range f).prod (LinearMap.range g)) := Submodule.finrank_mono hle
    _ = Module.finrank Fq (LinearMap.range f × LinearMap.range g) := e.finrank_eq
    _ = Module.finrank Fq (LinearMap.range f) + Module.finrank Fq (LinearMap.range g) :=
        Module.finrank_prod

private lemma finrank_prod_sub_le {Fq W V A B : Type*} [Field Fq]
    [AddCommGroup W] [Module Fq W] [FiniteDimensional Fq W]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    [AddCommGroup A] [Module Fq A] [FiniteDimensional Fq A]
    [AddCommGroup B] [Module Fq B] [FiniteDimensional Fq B]
    (p : V →ₗ[Fq] A) (q : V →ₗ[Fq] B) (Φ : W →ₗ[Fq] V) :
    Module.finrank Fq (LinearMap.range ((p.prod q).comp Φ)) -
      Module.finrank Fq (LinearMap.range (q.comp Φ)) ≤
    Module.finrank Fq (LinearMap.range (p.prod q)) -
      Module.finrank Fq (LinearMap.range q) := by
  let π₁ : LinearMap.range (p.prod q) →ₗ[Fq] B := (LinearMap.snd Fq A B).comp (LinearMap.range (p.prod q)).subtype
  let π₂ : LinearMap.range ((p.prod q).comp Φ) →ₗ[Fq] B :=
    (LinearMap.snd Fq A B).comp (LinearMap.range ((p.prod q).comp Φ)).subtype
  have hr1 : LinearMap.range π₁ = LinearMap.range q := by
    ext y; simp only [LinearMap.mem_range, π₁, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.snd_apply, Subtype.exists]
    exact ⟨fun ⟨_, ⟨v, hv⟩, hy⟩ => ⟨v, by rw [← hy, ← hv]; rfl⟩,
           fun ⟨v, hv⟩ => ⟨(p v, q v), ⟨v, rfl⟩, hv⟩⟩
  have hr2 : LinearMap.range π₂ = LinearMap.range (q.comp Φ) := by
    ext y; simp only [LinearMap.mem_range, π₂, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.snd_apply, Subtype.exists]
    exact ⟨fun ⟨_, ⟨w, hw⟩, hy⟩ => ⟨w, by rw [← hy, ← hw]; rfl⟩,
           fun ⟨w, hw⟩ => ⟨(p (Φ w), q (Φ w)), ⟨w, rfl⟩, hw⟩⟩
  have hrn1 := LinearMap.finrank_range_add_finrank_ker π₁
  have hrn2 := LinearMap.finrank_range_add_finrank_ker π₂
  rw [hr1] at hrn1; rw [hr2] at hrn2
  have hsub : LinearMap.range ((p.prod q).comp Φ) ≤ LinearMap.range (p.prod q) :=
    LinearMap.range_comp_le_range Φ (p.prod q)
  let incl : LinearMap.ker π₂ →ₗ[Fq] LinearMap.ker π₁ :=
    { toFun := fun x => ⟨⟨x.1.1, hsub x.1.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker π₁ => z.1.1) h
  have hker_le : Module.finrank Fq (LinearMap.ker π₂) ≤ Module.finrank Fq (LinearMap.ker π₁) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- **Rank-squeeze lemma**: If a linear compression map `Φ : W →ₗ[Fq] V` preserves the
    rank of the product map `f.prod g : V →ₗ[Fq] E₁ × E₂`, then it preserves the ranks of
    both `f` and `g` individually. -/
lemma finrank_range_comp_eq_of_prod {Fq W V E₁ E₂ : Type*} [Field Fq]
    [AddCommGroup W] [Module Fq W] [FiniteDimensional Fq W]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    [AddCommGroup E₁] [Module Fq E₁] [FiniteDimensional Fq E₁]
    [AddCommGroup E₂] [Module Fq E₂] [FiniteDimensional Fq E₂]
    (f : V →ₗ[Fq] E₁) (g : V →ₗ[Fq] E₂) (Φ : W →ₗ[Fq] V)
    (hprod : Module.finrank Fq (LinearMap.range ((f.prod g).comp Φ)) =
      Module.finrank Fq (LinearMap.range (f.prod g))) :
    Module.finrank Fq (LinearMap.range (f.comp Φ)) = Module.finrank Fq (LinearMap.range f) ∧
    Module.finrank Fq (LinearMap.range (g.comp Φ)) = Module.finrank Fq (LinearMap.range g) := by
  have hle_f : Module.finrank Fq (LinearMap.range (f.comp Φ)) ≤ Module.finrank Fq (LinearMap.range f) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range Φ f)
  have hle_g : Module.finrank Fq (LinearMap.range (g.comp Φ)) ≤ Module.finrank Fq (LinearMap.range g) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range Φ g)
  have h1 := finrank_prod_sub_le f g Φ
  have h2 := finrank_prod_sub_le g f Φ
  have hswap1 : Module.finrank Fq (LinearMap.range (g.prod f)) = Module.finrank Fq (LinearMap.range (f.prod g)) := by
    let e := LinearEquiv.prodComm Fq E₁ E₂
    have heq : LinearMap.range (g.prod f) = (LinearMap.range (f.prod g)).map e.toLinearMap := by
      ext ⟨y₂, y₁⟩; simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.prod_apply, e,
        LinearEquiv.coe_coe, LinearEquiv.prodComm_apply]
      exact ⟨fun ⟨v, hv⟩ => ⟨(f v, g v), ⟨v, rfl⟩, by cases hv; rfl⟩,
             fun ⟨⟨a, b⟩, ⟨v, hv⟩, h⟩ => ⟨v, by cases hv; cases h; rfl⟩⟩
    rw [heq]; exact LinearEquiv.finrank_map_eq e _
  have hswap2 : Module.finrank Fq (LinearMap.range ((g.prod f).comp Φ)) =
      Module.finrank Fq (LinearMap.range ((f.prod g).comp Φ)) := by
    let e := LinearEquiv.prodComm Fq E₁ E₂
    have heq : LinearMap.range ((g.prod f).comp Φ) = (LinearMap.range ((f.prod g).comp Φ)).map e.toLinearMap := by
      ext ⟨y₂, y₁⟩; simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        LinearMap.prod_apply, e, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply]
      exact ⟨fun ⟨w, hw⟩ => ⟨(f (Φ w), g (Φ w)), ⟨w, rfl⟩, by cases hw; rfl⟩,
             fun ⟨⟨a, b⟩, ⟨w, hw⟩, h⟩ => ⟨w, by cases hw; cases h; rfl⟩⟩
    rw [heq]; exact LinearEquiv.finrank_map_eq e _
  have hfg_le_f : Module.finrank Fq (LinearMap.range f) ≤ Module.finrank Fq (LinearMap.range (f.prod g)) := by
    have h1 : LinearMap.range f = LinearMap.range ((LinearMap.fst Fq E₁ E₂).comp (LinearMap.range (f.prod g)).subtype) := by
      ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply, Subtype.exists]
      exact ⟨fun ⟨v, hv⟩ => ⟨(f v, g v), ⟨v, rfl⟩, hv⟩, fun ⟨_, ⟨v, hv⟩, hy⟩ => ⟨v, by rw [← hy, ← hv]; rfl⟩⟩
    rw [h1]; exact LinearMap.finrank_range_le _
  have hfg_le_g : Module.finrank Fq (LinearMap.range g) ≤ Module.finrank Fq (LinearMap.range (f.prod g)) := by
    have h1 : LinearMap.range g = LinearMap.range ((LinearMap.snd Fq E₁ E₂).comp (LinearMap.range (f.prod g)).subtype) := by
      ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply, Subtype.exists]
      exact ⟨fun ⟨v, hv⟩ => ⟨(f v, g v), ⟨v, rfl⟩, hv⟩, fun ⟨_, ⟨v, hv⟩, hy⟩ => ⟨v, by rw [← hy, ← hv]; rfl⟩⟩
    rw [h1]; exact LinearMap.finrank_range_le _
  have hfgΦ_le_f : Module.finrank Fq (LinearMap.range (f.comp Φ)) ≤
      Module.finrank Fq (LinearMap.range ((f.prod g).comp Φ)) := by
    have h1 : LinearMap.range (f.comp Φ) =
        LinearMap.range ((LinearMap.fst Fq E₁ E₂).comp (LinearMap.range ((f.prod g).comp Φ)).subtype) := by
      ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply, Subtype.exists]
      exact ⟨fun ⟨w, hw⟩ => ⟨(f (Φ w), g (Φ w)), ⟨w, rfl⟩, hw⟩, fun ⟨_, ⟨w, hw⟩, hy⟩ => ⟨w, by rw [← hy, ← hw]; rfl⟩⟩
    rw [h1]; exact LinearMap.finrank_range_le _
  have hfgΦ_le_g : Module.finrank Fq (LinearMap.range (g.comp Φ)) ≤
      Module.finrank Fq (LinearMap.range ((f.prod g).comp Φ)) := by
    have h1 : LinearMap.range (g.comp Φ) =
        LinearMap.range ((LinearMap.snd Fq E₁ E₂).comp (LinearMap.range ((f.prod g).comp Φ)).subtype) := by
      ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply, Subtype.exists]
      exact ⟨fun ⟨w, hw⟩ => ⟨(f (Φ w), g (Φ w)), ⟨w, rfl⟩, hw⟩, fun ⟨_, ⟨w, hw⟩, hy⟩ => ⟨w, by rw [← hy, ← hw]; rfl⟩⟩
    rw [h1]; exact LinearMap.finrank_range_le _
  omega

/-- **Convexity bound (Appendix B, Step 1)**:
    For `b ∈ {0, r}` and any `Tset ⊆ User U V` with `|Tset| ≤ T`, writing
    `c_u = |Tset ∩ M_u|`, we have `∑ u, (min c_u V₀ - b) ≤ s_b`. -/
lemma sum_min_sub_le_sVertex {U U₀ V V₀ T b : ℕ} (hadm : Admissible U U₀ V V₀ T)
    (hb : b = 0 ∨ b = rParam V₀ T) (Tset : Finset (User U V)) (hT : Tset.card ≤ T) :
    ∑ u : Fin U, (min (Tset.filter (fun i => i.1 = u)).card V₀ - b) ≤ sVertex V₀ T b := by
  obtain ⟨_, hr, hdiv, _⟩ := admissible_facts hadm
  have hsum_c : ∑ u : Fin U, (Tset.filter (fun i => i.1 = u)).card = Tset.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i; simp
    · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rcases hb with rfl | rfl
  · -- b = 0: sVertex V₀ T 0 = a * V₀ + r = T
    have hs0 : sVertex V₀ T 0 = T := by unfold sVertex mVertex; omega
    rw [hs0]
    calc ∑ u : Fin U, (min (Tset.filter (fun i => i.1 = u)).card V₀ - 0)
        ≤ ∑ u : Fin U, (Tset.filter (fun i => i.1 = u)).card :=
          Finset.sum_le_sum fun u _ => by simp
      _ = Tset.card := hsum_c
      _ ≤ T := hT
  · -- b = r: sVertex V₀ T r = a * (V₀ - r)
    set r := rParam V₀ T
    set a := aParam V₀ T
    have hsr : sVertex V₀ T r = a * (V₀ - r) := by unfold sVertex mVertex; dsimp [a, r]; omega
    rw [hsr]
    let S : Finset (Fin U) := Finset.univ.filter fun u => r < (Tset.filter (fun i => i.1 = u)).card
    have hsum_S : ∑ u : Fin U, (min (Tset.filter (fun i => i.1 = u)).card V₀ - r) =
        ∑ u ∈ S, (min (Tset.filter (fun i => i.1 = u)).card V₀ - r) := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
      omega
    rw [hsum_S]
    by_cases hSa : S.card ≤ a
    · calc ∑ u ∈ S, (min (Tset.filter (fun i => i.1 = u)).card V₀ - r)
          ≤ ∑ _u ∈ S, (V₀ - r) := Finset.sum_le_sum fun u _ => Nat.sub_le_sub_right (min_le_right _ _) r
        _ = S.card * (V₀ - r) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ a * (V₀ - r) := Nat.mul_le_mul_right _ hSa
    · -- S.card ≥ a + 1:
      have hge : a + 1 ≤ S.card := by omega
      have hsum_add : ∑ u ∈ S, (min (Tset.filter (fun i => i.1 = u)).card V₀ - r) + S.card * r =
          ∑ u ∈ S, min (Tset.filter (fun i => i.1 = u)).card V₀ := by
        rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hgt : r < (Tset.filter (fun i => i.1 = u)).card := (Finset.mem_filter.mp hu).2
        omega
      have hsum_le_T : ∑ u ∈ S, min (Tset.filter (fun i => i.1 = u)).card V₀ ≤ a * V₀ + r := by
        calc ∑ u ∈ S, min (Tset.filter (fun i => i.1 = u)).card V₀
            ≤ ∑ u ∈ S, (Tset.filter (fun i => i.1 = u)).card := Finset.sum_le_sum fun u _ => min_le_left _ _
          _ ≤ ∑ u : Fin U, (Tset.filter (fun i => i.1 = u)).card :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
          _ = Tset.card := hsum_c
          _ ≤ a * V₀ + r := by omega
      have hmul : a * (V₀ - r) + (a + 1) * r = a * V₀ + r := by
        rw [Nat.mul_sub, Nat.add_mul, one_mul]
        have hle : a * r ≤ a * V₀ := Nat.mul_le_mul_left a (le_of_lt hr)
        omega
      have hSr : (a + 1) * r ≤ S.card * r := Nat.mul_le_mul_right r hge
      omega

/-! ## Part 3: Vandermonde Interpolation and Layer 1 (`G_u`, `β`, `Ψ`) -/

/-- Over any finite field with `V + 1 ≤ |Fq|`, there exist `V` distinct nonzero elements. -/
lemma exists_distinct_nonzero {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {V : ℕ} (hV : V + 1 ≤ Fintype.card Fq) :
    ∃ β : Fin V → Fq, Function.Injective β ∧ ∀ v : Fin V, β v ≠ 0 := by
  have hcard : V ≤ (Finset.univ.erase (0 : Fq)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin V ≃ S := (Finset.equivFinOfCardEq hS_card).symm
  refine ⟨fun v => (e v).1, fun v₁ v₂ h => e.injective (Subtype.ext h), fun v => ?_⟩
  exact (Finset.mem_erase.mp (hS_sub (e v).2)).1

/-- A Vandermonde matrix on injective nodes has nonzero determinant. -/
lemma vandermonde_det_ne_zero {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {k : ℕ} {x : Fin k → Fq} (hx : Function.Injective x) :
    (Matrix.vandermonde x).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hne : j ≠ i := ne_of_gt (Finset.mem_Ioi.mp hj)
  exact sub_ne_zero.mpr (fun h => hne (hx h))

/-- Any `d × c` matrix of full row rank `d ≤ t` admits a `c × t` matrix `R` such that
    `M * R` has full row rank `d`. -/
lemma exists_right_mul_full_row_rank {Fq : Type*} [Field Fq]
    {d c t : ℕ} (M : Matrix (Fin d) (Fin c) Fq)
    (hr : Module.finrank Fq (LinearMap.range M.mulVecLin) = d) (hdt : d ≤ t) :
    ∃ R : Matrix (Fin c) (Fin t) Fq,
      Module.finrank Fq (LinearMap.range (M * R).mulVecLin) = d := by
  have hsurj : Function.Surjective M.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [hr, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective M.mulVecLin
    (LinearMap.range_eq_top.mpr hsurj)
  -- Define R : Fin c → Fin t → Fq using the matrix of g on the first d columns and 0 elsewhere:
  let R : Matrix (Fin c) (Fin t) Fq := fun k j =>
    if hj : j.1 < d then g (Pi.single ⟨j.1, hj⟩ 1) k else 0
  refine ⟨R, ?_⟩
  have hsurj' : Function.Surjective (M * R).mulVecLin := by
    intro y
    let z : Fin t → Fq := fun j => if hj : j.1 < d then y ⟨j.1, hj⟩ else 0
    refine ⟨z, ?_⟩
    -- Compute (M * R).mulVec z = M.mulVec (R.mulVec z) = M.mulVec (g y) = y:
    have hRz : R.mulVec z = g y := by
      -- Express y = ∑ i : Fin d, y i • Pi.single i 1:
      have hy : y = ∑ i : Fin d, y i • Pi.single i (1 : Fq) := by
        ext i; simp [Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      ext k
      simp only [Matrix.mulVec, dotProduct, R, z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin t => j.1 < d))]
      · refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro i _; exact ⟨⟨i.1, lt_of_lt_of_le i.2 hdt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro j hj
          have hlt : j.1 < d := (Finset.mem_filter.mp hj).2
          simp only [hlt, ↓reduceDIte, mul_comm]
      · intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj, ↓reduceDIte, mul_zero]
    change (M * R).mulVec z = y
    rw [← Matrix.mulVec_mulVec, hRz]
    exact LinearMap.congr_fun hg y
  rw [LinearMap.range_eq_top.mpr hsurj', finrank_top, Module.finrank_fin_fun]

/-- Full row rank of a `d × c` matrix `M` holds iff `∃` `d` columns forming a matrix with nonzero det.
    Here we provide the direct direction: if `colSel : Fin d → Fin c` gives a square submatrix
    `M.submatrix id colSel` with nonzero determinant, then `finrank (range M.mulVecLin) = d`. -/
lemma finrank_mulVecLin_eq_of_submatrix_det_ne_zero {Fq : Type*} [Field Fq]
    {d c : ℕ} (M : Matrix (Fin d) (Fin c) Fq) (colSel : Fin d → Fin c)
    (hdet : (M.submatrix id colSel).det ≠ 0) :
    Module.finrank Fq (LinearMap.range M.mulVecLin) = d := by
  have hunit : IsUnit (M.submatrix id colSel).det := isUnit_iff_ne_zero.mpr hdet
  let invM := (M.submatrix id colSel)⁻¹
  have hmul : (M.submatrix id colSel) * invM = 1 := Matrix.mul_nonsing_inv _ hunit
  have hsurj : Function.Surjective M.mulVecLin := by
    intro y
    let v := invM.mulVec y
    -- Scatter v along colSel (summing if colSel wasn't injective, though it is):
    let x : Fin c → Fq := fun k => ∑ j ∈ Finset.univ.filter (fun j => colSel j = k), v j
    refine ⟨x, ?_⟩
    change M.mulVec x = y
    have h1 : M.mulVec x = (M.submatrix id colSel).mulVec v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, Matrix.submatrix_apply, id_eq]
      calc ∑ k : Fin c, M i k * ∑ j ∈ Finset.univ.filter (fun j => colSel j = k), v j
          = ∑ k : Fin c, ∑ j ∈ Finset.univ.filter (fun j => colSel j = k), M i (colSel j) * v j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        _ = ∑ j : Fin d, M i (colSel j) * v j := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext j; simp
            · intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro j h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

/-- **Layer 1 Single-Secret Compressed `T`-Noise Encoder (Appendix B, Step 1)**:
    For any admissible `(U, U₀, V, V₀, T)` and vertex `b ∈ {0, r}`, setting
    `m = mVertex V₀ b`, `s = sVertex V₀ T b`, `L = LVertex U₀ V₀ T b`, there exists a
    field-size threshold `Q₁` (depending only on `U, U₀, V, V₀, T, b`) such that over every
    finite field `Fq` with `Q₁ ≤ |Fq|`, there exist distinct nonzero `β : Fin V → Fq`,
    MDS blocks `G : Fin U → Matrix (Fin m) (Fin (L + s)) Fq`, and a compression matrix
    `Ψ : Matrix (Fin (U * b + s)) (Fin T) Fq` satisfying:
    1. Every `U₀`-subset `D ⊆ Fin U` stacks `G_u` (`u ∈ D`) to an invertible `(U₀ * m) × (L + s)` matrix.
    2. Writing `Q_i(E, R) = A_i E + B_i R` for the polynomial evaluation at user `i = (u, v)`,
       for every `Tset ⊆ User U V` with `|Tset| ≤ T`, setting
       `d_T = ∑ u : Fin U, min (Tset.filter (·.1 = u)).card V₀`:
       - `finrank (range B_{Tset}) = d_T`, and
       - `LinearMap.range A_{Tset} ≤ LinearMap.range B_{Tset}` (so `Q_{Tset}(E, R) ⊥ E`!). -/
structure Layer1Encoder (U U₀ V V₀ T b : ℕ) (Fq : Type*) [Field Fq] where
  β : Fin V → Fq
  hβ_inj : Function.Injective β
  hβ_nz : ∀ v : Fin V, β v ≠ 0
  G : Fin U → Matrix (Fin (mVertex V₀ b)) (Fin (LVertex U₀ V₀ T b + sVertex V₀ T b)) Fq
  Ψ : Matrix (Fin (U * b + sVertex V₀ T b)) (Fin T) Fq
  hMDS : ∀ (D : Finset (Fin U)) (hD : D.card = U₀),
    let eD : Fin U₀ ≃ D := (Finset.equivFinOfCardEq hD).symm
    let eRow : Fin (U₀ * mVertex V₀ b) ≃ Fin U₀ × Fin (mVertex V₀ b) := finProdFinEquiv.symm
    let M_D : Matrix (Fin (U₀ * mVertex V₀ b)) (Fin (LVertex U₀ V₀ T b + sVertex V₀ T b)) Fq :=
      fun r k => G (eD (eRow r).1).1 (eRow r).2 k
    Module.finrank Fq (LinearMap.range M_D.mulVecLin) = U₀ * mVertex V₀ b
  /-- Evaluation matrix `A` on the secret `E ∈ Fq^L` and `B` on the compressed noise `R ∈ Fq^T`. -/
  hPriv : ∀ (Tset : Finset (User U V)), Tset.card ≤ T →
    let L := LVertex U₀ V₀ T b
    let m := mVertex V₀ b
    let s := sVertex V₀ T b
    let evalA : (Fin L → Fq) →ₗ[Fq] (Tset → Fq) :=
      { toFun := fun E i =>
          ∑ t : Fin m, (β i.1.2) ^ (b + t.1) *
            ∑ l : Fin L, G i.1.1 t ⟨l.1, by omega⟩ * E l
        map_add' := fun _ _ => by funext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c _ => by funext i; simp [Finset.mul_sum, mul_left_comm] }
    let evalB : (Fin T → Fq) →ₗ[Fq] (Tset → Fq) :=
      { toFun := fun R i =>
          let u := i.1.1
          let v := i.1.2
          let noise := Ψ.mulVec R
          (∑ j : Fin b, (β v) ^ j.1 * noise ⟨u.1 * b + j.1, by
            have := u.2; have := j.2; nlinarith⟩) +
          (∑ t : Fin m, (β v) ^ (b + t.1) *
            ∑ k : Fin s, G u t ⟨L + k.1, by omega⟩ * noise ⟨U * b + k.1, by omega⟩)
        map_add' := fun R₁ R₂ => by
          funext i
          simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun c R => by
          funext i
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun _ _ => by ring
          · refine Finset.sum_congr rfl fun _ _ => by refine Finset.sum_congr rfl fun _ _ => by ring }
    Module.finrank Fq (LinearMap.range evalB) =
      ∑ u : Fin U, min (Tset.filter (fun i => i.1 = u)).card V₀ ∧
    LinearMap.range evalA ≤ LinearMap.range evalB

/-- Determinant of a block-diagonal matrix indexed by `(u : Fin U) × Fin (c u)` equals
    the product of the determinants of its diagonal blocks. -/
lemma det_block_diag_sigma {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {U : ℕ} (c : Fin U → ℕ)
    (M : Matrix ((u : Fin U) × Fin (c u)) ((u : Fin U) × Fin (c u)) Fq)
    (hblock : ∀ p q, p.1 ≠ q.1 → M p q = 0)
    (hdiag : ∀ u : Fin U, (Matrix.of fun i j : Fin (c u) => M ⟨u, i⟩ ⟨u, j⟩).det ≠ 0) :
    M.det ≠ 0 := by
  -- Show M.mulVecLin is injective, hence M.det ≠ 0:
  rw [← isUnit_iff_ne_zero]
  -- Actually simpler: prove M.mulVec x = 0 → x = 0, then Matrix.det_ne_zero_of_left_inverse / LinearMap.ker_eq_bot!
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    funext ⟨u, i⟩
    have hM_u : (Matrix.of fun a b : Fin (c u) => M ⟨u, a⟩ ⟨u, b⟩).mulVec (fun b => x ⟨u, b⟩) = 0 := by
      ext a
      have ha := congr_fun hx ⟨u, a⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at ha ⊢
      rw [← ha, Fintype.sum_sigma]
      symm
      rw [Finset.sum_eq_single u]
      · simp only [Matrix.of_apply]
      · intro u' _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [hblock ⟨u, a⟩ ⟨u', b⟩ hne.symm, zero_mul]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hunit : IsUnit (Matrix.of fun a b : Fin (c u) => M ⟨u, a⟩ ⟨u, b⟩).det :=
      isUnit_iff_ne_zero.mpr (hdiag u)
    have hx0 : (fun b => x ⟨u, b⟩) = 0 := by
      have := congrArg (Matrix.mulVec (Matrix.of fun a b : Fin (c u) => M ⟨u, a⟩ ⟨u, b⟩)⁻¹) hM_u
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    exact congr_fun hx0 i
  have hbi : Function.Bijective M.mulVecLin :=
    (LinearMap.injective_iff_surjective.mp hinj) |> fun hs => ⟨hinj, hs⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin (LinearMap.ker_eq_bot.mpr hinj)
  have hmul : (LinearMap.toMatrix' g) * M = 1 := by
    have h1 : LinearMap.toMatrix' g * LinearMap.toMatrix' M.mulVecLin = 1 := by
      rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
    have hM : LinearMap.toMatrix' M.mulVecLin = M := by
      ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [hM] at h1
  have hdet_mul : (LinearMap.toMatrix' g).det * M.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdet_mul]; exact one_ne_zero))

set_option maxHeartbeats 800000 in
/-- Existence of a Layer 1 compressed `T`-noise encoder over every sufficiently large finite field `Fq`. -/
theorem exists_layer1_encoder {U U₀ V V₀ T b : ℕ} (hadm : Admissible U U₀ V V₀ T)
    (hb : b = 0 ∨ b = rParam V₀ T) :
    ∃ Q₁ : ℕ, ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq],
      Q₁ ≤ Fintype.card Fq → Nonempty (Layer1Encoder U U₀ V V₀ T b Fq) := by
  classical
  have hfacts := admissible_facts hadm
  obtain ⟨ha, hr, hdiv, hh, hhU, hL0, hLr, hLr_pos, hLr_le⟩ := hfacts
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  set m := mVertex V₀ b
  set s := sVertex V₀ T b
  set L := LVertex U₀ V₀ T b
  have hb_le : b ≤ V₀ := by rcases hb with rfl | rfl <;> omega
  have hbm : b + m = V₀ := by unfold m mVertex; omega
  have hLpos : 1 ≤ L := by
    rcases hb with rfl | rfl
    · dsimp [L]; omega
    · exact hLr_pos
  have hLs : L + s = U₀ * m := by
    rcases hb with rfl | rfl
    · dsimp [L, s, m]; unfold LVertex sVertex mVertex kParam at *; omega
    · dsimp [L, s, m]; unfold LVertex sVertex mVertex hParam at *; omega
  -- Explicit field-size threshold Q₁ depending ONLY on U, U₀, V, V₀, T, b:
  let ι_D := {D : Finset (Fin U) // D.card = U₀}
  let ι_T := {Tset : Finset (User U V) // Tset.card ≤ T}
  let Q_G : ℕ := Fintype.card ι_D * (L + s) + Fintype.card ι_T * T + 1
  let Q_Psi : ℕ := Fintype.card ι_T * T + 1
  refine ⟨max (V + 1) (max Q_G Q_Psi), fun Fq _ _ _ hq => ?_⟩
  have hqV : V + 1 ≤ Fintype.card Fq := le_trans (le_max_left _ _) hq
  have hqG : Q_G ≤ Fintype.card Fq := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hqPsi : Q_Psi ≤ Fintype.card Fq := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  obtain ⟨β, hβ_inj, hβ_nz⟩ := exists_distinct_nonzero (Fq := Fq) hqV
  -- For each Tset ∈ ι_T and each u : Fin U, choose a canonical subset S_u of size min c_u V₀:
  let cU : ι_T → Fin U → ℕ := fun t u => min (t.1.filter (fun i => i.1 = u)).card V₀
  have hSu_ex : ∀ (t : ι_T) (u : Fin U),
      ∃ S : Finset (Fin V), S ⊆ (t.1.filter (fun i => i.1 = u)).image Prod.snd ∧ S.card = cU t u := by
    intro t u
    have hcard_img : ((t.1.filter (fun i => i.1 = u)).image Prod.snd).card =
        (t.1.filter (fun i => i.1 = u)).card := by
      rw [Finset.card_image_of_injOn]
      intro i hi j hj hij
      exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij
    exact Finset.exists_subset_card_eq (by rw [hcard_img]; exact min_le_left _ _)
  let S_u : ι_T → Fin U → Finset (Fin V) := fun t u => Classical.choose (hSu_ex t u)
  have hSu_sub : ∀ t u, S_u t u ⊆ (t.1.filter (fun i => i.1 = u)).image Prod.snd :=
    fun t u => (Classical.choose_spec (hSu_ex t u)).1
  have hSu_card : ∀ t u, (S_u t u).card = cU t u :=
    fun t u => (Classical.choose_spec (hSu_ex t u)).2
  let dT : ι_T → ℕ := fun t => ∑ u : Fin U, cU t u
  have hdT_le : ∀ t : ι_T, dT t ≤ T := fun t => by
    calc dT t = ∑ u : Fin U, min (t.1.filter (fun i => i.1 = u)).card V₀ := rfl
      _ ≤ ∑ u : Fin U, (t.1.filter (fun i => i.1 = u)).card := Finset.sum_le_sum fun u _ => min_le_left _ _
      _ = t.1.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp
        · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ T := t.2
  -- Canonical equivalences Fin (cU t u) ≃ S_u t u and Fin (dT t) ≃ (u : Fin U) × Fin (cU t u):
  let eU : ∀ t u, Fin (cU t u) ≃ S_u t u := fun t u => (Finset.equivFinOfCardEq (hSu_card t u)).symm
  let eRows : ∀ t : ι_T, Fin (dT t) ≃ (u : Fin U) × Fin (cU t u) := fun t =>
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, dT])).symm
  -- Step 1A: Choose G : Fin U → Matrix (Fin m) (Fin (L + s)) Fq via Schwartz–Zippel!
  let N_G := U * m * (L + s)
  let eG : (Fin U × Fin m) × Fin (L + s) ≃ Fin N_G :=
    ((finProdFinEquiv (m := U) (n := m)).prodCongr (Equiv.refl (Fin (L + s)))).trans
      (finProdFinEquiv (m := U * m) (n := L + s))
  -- Actually simpler: index G variables via `eG : (Fin U × Fin m) × Fin (L + s) ≃ Fin N_G`!
  let idxG : Fin U → Fin m → Fin (L + s) → Fin N_G := fun u t k => eG ((u, t), k)
  have hidxG_inj : ∀ u₁ t₁ k₁ u₂ t₂ k₂, idxG u₁ t₁ k₁ = idxG u₂ t₂ k₂ → u₁ = u₂ ∧ t₁ = t₂ ∧ k₁ = k₂ := by
    intro u₁ t₁ k₁ u₂ t₂ k₂ h
    have := eG.injective h
    exact ⟨(Prod.mk.inj (Prod.mk.inj this).1).1, (Prod.mk.inj (Prod.mk.inj this).1).2, (Prod.mk.inj this).2⟩
  -- Build the family of polynomial matrices indexed by ι_D ⊕ ι_T:
  let rFam : ι_D ⊕ ι_T → ℕ := Sum.elim (fun _ => L + s) dT
  let cFam : ι_D ⊕ ι_T → ℕ := Sum.elim (fun _ => L + s) (fun _ => U * b + s)
  let MFam : ∀ idx : ι_D ⊕ ι_T, Matrix (Fin (rFam idx)) (Fin (cFam idx)) (MvPolynomial (Fin N_G) Fq) :=
    fun idx => match idx with
    | Sum.inl D =>
      let eD : Fin U₀ ≃ D.1 := (Finset.equivFinOfCardEq D.2).symm
      let eRow : Fin (L + s) ≃ Fin U₀ × Fin m := (finCongr hLs).trans finProdFinEquiv.symm
      fun r k => MvPolynomial.X (idxG (eD (eRow r).1).1 (eRow r).2 k)
    | Sum.inr t =>
      fun row col =>
        let p := eRows t row
        let u := p.1
        let v := (eU t u p.2).1
        if hcol : col.1 < U * b then
          if col.1 / b = u.1 then MvPolynomial.C ((β v) ^ (col.1 % b)) else 0
        else
          ∑ t' : Fin m, MvPolynomial.C ((β v) ^ (b + t'.1)) *
            MvPolynomial.X (idxG u t' ⟨L + (col.1 - U * b), by have hcol2 : col.1 < U * b + s := col.2; omega⟩)
  have hMFam_deg : ∀ idx i j, (MFam idx i j).totalDegree ≤ 1 := by
    intro idx i j
    cases idx with
    | inl D => dsimp only [MFam]; rw [MvPolynomial.totalDegree_X]
    | inr t =>
      dsimp only [MFam]
      split_ifs
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
      · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
      · refine le_trans (mvpoly_totalDegree_finset_sum _ _) (Finset.sup_le fun t' _ => ?_)
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
  -- Column selections for each idx ∈ ι_D ⊕ ι_T:
  let offset : ι_T → Fin U → ℕ := fun t u =>
    ∑ u' ∈ Finset.univ.filter (fun u' : Fin U => u'.1 < u.1), (cU t u' - b)
  have hoff_bound : ∀ (t : ι_T) (u : Fin U), offset t u + (cU t u - b) ≤ s := by
    intro t u
    have hsub : insert u (Finset.univ.filter fun u' : Fin U => u'.1 < u.1) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : u ∉ Finset.univ.filter (fun u' : Fin U => u'.1 < u.1) := by simp
    calc offset t u + (cU t u - b)
        = ∑ u' ∈ insert u (Finset.univ.filter fun u' : Fin U => u'.1 < u.1), (cU t u' - b) := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ u' : Fin U, (cU t u' - b) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ s := sum_min_sub_le_sVertex hadm hb t.1 t.2
  let colsFam : ∀ idx : ι_D ⊕ ι_T, Fin (rFam idx) → Fin (cFam idx) := fun idx =>
    match idx with
    | Sum.inl _ => id
    | Sum.inr t => fun row =>
      let p := eRows t row
      let u := p.1
      let j := p.2
      if hj : j.1 < b then
        ⟨u.1 * b + j.1, by change u.1 * b + j.1 < U * b + s; have := u.2; nlinarith⟩
      else
        ⟨U * b + offset t u + (j.1 - b), by
          change U * b + offset t u + (j.1 - b) < U * b + s
          have := hoff_bound t u; have hj2 : j.1 < cU t u := j.2; omega⟩
  have hwitFam : ∀ idx : ι_D ⊕ ι_T, ∃ x : Fin N_G → Fq,
      (((MFam idx).submatrix id (colsFam idx)).map (MvPolynomial.eval x)).det ≠ 0 := by
    intro idx
    cases idx with
    | inl D =>
      let eD : Fin U₀ ≃ D.1 := (Finset.equivFinOfCardEq D.2).symm
      let eRow : Fin (L + s) ≃ Fin U₀ × Fin m := (finCongr hLs).trans finProdFinEquiv.symm
      -- Witness x making M_D evaluate to 1:
      let x : Fin N_G → Fq := fun v =>
        let ((u, t'), k) := eG.symm v
        if hu : u ∈ D.1 then
          if eRow.symm (eD.symm ⟨u, hu⟩, t') = k then 1 else 0
        else 0
      refine ⟨x, ?_⟩
      have h1 : (((MFam (Sum.inl D)).submatrix id (colsFam (Sum.inl D))).map (MvPolynomial.eval x)) = 1 := by
        ext r k
        rw [Matrix.map_apply, Matrix.submatrix_apply]
        dsimp only [id_eq, MFam, colsFam, idxG]
        rw [MvPolynomial.eval_X]
        dsimp only [x]
        rw [Equiv.symm_apply_apply]
        have huD : (eD (eRow r).1).1 ∈ D.1 := (eD (eRow r).1).2
        rw [dite_eq_left huD]
        have hmk : (eD.symm ⟨(eD (eRow r).1).1, huD⟩, (eRow r).2) = eRow r := by
          ext <;> simp
        rw [hmk, Equiv.symm_apply_apply eRow r, Matrix.one_apply]; rfl
      rw [h1, Matrix.det_one]; exact one_ne_zero
    | inr t =>
      -- Witness x: G u t' (L + k) = 1 iff k = offset t u + t' and t' < cU t u - b!
      let x : Fin N_G → Fq := fun v =>
        let ((u, t'), k) := eG.symm v
        if L ≤ k.1 ∧ k.1 - L = offset t u + t'.1 ∧ t'.1 < cU t u - b then 1 else 0
      refine ⟨x, ?_⟩
      -- Reindex by eRows t to apply det_block_diag_sigma:
      let M_eval := (((MFam (Sum.inr t)).submatrix id (colsFam (Sum.inr t))).map (MvPolynomial.eval x))
      let M_sig : Matrix ((u : Fin U) × Fin (cU t u)) ((u : Fin U) × Fin (cU t u)) Fq :=
        M_eval.submatrix (eRows t).symm (eRows t).symm
      have hdet_eq : M_eval.det = M_sig.det := by
        have h := Matrix.det_reindex_self (eRows t) M_eval
        exact h.symm
      rw [hdet_eq]
      -- Compute M_sig ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ explicitly:
      have hM_sig : ∀ u₁ i₁ u₂ i₂,
          M_sig ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ = if u₁ = u₂ then (β (eU t u₁ i₁).1) ^ i₂.1 else 0 := by
        intro u₁ i₁ u₂ i₂
        change MvPolynomial.eval x (MFam (Sum.inr t) ((eRows t).symm ⟨u₁, i₁⟩)
            (colsFam (Sum.inr t) ((eRows t).symm ⟨u₂, i₂⟩))) = _
        have hcol_eq : colsFam (Sum.inr t) ((eRows t).symm ⟨u₂, i₂⟩) =
            if hj : i₂.1 < b then
              (⟨u₂.1 * b + i₂.1, by change u₂.1 * b + i₂.1 < U * b + s; have := u₂.2; nlinarith⟩ : Fin (cFam (Sum.inr t)))
            else
              ⟨U * b + offset t u₂ + (i₂.1 - b), by
                change U * b + offset t u₂ + (i₂.1 - b) < U * b + s
                have := hoff_bound t u₂; have := i₂.2; omega⟩ := by
          apply Fin.ext; dsimp only [colsFam]
          have heq : (eRows t) ((eRows t).symm ⟨u₂, i₂⟩) = ⟨u₂, i₂⟩ := Equiv.apply_symm_apply _ _
          by_cases hj : i₂.1 < b
          · have hj' : ((eRows t) ((eRows t).symm ⟨u₂, i₂⟩)).2.1 < b := by rw [heq]; exact hj
            rw [dite_eq_left hj', dite_eq_left hj]; dsimp only; rw [heq]
          · have hj' : ¬ ((eRows t) ((eRows t).symm ⟨u₂, i₂⟩)).2.1 < b := by rw [heq]; exact hj
            rw [dite_eq_right hj', dite_eq_right hj]; dsimp only; rw [heq]
        rw [hcol_eq]
        dsimp only [MFam]
        generalize hp1 : eRows t ((eRows t).symm ⟨u₁, i₁⟩) = p₁
        rw [Equiv.apply_symm_apply] at hp1; subst hp1
        by_cases hj : i₂.1 < b
        · simp only [hj, ↓reduceDIte]
          have hltUb : u₂.1 * b + i₂.1 < U * b := by have := u₂.2; nlinarith
          have hbpos : 0 < b := by omega
          have hdiv_eq : (u₂.1 * b + i₂.1) / b = u₂.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hj, zero_add]
          have hmod_eq : (u₂.1 * b + i₂.1) % b = i₂.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
          simp only [hltUb, ↓reduceDIte, hdiv_eq, hmod_eq]
          by_cases hu : u₁ = u₂
          · subst hu; simp
          · have hne : u₂.1 ≠ u₁.1 := fun h => hu (Fin.ext h.symm)
            simp [hne, hu]
        · simp only [hj, ↓reduceDIte]
          have hgeUb : ¬ (U * b + offset t u₂ + (i₂.1 - b) < U * b) := by omega
          simp only [hgeUb, ↓reduceDIte, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            x, idxG, Equiv.symm_apply_apply]
          have hsubUb : U * b + offset t u₂ + (i₂.1 - b) - U * b = offset t u₂ + (i₂.1 - b) := by omega
          have hsubL : L + (offset t u₂ + (i₂.1 - b)) - L = offset t u₂ + (i₂.1 - b) := by omega
          by_cases hu : u₁ = u₂
          · subst hu
            simp only [↓reduceIte, hsubUb]
            have hlt_m : i₂.1 - b < m := by
              have hi2 : i₂.1 < cU t u₁ := i₂.2
              have hc_le : cU t u₁ ≤ V₀ := min_le_right _ _
              omega
            rw [Finset.sum_eq_single ⟨i₂.1 - b, hlt_m⟩]
            · have hcond : L ≤ L + (offset t u₁ + (i₂.1 - b)) ∧
                  L + (offset t u₁ + (i₂.1 - b)) - L = offset t u₁ + (i₂.1 - b) ∧
                  i₂.1 - b < cU t u₁ - b := ⟨by omega, by omega, by have := i₂.2; omega⟩
              simp only [hcond, and_self, ↓reduceIte, mul_one]
              congr 1; omega
            · intro t' _ hne
              have hne_val : t'.1 ≠ i₂.1 - b := fun h => hne (Fin.ext h)
              have hnot : ¬ (L ≤ L + (offset t u₁ + (i₂.1 - b)) ∧
                  L + (offset t u₁ + (i₂.1 - b)) - L = offset t u₁ + t'.1 ∧ t'.1 < cU t u₁ - b) := by omega
              rw [ite_eq_right hnot, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [hu, ↓reduceIte, hsubUb]
            refine Finset.sum_eq_zero fun t' _ => ?_
            -- Disjoint offset intervals for u₁ ≠ u₂!
            have hdisj : ¬ (offset t u₂ + (i₂.1 - b) = offset t u₁ + t'.1 ∧ t'.1 < cU t u₁ - b) := by
              rintro ⟨heq, ht'⟩
              have hi2_lt : i₂.1 - b < cU t u₂ - b := by have := i₂.2; omega
              have hord : u₁.1 < u₂.1 ∨ u₂.1 < u₁.1 := by
                rcases lt_trichotomy u₁.1 u₂.1 with h1 | h2 | h3
                · exact Or.inl h1
                · exact absurd (Fin.ext h2) hu
                · exact Or.inr h3
              rcases hord with h12 | h21
              · have hsub : insert u₁ (Finset.univ.filter fun u' : Fin U => u'.1 < u₁.1) ⊆
                    Finset.univ.filter fun u' : Fin U => u'.1 < u₂.1 := by
                  intro u' hu'
                  rcases Finset.mem_insert.mp hu' with rfl | hlt
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hlt).2 h12⟩
                have hnot : u₁ ∉ Finset.univ.filter (fun u' : Fin U => u'.1 < u₁.1) := by simp
                have hle : offset t u₁ + (cU t u₁ - b) ≤ offset t u₂ := by
                  calc offset t u₁ + (cU t u₁ - b)
                      = ∑ u' ∈ insert u₁ (Finset.univ.filter fun u' : Fin U => u'.1 < u₁.1), (cU t u' - b) := by
                        rw [Finset.sum_insert hnot, add_comm]
                    _ ≤ offset t u₂ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
                omega
              · have hsub : insert u₂ (Finset.univ.filter fun u' : Fin U => u'.1 < u₂.1) ⊆
                    Finset.univ.filter fun u' : Fin U => u'.1 < u₁.1 := by
                  intro u' hu'
                  rcases Finset.mem_insert.mp hu' with rfl | hlt
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hlt).2 h21⟩
                have hnot : u₂ ∉ Finset.univ.filter (fun u' : Fin U => u'.1 < u₂.1) := by simp
                have hle : offset t u₂ + (cU t u₂ - b) ≤ offset t u₁ := by
                  calc offset t u₂ + (cU t u₂ - b)
                      = ∑ u' ∈ insert u₂ (Finset.univ.filter fun u' : Fin U => u'.1 < u₂.1), (cU t u' - b) := by
                        rw [Finset.sum_insert hnot, add_comm]
                    _ ≤ offset t u₁ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
                omega
            have hnot : ¬ (L ≤ L + (offset t u₂ + (i₂.1 - b)) ∧
                L + (offset t u₂ + (i₂.1 - b)) - L = offset t u₁ + t'.1 ∧ t'.1 < cU t u₁ - b) := by
              rintro ⟨_, h1, h2⟩; exact hdisj ⟨by omega, h2⟩
            rw [ite_eq_right hnot, mul_zero]
      refine det_block_diag_sigma (cU t) M_sig (fun p q hne => ?_) (fun u => ?_)
      · rw [hM_sig, ite_eq_right hne]
      · have heq : (Matrix.of fun i j : Fin (cU t u) => M_sig ⟨u, i⟩ ⟨u, j⟩) =
            Matrix.vandermonde (fun i : Fin (cU t u) => β (eU t u i).1) := by
          ext i j; simp [hM_sig, Matrix.vandermonde_apply]
        rw [heq]
        exact vandermonde_det_ne_zero (fun i₁ i₂ h => (eU t u).injective (Subtype.ext (hβ_inj h)))
  have hsum_rFam : ∑ idx : ι_D ⊕ ι_T, rFam idx < Fintype.card Fq := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ _D : ι_D, rFam (Sum.inl _D) = Fintype.card ι_D * (L + s) := by
      simp [rFam]
    have h2 : ∑ t : ι_T, rFam (Sum.inr t) ≤ Fintype.card ι_T * T := by
      calc ∑ t : ι_T, dT t ≤ ∑ _t : ι_T, T := Finset.sum_le_sum fun t _ => hdT_le t
        _ = Fintype.card ι_T * T := by simp
    omega
  obtain ⟨xG, hxG⟩ := exists_simultaneous_full_row_rank rFam cFam MFam hMFam_deg colsFam hwitFam hsum_rFam
  -- Extract G : Fin U → Matrix (Fin m) (Fin (L + s)) Fq from xG:
  let G : Fin U → Matrix (Fin m) (Fin (L + s)) Fq := fun u t' k => xG (idxG u t' k)
  -- Step 1B: Choose Ψ : Matrix (Fin (U * b + s)) (Fin T) Fq via Schwartz–Zippel!
  let M_noise : ∀ t : ι_T, Matrix (Fin (dT t)) (Fin (U * b + s)) Fq :=
    fun t i j => MvPolynomial.eval xG (MFam (Sum.inr t) i j)
  have hMnoise_rank : ∀ t : ι_T, Module.finrank Fq (LinearMap.range (M_noise t).mulVecLin) = dT t :=
    fun t => finrank_mulVecLin_eq_of_submatrix_det_ne_zero (M_noise t) (colsFam (Sum.inr t)) (hxG (Sum.inr t))
  let N_Psi := (U * b + s) * T
  let ePsi : Fin (U * b + s) × Fin T ≃ Fin N_Psi := finProdFinEquiv
  let MPsi : ∀ t : ι_T, Matrix (Fin (dT t)) (Fin T) (MvPolynomial (Fin N_Psi) Fq) := fun t row col =>
    ∑ k : Fin (U * b + s), MvPolynomial.C (M_noise t row k) * MvPolynomial.X (ePsi (k, col))
  have hMPsi_deg : ∀ t i j, (MPsi t i j).totalDegree ≤ 1 := fun t i j => by
    refine le_trans (mvpoly_totalDegree_finset_sum _ _) (Finset.sup_le fun k _ => ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
  let colsPsi : ∀ t : ι_T, Fin (dT t) → Fin T := fun t => Fin.castLE (hdT_le t)
  have hwitPsi : ∀ t : ι_T, ∃ x : Fin N_Psi → Fq,
      (((MPsi t).submatrix id (colsPsi t)).map (MvPolynomial.eval x)).det ≠ 0 := by
    intro t
    have hsurj : Function.Surjective (M_noise t).mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [hMnoise_rank t, Module.finrank_fin_fun]
    obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (M_noise t).mulVecLin
      (LinearMap.range_eq_top.mpr hsurj)
    let x : Fin N_Psi → Fq := fun v =>
      let (k, j) := ePsi.symm v
      if hj : j.1 < dT t then g (Pi.single ⟨j.1, hj⟩ 1) k else 0
    refine ⟨x, ?_⟩
    have h1 : (((MPsi t).submatrix id (colsPsi t)).map (MvPolynomial.eval x)) = 1 := by
      ext i j
      rw [Matrix.map_apply, Matrix.submatrix_apply]
      dsimp only [id_eq, MPsi, colsPsi]
      rw [map_sum]
      have hterm : ∀ k : Fin (U * b + s),
          MvPolynomial.eval x (MvPolynomial.C (M_noise t i k) * MvPolynomial.X (ePsi (k, Fin.castLE (hdT_le t) j))) =
          M_noise t i k * g (Pi.single j 1) k := fun k => by
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        dsimp only [x]
        rw [Equiv.symm_apply_apply]
        simp only [Fin.coe_castLE, j.2, ↓reduceDIte, Fin.eta]
      simp_rw [hterm]
      have hmul := congr_fun (LinearMap.congr_fun hg (Pi.single j 1)) i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        LinearMap.id_apply, Pi.single_apply, Matrix.one_apply] at hmul ⊢
      simpa [eq_comm] using hmul
    rw [h1, Matrix.det_one]; exact one_ne_zero
  have hsum_dT : ∑ t : ι_T, dT t < Fintype.card Fq := by
    have h2 : ∑ t : ι_T, dT t ≤ Fintype.card ι_T * T := by
      calc ∑ t : ι_T, dT t ≤ ∑ _t : ι_T, T := Finset.sum_le_sum fun t _ => hdT_le t
        _ = Fintype.card ι_T * T := by simp
    omega
  obtain ⟨xPsi, hxPsi⟩ := exists_simultaneous_full_row_rank dT (fun _ => T) MPsi hMPsi_deg colsPsi hwitPsi hsum_dT
  let Ψ : Matrix (Fin (U * b + s)) (Fin T) Fq := fun k j => xPsi (ePsi (k, j))
  -- Assemble the Layer1Encoder!
  refine ⟨⟨β, hβ_inj, hβ_nz, G, Ψ, ?_, ?_⟩⟩
  · -- hMDS:
    intro D hD
    have hdet := hxG (Sum.inl ⟨D, hD⟩)
    let eD : Fin U₀ ≃ D := (Finset.equivFinOfCardEq hD).symm
    let eRow : Fin (U₀ * m) ≃ Fin U₀ × Fin m := finProdFinEquiv.symm
    let M_D : Matrix (Fin (U₀ * m)) (Fin (L + s)) Fq := fun r k => G (eD (eRow r).1).1 (eRow r).2 k
    have hM_eq : M_D.submatrix (finCongr hLs) id =
        (((MFam (Sum.inl ⟨D, hD⟩)).submatrix id (colsFam (Sum.inl ⟨D, hD⟩))).map (MvPolynomial.eval xG)) := by
      ext r k
      change M_D (finCongr hLs r) k = MvPolynomial.eval xG (MFam (Sum.inl ⟨D, hD⟩) r k)
      dsimp only [M_D, MFam, G, eD, eRow, idxG]
      rw [MvPolynomial.eval_X]; rfl
    have hrank_sub : Module.finrank Fq (LinearMap.range (M_D.submatrix (finCongr hLs) id).mulVecLin) = L + s := by
      have hdet' : ((M_D.submatrix (finCongr hLs) id).submatrix id id).det ≠ 0 := by
        rw [Matrix.submatrix_id_id, hM_eq]; exact hdet
      exact finrank_mulVecLin_eq_of_submatrix_det_ne_zero _ id hdet'
    let eV : (Fin (U₀ * m) → Fq) ≃ₗ[Fq] (Fin (L + s) → Fq) :=
      LinearEquiv.funCongrLeft Fq Fq (finCongr hLs)
    have hrange_eq : LinearMap.range (M_D.submatrix (finCongr hLs) id).mulVecLin =
        (LinearMap.range M_D.mulVecLin).map eV.toLinearMap := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_map, eV, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨v, hv⟩; refine ⟨M_D.mulVec v, ⟨v, rfl⟩, ?_⟩
        rw [← hv]; ext r; rfl
      · rintro ⟨_, ⟨v, rfl⟩, hy⟩; refine ⟨v, ?_⟩
        rw [← hy]; ext r; rfl
    rw [hrange_eq, LinearEquiv.finrank_map_eq] at hrank_sub
    exact hrank_sub.trans hLs
  · -- hPriv:
    intro Tset hT
    let t : ι_T := ⟨Tset, hT⟩
    -- Notice: for every i = (u, v) ∈ Tset, since |S_u t u| = min c_u V₀:
    --   if c_u ≤ V₀ then v ∈ S_u t u directly;
    --   if c_u > V₀ then |S_u t u| = V₀, so every degree-<V₀ polynomial evaluation at β v
    --   is a FIXED linear combination of its evaluations at S_u t u!
    -- Therefore, the restriction map res : (Tset → Fq) →ₗ[Fq] (Fin (dT t) → Fq)
    -- is INJECTIVE on the space of degree-<V₀ polynomial evaluations (which contains BOTH range evalA and range evalB)!
    let evalA : (Fin L → Fq) →ₗ[Fq] (Tset → Fq) :=
      { toFun := fun E i =>
          ∑ t' : Fin m, (β i.1.2) ^ (b + t'.1) * ∑ l : Fin L, G i.1.1 t' ⟨l.1, by omega⟩ * E l
        map_add' := fun _ _ => by funext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c _ => by funext i; simp [Finset.mul_sum, mul_left_comm] }
    let evalB : (Fin T → Fq) →ₗ[Fq] (Tset → Fq) :=
      { toFun := fun R i =>
          let u := i.1.1; let v := i.1.2; let noise := Ψ.mulVec R
          (∑ j : Fin b, (β v) ^ j.1 * noise ⟨u.1 * b + j.1, by have := u.2; have := j.2; nlinarith⟩) +
          (∑ t' : Fin m, (β v) ^ (b + t'.1) * ∑ k : Fin s, G u t' ⟨L + k.1, by omega⟩ * noise ⟨U * b + k.1, by omega⟩)
        map_add' := fun R₁ R₂ => by
          funext i; simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c R => by
          funext i; simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun _ _ => by ring
          · refine Finset.sum_congr rfl fun _ _ => by refine Finset.sum_congr rfl fun _ _ => by ring }
    -- Define the polynomial evaluation map polyEval : (Fin U → Fin V₀ → Fq) →ₗ[Fq] (Tset → Fq):
    let polyEval : (Fin U → Fin V₀ → Fq) →ₗ[Fq] (Tset → Fq) :=
      { toFun := fun P i => ∑ d : Fin V₀, P i.1.1 d * (β i.1.2) ^ d.1
        map_add' := fun _ _ => by funext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c _ => by funext i; simp [Finset.mul_sum, mul_assoc] }
    -- Define restriction res : (Tset → Fq) →ₗ[Fq] (Fin (dT t) → Fq) to the chosen S_u t u points:
    have hmemT : ∀ row : Fin (dT t), ((eRows t row).1, (eU t (eRows t row).1 (eRows t row).2).1) ∈ Tset := by
      intro row
      have hsub := hSu_sub t (eRows t row).1 (eU t (eRows t row).1 (eRows t row).2).2
      rcases Finset.mem_image.mp hsub with ⟨i, hi, hiv⟩
      have hu := (Finset.mem_filter.mp hi).2
      have hiT := (Finset.mem_filter.mp hi).1
      have heq : ((eRows t row).1, (eU t (eRows t row).1 (eRows t row).2).1) = i :=
        Prod.ext hu.symm hiv.symm
      rwa [heq]
    let res : (Tset → Fq) →ₗ[Fq] (Fin (dT t) → Fq) :=
      { toFun := fun f row => f ⟨((eRows t row).1, (eU t (eRows t row).1 (eRows t row).2).1), hmemT row⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Key fact 1: res ∘ evalB = (M_noise t * Ψ).mulVecLin, which is SURJECTIVE onto Fin (dT t) → Fq!
    have hresB_eq : res.comp evalB = ((MPsi t).map (MvPolynomial.eval xPsi)).mulVecLin := by
      apply LinearMap.ext; intro R; funext row
      set u := (eRows t row).1
      set v := (eU t u (eRows t row).2).1
      change (∑ j : Fin b, (β v) ^ j.1 * (Ψ.mulVec R) ⟨u.1 * b + j.1, by have := u.2; have := j.2; nlinarith⟩) +
          (∑ t' : Fin m, (β v) ^ (b + t'.1) * ∑ k : Fin s, G u t' ⟨L + k.1, by omega⟩ * (Ψ.mulVec R) ⟨U * b + k.1, by omega⟩) =
          ∑ j : Fin T, (MvPolynomial.eval xPsi (MPsi t row j)) * R j
      dsimp only [MPsi]
      simp_rw [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      -- Swap sum over k : Fin (U * b + s) and j : Fin T, and expand M_noise t row k:
      have hswap : ∑ j : Fin T, (∑ k : Fin (U * b + s), M_noise t row k * xPsi (ePsi (k, j))) * R j =
          ∑ k : Fin (U * b + s), M_noise t row k * (∑ j : Fin T, xPsi (ePsi (k, j)) * R j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hswap]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (U * b + s) => k.1 < U * b)]
      refine congrArg₂ (· + ·) ?_ ?_
      · -- Low part k < U * b: only k = u.1 * b + j.1 contributes!
        rw [← Finset.sum_subset (show (Finset.univ.filter fun k : Fin (U * b + s) => k.1 < U * b ∧ k.1 / b = u.1) ⊆
            Finset.univ.filter (fun k : Fin (U * b + s) => k.1 < U * b) from
            fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩)]
        · refine Finset.sum_bij (fun (j : Fin b) _ => (⟨u.1 * b + j.1, by have := u.2; have := j.2; nlinarith⟩ : Fin (U * b + s))) ?_ ?_ ?_ ?_
          · intro j _
            have hbpos : 0 < b := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ j))
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by have := u.2; have := j.2; nlinarith, ?_⟩
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt j.2, zero_add]
          · intro j₁ _ j₂ _ h
            have hval : u.1 * b + j₁.1 = u.1 * b + j₂.1 := Fin.mk.inj h
            exact Fin.ext (by omega)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hbpos : 0 < b := by
              by_contra h0; push Not at h0
              have hk1 : k.1 < U * b := hk.1
              nlinarith
            refine ⟨⟨k.1 % b, Nat.mod_lt _ hbpos⟩, Finset.mem_univ _, Fin.ext ?_⟩
            have := Nat.div_add_mod k.1 b
            rw [hk.2, mul_comm] at this; exact this
          · intro j _
            have hbpos : 0 < b := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ j))
            have hlt : u.1 * b + j.1 < U * b := by have := u.2; have := j.2; nlinarith
            have hdiv : (u.1 * b + j.1) / b = u.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt j.2, zero_add]
            have hmod : (u.1 * b + j.1) % b = j.1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
            dsimp only [M_noise, Matrix.map, Matrix.of_apply, MFam]
            rw [dif_pos hlt, if_pos hdiv, hmod, MvPolynomial.eval_C]
            rfl
        · intro k hk hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
          have hne : k.1 / b ≠ u.1 := fun h => hnot ⟨hk, h⟩
          dsimp only [M_noise, Matrix.map, Matrix.of_apply, MFam]
          rw [dif_pos hk, if_neg hne, map_zero, zero_mul]
      · -- High part k ≥ U * b:
        have hLswap : ∑ t' : Fin m, (β v) ^ (b + t'.1) * ∑ k : Fin s, G u t' ⟨L + k.1, by omega⟩ * (Ψ.mulVec R) ⟨U * b + k.1, by omega⟩ =
            ∑ k : Fin s, ∑ t' : Fin m, (β v) ^ (b + t'.1) * (G u t' ⟨L + k.1, by omega⟩ * (Ψ.mulVec R) ⟨U * b + k.1, by omega⟩) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hLswap]
        refine Finset.sum_bij (fun (k : Fin s) _ => (⟨U * b + k.1, by omega⟩ : Fin (U * b + s))) ?_ ?_ ?_ ?_
        · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
        · intro k₁ _ k₂ _ h; exact Fin.ext (by have := Fin.mk.inj h; omega)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
          exact ⟨⟨k.1 - U * b, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro k _
          have hge : ¬ (U * b + k.1 < U * b) := by omega
          dsimp only [M_noise, MFam]
          rw [dite_eq_right hge, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          have hsub : U * b + k.1 - U * b = k.1 := by omega
          simp only [hsub, G, mul_assoc]; rfl
    have hresB_surj : Function.Surjective (res.comp evalB) := by
      rw [hresB_eq]
      have hrank := finrank_mulVecLin_eq_of_submatrix_det_ne_zero
        ((MPsi t).map (MvPolynomial.eval xPsi)) (colsPsi t) (hxPsi t)
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [hrank, Module.finrank_fin_fun]
    -- Key fact 2: BOTH range evalA and range evalB lie inside range polyEval!
    have hA_sub_poly : LinearMap.range evalA ≤ LinearMap.range polyEval := by
      rintro _ ⟨E, rfl⟩
      let P : Fin U → Fin V₀ → Fq := fun u d =>
        if hd : b ≤ d.1 then ∑ l : Fin L, G u ⟨d.1 - b, by omega⟩ ⟨l.1, by omega⟩ * E l else 0
      refine ⟨P, ?_⟩
      ext ⟨⟨u, v⟩, hi⟩
      simp only [polyEval, evalA, LinearMap.coe_mk, AddHom.coe_mk, P]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun d : Fin V₀ => b ≤ d.1))]
      · refine Finset.sum_bij (fun (d : Fin V₀) hd => (⟨d.1 - b, by have := (Finset.mem_filter.mp hd).2; have := d.2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro d₁ hd₁ d₂ hd₂ h
          have h1 := (Finset.mem_filter.mp hd₁).2; have h2 := (Finset.mem_filter.mp hd₂).2
          exact Fin.ext (by have := Fin.mk.inj h; omega)
        · intro t' _
          exact ⟨⟨b + t'.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro d hd
          have hge := (Finset.mem_filter.mp hd).2
          rw [dite_eq_left hge, mul_comm]; congr 2; dsimp only; omega
      · intro d _ hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rw [dite_eq_right hd, zero_mul]
    have hB_sub_poly : LinearMap.range evalB ≤ LinearMap.range polyEval := by
      rintro _ ⟨R, rfl⟩
      let noise := Ψ.mulVec R
      let P : Fin U → Fin V₀ → Fq := fun u d =>
        if hd : d.1 < b then noise ⟨u.1 * b + d.1, by have := u.2; nlinarith⟩
        else ∑ k : Fin s, G u ⟨d.1 - b, by have := d.2; omega⟩ ⟨L + k.1, by omega⟩ * noise ⟨U * b + k.1, by omega⟩
      refine ⟨P, ?_⟩
      ext ⟨⟨u, v⟩, hi⟩
      simp only [polyEval, evalB, LinearMap.coe_mk, AddHom.coe_mk, P]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Fin V₀ => d.1 < b)]
      congr 1
      · refine Finset.sum_bij (fun (d : Fin V₀) hd => (⟨d.1, (Finset.mem_filter.mp hd).2⟩ : Fin b)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro d₁ _ d₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro d hd
          have hlt := (Finset.mem_filter.mp hd).2
          rw [dite_eq_left hlt, mul_comm]
      · refine Finset.sum_bij (fun (d : Fin V₀) hd => (⟨d.1 - b, by
            have := (Finset.mem_filter.mp hd).2; have := d.2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro d₁ hd₁ d₂ hd₂ h
          have h1 := (Finset.mem_filter.mp hd₁).2; have h2 := (Finset.mem_filter.mp hd₂).2
          exact Fin.ext (by have := Fin.mk.inj h; omega)
        · intro t' _
          exact ⟨⟨b + t'.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro d hd
          have hge := (Finset.mem_filter.mp hd).2
          rw [dite_eq_right hge, mul_comm]; congr 2; dsimp only; omega
    -- Key fact 3: res is INJECTIVE on range polyEval!
    have hres_inj_poly : ∀ y ∈ LinearMap.range polyEval, res y = 0 → y = 0 := by
      rintro _ ⟨P, rfl⟩ h0
      ext ⟨⟨u, v⟩, hi⟩
      -- Case 1: c_u ≤ V₀, so S_u t u = (Tset.filter (·.1 = u)).image Prod.snd, hence v ∈ S_u t u!
      -- Case 2: V₀ < c_u, so (S_u t u).card = V₀, and P u vanishes at V₀ distinct points → P u = 0!
      by_cases hle : (Tset.filter (fun i => i.1 = u)).card ≤ V₀
      · have himg_card : ((Tset.filter (fun i => i.1 = u)).image Prod.snd).card = cU t u := by
          rw [Finset.card_image_of_injOn]
          · dsimp only [cU, t]; omega
          · intro i₁ hi₁ i₂ hi₂ h
            exact Prod.ext ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm) h
        have hSu_eq : S_u t u = (Tset.filter (fun i => i.1 = u)).image Prod.snd :=
          Finset.eq_of_subset_of_card_le (hSu_sub t u) (by rw [himg_card, hSu_card])
        have hv_mem : v ∈ S_u t u := by
          rw [hSu_eq]; exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩
        let row : Fin (dT t) := (eRows t).symm ⟨u, (eU t u).symm ⟨v, hv_mem⟩⟩
        have hrow := congr_fun h0 row
        have heq_row : eRows t row = ⟨u, (eU t u).symm ⟨v, hv_mem⟩⟩ := Equiv.apply_symm_apply _ _
        dsimp only [res, polyEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hrow ⊢
        generalize hpr : eRows t row = p at hrow
        rw [heq_row] at hpr; subst hpr
        simpa using hrow
      · have hcV0 : cU t u = V₀ := by dsimp only [cU, t]; omega
        -- On S_u t u (size V₀), the Vandermonde matrix is invertible, so P u = 0!
        let Vm : Matrix (Fin V₀) (Fin V₀) Fq :=
          Matrix.vandermonde (fun j : Fin V₀ => β (eU t u ⟨j.1, by omega⟩).1)
        have hVdet : Vm.det ≠ 0 :=
          vandermonde_det_ne_zero (fun j₁ j₂ h => Fin.ext (by
            have := Fin.mk.inj ((eU t u).injective (Subtype.ext (hβ_inj h))); omega))
        have hVP0 : Vm.mulVec (P u) = 0 := by
          ext j
          let row : Fin (dT t) := (eRows t).symm ⟨u, ⟨j.1, by omega⟩⟩
          have hrow := congr_fun h0 row
          have heq_row : eRows t row = ⟨u, ⟨j.1, by omega⟩⟩ := Equiv.apply_symm_apply _ _
          dsimp only [res, polyEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hrow
          generalize hpr : eRows t row = p at hrow
          rw [heq_row] at hpr; subst hpr
          simp only [Matrix.mulVec, dotProduct, Vm, Matrix.vandermonde_apply, Pi.zero_apply]
          rw [← hrow]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _
        have hPu0 : P u = 0 := by
          have := congrArg (Matrix.mulVec Vm⁻¹) hVP0
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hVdet),
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        simp [polyEval, hPu0]
    -- Combine Key facts 1, 2, 3:
    -- Since range evalB ≤ range polyEval, res is injective on range polyEval, and res ∘ evalB is surjective onto Fin (dT t) → Fq:
    --   1. range evalB = range polyEval (for any y ∈ range polyEval, pick R with res (evalB R) = res y, so y - evalB R ∈ range polyEval ∩ ker res = {0})!
    --   2. Hence range evalA ≤ range polyEval = range evalB!
    --   3. And finrank (range evalB) = finrank (Fin (dT t) → Fq) = dT t!
    have hB_eq_poly : LinearMap.range evalB = LinearMap.range polyEval := by
      refine le_antisymm hB_sub_poly fun y hy => ?_
      obtain ⟨R, hR⟩ := hresB_surj (res y)
      have hdiff_mem : y - evalB R ∈ LinearMap.range polyEval :=
        Submodule.sub_mem _ hy (hB_sub_poly ⟨R, rfl⟩)
      have hdiff_ker : res (y - evalB R) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hR.symm
      have hdiff0 := hres_inj_poly _ hdiff_mem hdiff_ker
      exact ⟨R, (sub_eq_zero.mp hdiff0).symm⟩
    constructor
    · -- finrank (range evalB) = dT t:
      let res_restr : LinearMap.range evalB →ₗ[Fq] (Fin (dT t) → Fq) :=
        res.comp (LinearMap.range evalB).subtype
      have hinj : Function.Injective res_restr := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro ⟨y, hy⟩ h0
        apply Subtype.ext
        exact hres_inj_poly y (hB_sub_poly hy) h0
      have hsurj : Function.Surjective res_restr := fun z => by
        obtain ⟨R, hR⟩ := hresB_surj z
        exact ⟨⟨evalB R, ⟨R, rfl⟩⟩, hR⟩
      have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective res_restr ⟨hinj, hsurj⟩)
      rw [heq, Module.finrank_fin_fun]
    · rw [hB_eq_poly]; exact hA_sub_poly

/-! ## Part 4: Layer 2 Pad-Mixing Basis (`α_i ∈ Fq^p`) -/

/-- A square matrix over a field with injective `mulVec` has nonzero determinant. -/
lemma det_ne_zero_of_mulVec_inj {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Fq)
    (hinj : ∀ v : ι → Fq, M.mulVec v = 0 → v = 0) :
    M.det ≠ 0 := by
  have hinj' : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun v hv => hinj v hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin (LinearMap.ker_eq_bot.mpr hinj')
  have hmul : (LinearMap.toMatrix' g) * M = 1 := by
    have h1 : LinearMap.toMatrix' g * LinearMap.toMatrix' M.mulVecLin = 1 := by
      rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
    have hM : LinearMap.toMatrix' M.mulVecLin = M := by
      ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [hM] at h1
  have hdet_mul : (LinearMap.toMatrix' g).det * M.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact right_ne_zero_of_mul (by rw [hdet_mul]; exact one_ne_zero)

/-- A row-indexed `r × p` matrix has linearly independent rows if it has an invertible `r × r` submatrix. -/
lemma linearIndependent_rows_of_submatrix_det_ne_zero {Fq : Type*} [Field Fq]
    {r p : ℕ} (M : Matrix (Fin r) (Fin p) Fq) (cols : Fin r → Fin p)
    (hdet : (M.submatrix id cols).det ≠ 0) :
    LinearIndependent Fq (fun i : Fin r => M i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Restrict ∑ i, c i • M i = 0 to columns cols j:
  have hvec : (Matrix.transpose (M.submatrix id cols)).mulVec c = 0 := by
    ext j
    have hj := congr_fun hc (cols j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
    simpa [mul_comm] using hj
  have hunit : IsUnit (Matrix.transpose (M.submatrix id cols)).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
  have hc0 : c = 0 := by
    have := congrArg (Matrix.mulVec (Matrix.transpose (M.submatrix id cols))⁻¹) hvec
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  intro i; exact congr_fun hc0 i

/-- **Layer 2 Pad-Mixing Matrix** (`α : User U V → Fin p → Fq`, `p = T + max(U, V + 1)`):
    Satisfies conditions (i) (server pad independence), (ii) (relay pad independence), and
    (iii) `α i 0 ≠ 0` (for `T = 0` individual-key compression). -/
structure Layer2Alpha (U U₀ V V₀ T : ℕ) (Fq : Type*) [Field Fq] where
  α : User U V → Fin (pParam U V T) → Fq
  h_srv : ∀ (Tset : Finset (User U V)), Tset.card ≤ T →
    ∀ (A_u : Fin U → Finset (Fin V)), (∀ u, V₀ ≤ (A_u u).card) →
    let J_nc : Finset (Fin U) := Finset.univ.filter fun u => ¬ (A_u u).image (fun v => (u, v)) ⊆ Tset
    LinearIndependent Fq (Sum.elim (fun i : Tset => α i.1)
      (fun u : J_nc => fun l => ∑ v ∈ A_u u.1, α (u.1, v) l))
  h_rel : ∀ (Tset : Finset (User U V)), Tset.card ≤ T →
    ∀ (u₀ : Fin U) (A_set : Finset (User U V)),
    (∃ i_out ∈ A_set, i_out ∉ Tset ∧ i_out.1 ≠ u₀) →
    LinearIndependent Fq (Option.elim' (fun l => ∑ i ∈ A_set, α i l)
      (fun i : (Tset ∪ cluster u₀ : Finset (User U V)) => α i.1))
  h_nz : ∀ (i : User U V) (hp : 0 < pParam U V T), α i ⟨0, hp⟩ ≠ 0

/-- Existence of a Layer 2 pad-mixing matrix `α` over every sufficiently large finite field `Fq`. -/
theorem exists_layer2_alpha {U U₀ V V₀ T : ℕ} (hadm : Admissible U U₀ V V₀ T) :
    ∃ Q₂ : ℕ, ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq],
      Q₂ ≤ Fintype.card Fq → Nonempty (Layer2Alpha U U₀ V V₀ T Fq) := by
  classical
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  set p := pParam U V T
  have hp_pos : 0 < p := by unfold p pParam; omega
  have hp_TU : T + U ≤ p := by unfold p pParam; omega
  have hp_TV1 : T + V + 1 ≤ p := by unfold p pParam; omega
  let ι_srv := {x : Finset (User U V) × (Fin U → Finset (Fin V)) //
    x.1.card ≤ T ∧ ∀ u, V₀ ≤ (x.2 u).card}
  let ι_rel := {x : Finset (User U V) × Fin U × Finset (User U V) //
    x.1.card ≤ T ∧ ∃ i_out ∈ x.2.2, i_out ∉ x.1 ∧ i_out.1 ≠ x.2.1}
  let ι_all := ι_srv ⊕ (ι_rel ⊕ User U V)
  refine ⟨Fintype.card ι_all * p + 1, fun Fq _ _ _ hq => ?_⟩
  let N_α := (U * V) * p
  let eUser : User U V ≃ Fin (U * V) := finProdFinEquiv
  let eVar : User U V × Fin p ≃ Fin N_α :=
    (eUser.prodCongr (Equiv.refl (Fin p))).trans finProdFinEquiv
  -- Row counts and polynomial matrices for each check in ι_all:
  let J_nc : ι_srv → Finset (Fin U) := fun s =>
    Finset.univ.filter fun u => ¬ (s.1.2 u).image (fun v => (u, v)) ⊆ s.1.1
  let rFam : ι_all → ℕ := fun idx =>
    match idx with
    | Sum.inl s => s.1.1.card + (J_nc s).card
    | Sum.inr (Sum.inl r) => (r.1.1 ∪ cluster r.1.2.1).card + 1
    | Sum.inr (Sum.inr _) => 1
  have hr_le : ∀ idx : ι_all, rFam idx ≤ p := fun idx => by
    rcases idx with s | r | i
    · dsimp [rFam]
      have h1 : s.1.1.card ≤ T := s.2.1
      have h2 : (J_nc s).card ≤ U := le_trans (Finset.card_le_univ _) (by simp)
      omega
    · dsimp [rFam]
      have h1 : r.1.1.card ≤ T := r.2.1
      have h2 : (cluster r.1.2.1 : Finset (User U V)).card = V := by
        unfold cluster
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ, Fintype.card_fin]
      have h3 : (r.1.1 ∪ cluster r.1.2.1).card ≤ r.1.1.card + (cluster r.1.2.1).card := Finset.card_union_le _ _
      omega
    · dsimp [rFam]; omega
  let eSrv : ∀ s : ι_srv, Fin (rFam (Sum.inl s)) ≃ (s.1.1 ⊕ J_nc s) := fun s =>
    (Fintype.equivFinOfCardEq (by simp [rFam])).symm
  let eRel : ∀ r : ι_rel, Fin (rFam (Sum.inr (Sum.inl r))) ≃ Option (r.1.1 ∪ cluster r.1.2.1 : Finset (User U V)) := fun r =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, Fintype.card_coe])).symm
  let MFam : ∀ idx : ι_all, Matrix (Fin (rFam idx)) (Fin p) (MvPolynomial (Fin N_α) Fq) := fun idx =>
    match idx with
    | Sum.inl s => fun row col =>
      match eSrv s row with
      | Sum.inl i => MvPolynomial.X (eVar (i.1, col))
      | Sum.inr u => ∑ v ∈ s.1.2 u.1, MvPolynomial.X (eVar ((u.1, v), col))
    | Sum.inr (Sum.inl r) => fun row col =>
      match eRel r row with
      | none => ∑ i ∈ r.1.2.2, MvPolynomial.X (eVar (i, col))
      | some i => MvPolynomial.X (eVar (i.1, col))
    | Sum.inr (Sum.inr i) => fun _ col => MvPolynomial.X (eVar (i, col))
  have hdeg : ∀ idx i j, (MFam idx i j).totalDegree ≤ 1 := by
    intro idx i j
    rcases idx with s | r | u
    · dsimp only [MFam]; cases eSrv s i with
      | inl _ => rw [MvPolynomial.totalDegree_X]
      | inr _ =>
        exact le_trans (mvpoly_totalDegree_finset_sum _ _) (Finset.sup_le fun _ _ => by rw [MvPolynomial.totalDegree_X])
    · dsimp only [MFam]; cases eRel r i with
      | none =>
        exact le_trans (mvpoly_totalDegree_finset_sum _ _) (Finset.sup_le fun _ _ => by rw [MvPolynomial.totalDegree_X])
      | some _ => rw [MvPolynomial.totalDegree_X]
    · dsimp only [MFam]; rw [MvPolynomial.totalDegree_X]
  let cols : ∀ idx : ι_all, Fin (rFam idx) → Fin p := fun idx => Fin.castLE (hr_le idx)
  have hwit : ∀ idx : ι_all, ∃ x : Fin N_α → Fq,
      (((MFam idx).submatrix id (cols idx)).map (MvPolynomial.eval x)).det ≠ 0 := by
    intro idx
    rcases idx with s | r | i₀
    · -- For each u ∈ J_nc s, pick one user (u, v_u) ∈ A_u u \ Tset:
      have hex_v : ∀ u : J_nc s, ∃ v ∈ s.1.2 u.1, (u.1, v) ∉ s.1.1 := fun u => by
        have hnot := (Finset.mem_filter.mp u.2).2
        rw [Finset.not_subset] at hnot
        rcases hnot with ⟨i, hi_img, hi_notT⟩
        rcases Finset.mem_image.mp hi_img with ⟨v, hv, rfl⟩
        exact ⟨v, hv, hi_notT⟩
      let vPick : J_nc s → Fin V := fun u => Classical.choose (hex_v u)
      have hvPick_mem : ∀ u, vPick u ∈ s.1.2 u.1 := fun u => (Classical.choose_spec (hex_v u)).1
      have hvPick_notT : ∀ u, (u.1, vPick u) ∉ s.1.1 := fun u => (Classical.choose_spec (hex_v u)).2
      -- Assign row (eSrv s).symm (Sum.inl i) to user i ∈ Tset, and (eSrv s).symm (Sum.inr u) to (u, vPick u):
      let x : Fin N_α → Fq := fun var =>
        let (i, col) := eVar.symm var
        if hiT : i ∈ s.1.1 then
          if (cols (Sum.inl s) ((eSrv s).symm (Sum.inl ⟨i, hiT⟩))) = col then 1 else 0
        else if huJ : i.1 ∈ J_nc s then
          if i.2 = vPick ⟨i.1, huJ⟩ ∧ (cols (Sum.inl s) ((eSrv s).symm (Sum.inr ⟨i.1, huJ⟩))) = col then 1 else 0
        else 0
      refine ⟨x, det_ne_zero_of_mulVec_inj _ fun w hw => ?_⟩
      -- Helper: evaluation of a single user variable (i, cols col):
      have hx_eval : ∀ (i : User U V) (col : Fin (rFam (Sum.inl s))),
          x (eVar (i, cols (Sum.inl s) col)) =
          if hiT : i ∈ s.1.1 then
            if (eSrv s).symm (Sum.inl ⟨i, hiT⟩) = col then 1 else 0
          else if huJ : i.1 ∈ J_nc s then
            if i.2 = vPick ⟨i.1, huJ⟩ ∧ (eSrv s).symm (Sum.inr ⟨i.1, huJ⟩) = col then 1 else 0
          else 0 := fun i col => by
        dsimp only [x]; rw [Equiv.symm_apply_apply]
        by_cases hiT : i ∈ s.1.1
        · rw [dite_eq_left hiT, dite_eq_left hiT]
          have hiff : cols (Sum.inl s) ((eSrv s).symm (Sum.inl ⟨i, hiT⟩)) = cols (Sum.inl s) col ↔
              (eSrv s).symm (Sum.inl ⟨i, hiT⟩) = col :=
            ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => congrArg _ h⟩
          simp only [hiff]
        · rw [dite_eq_right hiT, dite_eq_right hiT]
          by_cases huJ : i.1 ∈ J_nc s
          · rw [dite_eq_left huJ, dite_eq_left huJ]
            have hiff : cols (Sum.inl s) ((eSrv s).symm (Sum.inr ⟨i.1, huJ⟩)) = cols (Sum.inl s) col ↔
                (eSrv s).symm (Sum.inr ⟨i.1, huJ⟩) = col :=
              ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => congrArg _ h⟩
            simp only [hiff]
          · rw [dite_eq_right huJ, dite_eq_right huJ]
      -- Step 1: For every i ∈ Tset, w ((eSrv s).symm (Sum.inl i)) = 0!
      have hw_inl : ∀ i : s.1.1, w ((eSrv s).symm (Sum.inl i)) = 0 := fun i => by
        have hrow := congr_fun hw ((eSrv s).symm (Sum.inl i))
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        simp_rw [Matrix.map_apply, Matrix.submatrix_apply] at hrow
        dsimp only [id_eq, MFam] at hrow
        simp_rw [Equiv.apply_symm_apply, MvPolynomial.eval_X] at hrow
        rw [Finset.sum_eq_single ((eSrv s).symm (Sum.inl i))] at hrow
        · rw [hx_eval i.1 _, dite_eq_left i.2, ite_eq_left rfl, one_mul] at hrow; exact hrow
        · intro col _ hne
          rw [hx_eval i.1 col, dite_eq_left i.2, ite_eq_right hne.symm, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      -- Step 2: For every u ∈ J_nc s, w ((eSrv s).symm (Sum.inr u)) = 0!
      have hw_inr : ∀ u : J_nc s, w ((eSrv s).symm (Sum.inr u)) = 0 := fun u => by
        have hrow := congr_fun hw ((eSrv s).symm (Sum.inr u))
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        simp_rw [Matrix.map_apply, Matrix.submatrix_apply] at hrow
        dsimp only [id_eq, MFam] at hrow
        simp_rw [Equiv.apply_symm_apply, map_sum, MvPolynomial.eval_X] at hrow
        -- Swap sums over col and v ∈ s.1.2 u.1:
        have hswap : ∑ col : Fin (rFam (Sum.inl s)),
            (∑ v ∈ s.1.2 u.1, x (eVar ((u.1, v), cols (Sum.inl s) col))) * w col =
            ∑ v ∈ s.1.2 u.1, ∑ col : Fin (rFam (Sum.inl s)),
              x (eVar ((u.1, v), cols (Sum.inl s) col)) * w col := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        rw [hswap] at hrow
        rw [Finset.sum_eq_single (vPick u)] at hrow
        · rw [Finset.sum_eq_single ((eSrv s).symm (Sum.inr u))] at hrow
          · rw [hx_eval _ _, dite_eq_right (hvPick_notT u), dite_eq_left u.2,
              ite_eq_left ⟨rfl, rfl⟩, one_mul] at hrow
            exact hrow
          · intro col _ hne
            rw [hx_eval _ col, dite_eq_right (hvPick_notT u), dite_eq_left u.2,
              ite_eq_right (fun h => hne h.2.symm), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro v _ hne
          refine Finset.sum_eq_zero fun col _ => ?_
          rw [hx_eval (u.1, v) col]
          by_cases hvT : (u.1, v) ∈ s.1.1
          · rw [dite_eq_left hvT]
            by_cases hcol : (eSrv s).symm (Sum.inl ⟨(u.1, v), hvT⟩) = col
            · rw [← hcol, hw_inl ⟨(u.1, v), hvT⟩, mul_zero]
            · rw [ite_eq_right hcol, zero_mul]
          · rw [dite_eq_right hvT, dite_eq_left u.2, ite_eq_right (fun h => hne h.1), zero_mul]
        · intro hmem; exact absurd (hvPick_mem u) hmem
      funext row
      cases hrow : eSrv s row with
      | inl i =>
        have hsym : row = (eSrv s).symm (Sum.inl i) := by rw [← hrow, Equiv.symm_apply_apply]
        rw [hsym]; exact hw_inl i
      | inr u =>
        have hsym : row = (eSrv s).symm (Sum.inr u) := by rw [← hrow, Equiv.symm_apply_apply]
        rw [hsym]; exact hw_inr u
    · -- Relay check r: pick i_out ∈ r.1.2.2 \ (r.1.1 ∪ cluster r.1.2.1)!
      obtain ⟨i_out, hi_A, hi_notT, hi_neU⟩ := r.2.2
      have hi_notU : i_out ∉ r.1.1 ∪ cluster r.1.2.1 := by
        rw [Finset.mem_union]; rintro (h1 | h2)
        · exact hi_notT h1
        · rcases Finset.mem_image.mp h2 with ⟨v, _, heq⟩; exact hi_neU (Prod.mk.inj heq.symm).1
      let S_r : Finset (User U V) := r.1.1 ∪ cluster r.1.2.1
      let x : Fin N_α → Fq := fun var =>
        let (i, col) := eVar.symm var
        if hiS : i ∈ S_r then
          if cols (Sum.inr (Sum.inl r)) ((eRel r).symm (some ⟨i, hiS⟩)) = col then 1 else 0
        else if i = i_out then
          if cols (Sum.inr (Sum.inl r)) ((eRel r).symm none) = col then 1 else 0
        else 0
      refine ⟨x, det_ne_zero_of_mulVec_inj _ fun w hw => ?_⟩
      have hx_eval : ∀ (i : User U V) (col : Fin (rFam (Sum.inr (Sum.inl r)))),
          x (eVar (i, cols (Sum.inr (Sum.inl r)) col)) =
          if hiS : i ∈ S_r then
            if (eRel r).symm (some ⟨i, hiS⟩) = col then 1 else 0
          else if i = i_out then
            if (eRel r).symm none = col then 1 else 0
          else 0 := fun i col => by
        dsimp only [x]; rw [Equiv.symm_apply_apply]
        by_cases hiS : i ∈ S_r
        · rw [dite_eq_left hiS, dite_eq_left hiS]
          have hiff : cols (Sum.inr (Sum.inl r)) ((eRel r).symm (some ⟨i, hiS⟩)) = cols (Sum.inr (Sum.inl r)) col ↔
              (eRel r).symm (some ⟨i, hiS⟩) = col :=
            ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => congrArg _ h⟩
          simp only [hiff]
        · rw [dite_eq_right hiS, dite_eq_right hiS]
          by_cases hio : i = i_out
          · rw [ite_eq_left hio, ite_eq_left hio]
            have hiff : cols (Sum.inr (Sum.inl r)) ((eRel r).symm none) = cols (Sum.inr (Sum.inl r)) col ↔
                (eRel r).symm none = col :=
              ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => congrArg _ h⟩
            simp only [hiff]
          · rw [ite_eq_right hio, ite_eq_right hio]
      have hw_some : ∀ i : S_r, w ((eRel r).symm (some i)) = 0 := fun i => by
        have hrow := congr_fun hw ((eRel r).symm (some i))
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        simp_rw [Matrix.map_apply, Matrix.submatrix_apply] at hrow
        dsimp only [id_eq, MFam] at hrow
        simp_rw [Equiv.apply_symm_apply, MvPolynomial.eval_X] at hrow
        rw [Finset.sum_eq_single ((eRel r).symm (some i))] at hrow
        · rw [hx_eval i.1 _, dite_eq_left i.2, ite_eq_left rfl, one_mul] at hrow; exact hrow
        · intro col _ hne
          rw [hx_eval i.1 col, dite_eq_left i.2, ite_eq_right hne.symm, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hw_none : w ((eRel r).symm none) = 0 := by
        have hrow := congr_fun hw ((eRel r).symm none)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        simp_rw [Matrix.map_apply, Matrix.submatrix_apply] at hrow
        dsimp only [id_eq, MFam] at hrow
        simp_rw [Equiv.apply_symm_apply, map_sum, MvPolynomial.eval_X] at hrow
        have hswap : ∑ col : Fin (rFam (Sum.inr (Sum.inl r))),
            (∑ i ∈ r.1.2.2, x (eVar (i, cols (Sum.inr (Sum.inl r)) col))) * w col =
            ∑ i ∈ r.1.2.2, ∑ col : Fin (rFam (Sum.inr (Sum.inl r))),
              x (eVar (i, cols (Sum.inr (Sum.inl r)) col)) * w col := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        rw [hswap] at hrow
        rw [Finset.sum_eq_single i_out] at hrow
        · rw [Finset.sum_eq_single ((eRel r).symm none)] at hrow
          · rw [hx_eval i_out _, dite_eq_right hi_notU, ite_eq_left rfl, ite_eq_left rfl, one_mul] at hrow
            exact hrow
          · intro col _ hne
            rw [hx_eval i_out col, dite_eq_right hi_notU, ite_eq_left rfl, ite_eq_right hne.symm, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro i _ hne
          refine Finset.sum_eq_zero fun col _ => ?_
          rw [hx_eval i col]
          by_cases hiS : i ∈ S_r
          · rw [dite_eq_left hiS]
            by_cases hcol : (eRel r).symm (some ⟨i, hiS⟩) = col
            · rw [← hcol, hw_some ⟨i, hiS⟩, mul_zero]
            · rw [ite_eq_right hcol, zero_mul]
          · rw [dite_eq_right hiS, ite_eq_right hne, zero_mul]
        · intro hmem; exact absurd hi_A hmem
      funext row
      cases hrow : eRel r row with
      | none =>
        have hsym : row = (eRel r).symm none := by rw [← hrow, Equiv.symm_apply_apply]
        rw [hsym]; exact hw_none
      | some i =>
        have hsym : row = (eRel r).symm (some i) := by rw [← hrow, Equiv.symm_apply_apply]
        rw [hsym]; exact hw_some i
    · -- Nonzero check i₀:
      let x : Fin N_α → Fq := fun var => if eVar.symm var = (i₀, ⟨0, hp_pos⟩) then 1 else 0
      refine ⟨x, ?_⟩
      have h1 : (((MFam (Sum.inr (Sum.inr i₀))).submatrix id (cols (Sum.inr (Sum.inr i₀)))).map (MvPolynomial.eval x)) = 1 := by
        ext row col
        rw [Matrix.map_apply, Matrix.submatrix_apply]
        dsimp only [id_eq, MFam, cols]
        rw [MvPolynomial.eval_X]; dsimp only [x]; rw [Equiv.symm_apply_apply]
        have hr0 : row = 0 := Fin.eq_zero row
        have hc0 : col = 0 := Fin.eq_zero col
        subst hr0; subst hc0
        have hcol0 : Fin.castLE (hr_le (Sum.inr (Sum.inr i₀))) (0 : Fin 1) = ⟨0, hp_pos⟩ := Fin.ext rfl
        rw [hcol0, ite_eq_left rfl, Matrix.one_apply_eq]
      rw [h1, Matrix.det_one]; exact one_ne_zero
  have hsum_r : ∑ idx : ι_all, rFam idx < Fintype.card Fq := by
    calc ∑ idx : ι_all, rFam idx ≤ ∑ _idx : ι_all, p := Finset.sum_le_sum fun idx _ => hr_le idx
      _ = Fintype.card ι_all * p := by simp
      _ < Fintype.card Fq := by omega
  obtain ⟨xα, hxα⟩ := exists_simultaneous_full_row_rank rFam (fun _ => p) MFam hdeg cols hwit hsum_r
  let α : User U V → Fin p → Fq := fun i l => xα (eVar (i, l))
  refine ⟨⟨α, ?_, ?_, ?_⟩⟩
  · -- h_srv:
    intro Tset hTset A_u hAu
    let s : ι_srv := ⟨(Tset, A_u), hTset, hAu⟩
    have hli := linearIndependent_rows_of_submatrix_det_ne_zero
      ((MFam (Sum.inl s)).map (MvPolynomial.eval xα)) (cols (Sum.inl s)) (hxα (Sum.inl s))
    have hcomp := hli.comp (eSrv s).symm (eSrv s).symm.injective
    convert hcomp using 1
    funext x l
    cases x with
    | inl i =>
      change α i.1 l = ((MFam (Sum.inl s)).map (MvPolynomial.eval xα)) ((eSrv s).symm (Sum.inl i)) l
      rw [Matrix.map_apply]; dsimp only [MFam]; rw [Equiv.apply_symm_apply, MvPolynomial.eval_X]
    | inr u =>
      change ∑ v ∈ A_u u.1, α (u.1, v) l = ((MFam (Sum.inl s)).map (MvPolynomial.eval xα)) ((eSrv s).symm (Sum.inr u)) l
      rw [Matrix.map_apply]; dsimp only [MFam]; rw [Equiv.apply_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [MvPolynomial.eval_X]
  · -- h_rel:
    intro Tset hTset u₀ A_set hex
    let r : ι_rel := ⟨(Tset, u₀, A_set), hTset, hex⟩
    have hli := linearIndependent_rows_of_submatrix_det_ne_zero
      ((MFam (Sum.inr (Sum.inl r))).map (MvPolynomial.eval xα)) (cols (Sum.inr (Sum.inl r))) (hxα (Sum.inr (Sum.inl r)))
    have hcomp := hli.comp (eRel r).symm (eRel r).symm.injective
    convert hcomp using 1
    funext x l
    cases x with
    | none =>
      change ∑ i ∈ A_set, α i l = ((MFam (Sum.inr (Sum.inl r))).map (MvPolynomial.eval xα)) ((eRel r).symm none) l
      rw [Matrix.map_apply]; dsimp only [MFam]; rw [Equiv.apply_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.eval_X]
    | some i =>
      change α i.1 l = ((MFam (Sum.inr (Sum.inl r))).map (MvPolynomial.eval xα)) ((eRel r).symm (some i)) l
      rw [Matrix.map_apply]; dsimp only [MFam]; rw [Equiv.apply_symm_apply, MvPolynomial.eval_X]
  · -- h_nz:
    intro i hp
    have hdet := hxα (Sum.inr (Sum.inr i))
    rw [Matrix.det_fin_one] at hdet
    rw [Matrix.map_apply, Matrix.submatrix_apply] at hdet
    dsimp only [id_eq, MFam, cols] at hdet
    rw [MvPolynomial.eval_X] at hdet
    exact hdet

/-! ## Part 5: Linear Additive-Mask Privacy, Layer 3 Compression (`Φ`), and Theorem 1 Part 2 -/

/-- **Linear additive-mask privacy criterion**:
    On `W × Z` under `ProbDist.uniform`, if `w_mask (ker w_obs) ≤ n_mask (ker (z_obs.prod z_extra))`,
    then `I(W; (w_mask W + n_mask Z, z_extra Z) | w_obs W, z_obs Z) = 0`. -/
lemma rvIc_linear_additive_mask_zero
    {Fq W Z E_obs E_mask E_zobs E_zex : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [AddCommGroup W] [Module Fq W] [Fintype W] [DecidableEq W] [Nonempty W]
    [AddCommGroup Z] [Module Fq Z] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [AddCommGroup E_obs] [Module Fq E_obs] [Fintype E_obs] [DecidableEq E_obs]
    [AddCommGroup E_mask] [Module Fq E_mask] [Fintype E_mask] [DecidableEq E_mask]
    [AddCommGroup E_zobs] [Module Fq E_zobs] [Fintype E_zobs] [DecidableEq E_zobs]
    [AddCommGroup E_zex] [Module Fq E_zex] [Fintype E_zex] [DecidableEq E_zex]
    (w_obs : W →ₗ[Fq] E_obs) (w_mask : W →ₗ[Fq] E_mask)
    (n_mask : Z →ₗ[Fq] E_mask) (z_obs : Z →ₗ[Fq] E_zobs) (z_extra : Z →ₗ[Fq] E_zex)
    (habsorb : ∀ w : W, w_obs w = 0 → ∃ z : Z, z_obs z = 0 ∧ z_extra z = 0 ∧ n_mask z = w_mask w) :
    rvIc (ProbDist.uniform (α := W × Z))
      (fun p => p.1)
      (fun p => (w_mask p.1 + n_mask p.2, z_extra p.2))
      (fun p => (w_obs p.1, z_obs p.2)) = 0 := by
  let F : W × Z →ₗ[Fq] W := LinearMap.fst Fq W Z
  let G : W × Z →ₗ[Fq] E_mask × E_zex :=
    (w_mask.comp (LinearMap.fst Fq W Z) + n_mask.comp (LinearMap.snd Fq W Z)).prod
      (z_extra.comp (LinearMap.snd Fq W Z))
  let H : W × Z →ₗ[Fq] E_obs × E_zobs :=
    (w_obs.comp (LinearMap.fst Fq W Z)).prod (z_obs.comp (LinearMap.snd Fq W Z))
  change rvIc (ProbDist.uniform (α := W × Z)) F G H = 0
  rw [rvIc_linear_zero_iff]
  -- Compute all 4 finranks!
  let M_all : Z →ₗ[Fq] (E_mask × E_zex) × E_zobs := (n_mask.prod z_extra).prod z_obs
  -- 1. finrank(range (F.prod H)) = finrank W + finrank(range z_obs)
  have h1 : Module.finrank Fq (LinearMap.range (F.prod H)) =
      Module.finrank Fq W + Module.finrank Fq (LinearMap.range z_obs) := by
    let e : (W × LinearMap.range z_obs) →ₗ[Fq] LinearMap.range (F.prod H) :=
      { toFun := fun ⟨w, ⟨y, hy⟩⟩ => ⟨(w, (w_obs w, y)), by
          rcases hy with ⟨z, rfl⟩; exact ⟨(w, z), rfl⟩⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    have hbi : Function.Bijective e := by
      refine ⟨fun ⟨w₁, ⟨y₁, _⟩⟩ ⟨w₂, ⟨y₂, _⟩⟩ h => ?_, fun ⟨_, ⟨⟨w, z⟩, rfl⟩⟩ => ⟨(w, ⟨z_obs z, ⟨z, rfl⟩⟩), rfl⟩⟩
      have hval := congrArg Subtype.val h
      have hw : w₁ = w₂ := (Prod.mk.inj hval).1
      have hy : y₁ = y₂ := (Prod.mk.inj (Prod.mk.inj hval).2).2
      exact Prod.ext hw (Subtype.ext hy)
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective e hbi), Module.finrank_prod]
  -- 2. finrank(range (F.prod (G.prod H))) = finrank W + finrank(range M_all)
  have h2 : Module.finrank Fq (LinearMap.range (F.prod (G.prod H))) =
      Module.finrank Fq W + Module.finrank Fq (LinearMap.range M_all) := by
    let e : (W × LinearMap.range M_all) →ₗ[Fq] LinearMap.range (F.prod (G.prod H)) :=
      { toFun := fun ⟨w, ⟨⟨⟨ym, ye⟩, yo⟩, hy⟩⟩ =>
          ⟨(w, ((w_mask w + ym, ye), (w_obs w, yo))), by
            rcases hy with ⟨z, hz⟩
            refine ⟨(w, z), ?_⟩
            have h1' : n_mask z = ym := (Prod.mk.inj (Prod.mk.inj hz).1).1
            have h2' : z_extra z = ye := (Prod.mk.inj (Prod.mk.inj hz).1).2
            have h3' : z_obs z = yo := (Prod.mk.inj hz).2
            simp [F, G, H, h1', h2', h3']⟩
        map_add' := fun ⟨w₁, ⟨⟨⟨ym₁, ye₁⟩, yo₁⟩, _⟩⟩ ⟨w₂, ⟨⟨⟨ym₂, ye₂⟩, yo₂⟩, _⟩⟩ => by
          apply Subtype.ext; simp only [Prod.mk_add_mk, map_add]; ext <;> simp <;> abel
        map_smul' := fun c ⟨w, ⟨⟨⟨ym, ye⟩, yo⟩, _⟩⟩ => by
          apply Subtype.ext; simp only [Prod.smul_mk, map_smul, RingHom.id_apply]; ext <;> simp }
    have hbi : Function.Bijective e := by
      refine ⟨fun ⟨w₁, ⟨⟨⟨ym₁, ye₁⟩, yo₁⟩, _⟩⟩ ⟨w₂, ⟨⟨⟨ym₂, ye₂⟩, yo₂⟩, _⟩⟩ h => ?_,
        fun ⟨_, ⟨⟨w, z⟩, rfl⟩⟩ => ⟨(w, ⟨((n_mask z, z_extra z), z_obs z), ⟨z, rfl⟩⟩), rfl⟩⟩
      have hval := congrArg Subtype.val h
      have hw : w₁ = w₂ := (Prod.mk.inj hval).1
      subst hw
      have hGH := (Prod.mk.inj hval).2
      have hG := (Prod.mk.inj hGH).1
      have hH := (Prod.mk.inj hGH).2
      have hym : ym₁ = ym₂ := add_left_cancel (Prod.mk.inj hG).1
      have hye : ye₁ = ye₂ := (Prod.mk.inj hG).2
      have hyo : yo₁ = yo₂ := (Prod.mk.inj hH).2
      exact Prod.ext rfl (Subtype.ext (Prod.ext (Prod.ext hym hye) hyo))
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective e hbi), Module.finrank_prod]
  -- 3. finrank(range H) = finrank(range w_obs) + finrank(range z_obs)
  have h3 : Module.finrank Fq (LinearMap.range H) =
      Module.finrank Fq (LinearMap.range w_obs) + Module.finrank Fq (LinearMap.range z_obs) := by
    let e : (LinearMap.range w_obs × LinearMap.range z_obs) →ₗ[Fq] LinearMap.range H :=
      { toFun := fun ⟨⟨yw, hw⟩, ⟨yz, hz⟩⟩ => ⟨(yw, yz), by
          rcases hw with ⟨w, rfl⟩; rcases hz with ⟨z, rfl⟩; exact ⟨(w, z), rfl⟩⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    have hbi : Function.Bijective e := by
      refine ⟨fun ⟨⟨yw₁, _⟩, ⟨yz₁, _⟩⟩ ⟨⟨yw₂, _⟩, ⟨yz₂, _⟩⟩ h => ?_,
        fun ⟨_, ⟨⟨w, z⟩, rfl⟩⟩ => ⟨(⟨w_obs w, ⟨w, rfl⟩⟩, ⟨z_obs z, ⟨z, rfl⟩⟩), rfl⟩⟩
      have hval := congrArg Subtype.val h
      exact Prod.ext (Subtype.ext (Prod.mk.inj hval).1) (Subtype.ext (Prod.mk.inj hval).2)
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective e hbi), Module.finrank_prod]
  -- 4. finrank(range (G.prod H)) = finrank(range w_obs) + finrank(range M_all) via projection onto w_obs!
  have h4 : Module.finrank Fq (LinearMap.range (G.prod H)) =
      Module.finrank Fq (LinearMap.range w_obs) + Module.finrank Fq (LinearMap.range M_all) := by
    let π : LinearMap.range (G.prod H) →ₗ[Fq] E_obs :=
      ((LinearMap.fst Fq E_obs E_zobs).comp (LinearMap.snd Fq (E_mask × E_zex) (E_obs × E_zobs))).comp
        (LinearMap.range (G.prod H)).subtype
    have hrange_π : LinearMap.range π = LinearMap.range w_obs := by
      ext y; simp only [LinearMap.mem_range, π, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.fst_apply, LinearMap.snd_apply, Subtype.exists]
      exact ⟨fun ⟨_, ⟨⟨w, _⟩, rfl⟩, hy⟩ => ⟨w, hy⟩,
             fun ⟨w, hw⟩ => ⟨(G (w, 0), H (w, 0)), ⟨(w, 0), rfl⟩, hw⟩⟩
    -- ker π ≃ range M_all using habsorb!
    let eK : LinearMap.range M_all →ₗ[Fq] LinearMap.ker π :=
      { toFun := fun ⟨⟨⟨ym, ye⟩, yo⟩, hy⟩ =>
          ⟨⟨((ym, ye), (0, yo)), by
            rcases hy with ⟨z, hz⟩
            refine ⟨(0, z), ?_⟩
            have h1' : n_mask z = ym := (Prod.mk.inj (Prod.mk.inj hz).1).1
            have h2' : z_extra z = ye := (Prod.mk.inj (Prod.mk.inj hz).1).2
            have h3' : z_obs z = yo := (Prod.mk.inj hz).2
            simp [G, H, h1', h2', h3']⟩, rfl⟩
        map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
        map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp }
    have hbiK : Function.Bijective eK := by
      refine ⟨fun ⟨⟨⟨ym₁, ye₁⟩, yo₁⟩, _⟩ ⟨⟨⟨ym₂, ye₂⟩, yo₂⟩, _⟩ h => ?_, ?_⟩
      · have hval := congrArg (fun x : LinearMap.ker π => x.1.1) h
        exact Subtype.ext (Prod.ext (Prod.mk.inj hval).1 (Prod.mk.inj (Prod.mk.inj hval).2).2)
      · rintro ⟨⟨_, ⟨⟨w, z⟩, rfl⟩⟩, hker⟩
        have hw0 : w_obs w = 0 := hker
        obtain ⟨z', hz'o, hz'e, hz'm⟩ := habsorb w hw0
        refine ⟨⟨M_all (z + z'), ⟨z + z', rfl⟩⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · simp [eK, M_all, G, hz'm, add_comm]
        · simp [eK, M_all, G, hz'e]
        · simp [eK, H, hw0]
        · simp [eK, M_all, H, hz'o]
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [hrange_π, ← LinearEquiv.finrank_eq (LinearEquiv.ofBijective eK hbiK)] at hrn
    omega
  omega

private lemma finrank_ker_map_add_finrank_range
    {Fq X E₁ E₂ : Type*} [Field Fq]
    [AddCommGroup X] [Module Fq X] [FiniteDimensional Fq X]
    [AddCommGroup E₁] [Module Fq E₁] [FiniteDimensional Fq E₁]
    [AddCommGroup E₂] [Module Fq E₂] [FiniteDimensional Fq E₂]
    (a : X →ₗ[Fq] E₁) (b : X →ₗ[Fq] E₂) :
    Module.finrank Fq ((LinearMap.ker b).map a) + Module.finrank Fq (LinearMap.range b) =
      Module.finrank Fq (LinearMap.range (a.prod b)) := by
  let π : LinearMap.range (a.prod b) →ₗ[Fq] E₂ :=
    (LinearMap.snd Fq E₁ E₂).comp (LinearMap.range (a.prod b)).subtype
  have hrange_π : LinearMap.range π = LinearMap.range b := by
    ext y; simp only [LinearMap.mem_range, π, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.snd_apply, Subtype.exists]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ => ⟨x, hy⟩, fun ⟨x, hx⟩ => ⟨(a x, b x), ⟨x, rfl⟩, hx⟩⟩
  let eK : (LinearMap.ker b).map a →ₗ[Fq] LinearMap.ker π :=
    { toFun := fun ⟨y, hy⟩ => ⟨⟨(y, 0), by
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, Prod.ext rfl (LinearMap.mem_ker.mp hx)⟩⟩, rfl⟩
      map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
      map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp }
  have hbiK : Function.Bijective eK := by
    refine ⟨fun ⟨y₁, _⟩ ⟨y₂, _⟩ h => Subtype.ext (Prod.mk.inj (congrArg (fun z : LinearMap.ker π => z.1.1) h)).1, ?_⟩
    rintro ⟨⟨_, ⟨x, rfl⟩⟩, hker⟩
    have hbx : b x = 0 := hker
    refine ⟨⟨a x, ⟨x, LinearMap.mem_ker.mpr hbx, rfl⟩⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext; simp [eK, hbx]
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hrange_π, ← LinearEquiv.finrank_eq (LinearEquiv.ofBijective eK hbiK)] at hrn
  omega

/-- **Rank-squeeze subspace absorption**:
    If `Φ : W →ₗ[Fq] V` preserves the rank of `(n_mask.prod z_extra).prod z_obs`, then
    `(n_mask.comp Φ) (ker ((z_obs.comp Φ).prod (z_extra.comp Φ))) = n_mask (ker (z_obs.prod z_extra))`. -/
lemma absorb_preserved_of_rank_eq
    {Fq W V E_mask E_zobs E_zex : Type*} [Field Fq]
    [AddCommGroup W] [Module Fq W] [FiniteDimensional Fq W]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    [AddCommGroup E_mask] [Module Fq E_mask] [FiniteDimensional Fq E_mask]
    [AddCommGroup E_zobs] [Module Fq E_zobs] [FiniteDimensional Fq E_zobs]
    [AddCommGroup E_zex] [Module Fq E_zex] [FiniteDimensional Fq E_zex]
    (n_mask : V →ₗ[Fq] E_mask) (z_obs : V →ₗ[Fq] E_zobs) (z_extra : V →ₗ[Fq] E_zex)
    (Φ : W →ₗ[Fq] V)
    (hrk : Module.finrank Fq (LinearMap.range (((n_mask.prod (z_obs.prod z_extra)).comp Φ))) =
      Module.finrank Fq (LinearMap.range (n_mask.prod (z_obs.prod z_extra)))) :
    ∀ v : V, z_obs v = 0 → z_extra v = 0 →
      ∃ w : W, z_obs (Φ w) = 0 ∧ z_extra (Φ w) = 0 ∧ n_mask (Φ w) = n_mask v := by
  have hrk_zo : Module.finrank Fq (LinearMap.range ((z_obs.prod z_extra).comp Φ)) =
      Module.finrank Fq (LinearMap.range (z_obs.prod z_extra)) :=
    (finrank_range_comp_eq_of_prod n_mask (z_obs.prod z_extra) Φ hrk).2
  let S₁ : Submodule Fq E_mask := (LinearMap.ker ((z_obs.prod z_extra).comp Φ)).map (n_mask.comp Φ)
  let S₂ : Submodule Fq E_mask := (LinearMap.ker (z_obs.prod z_extra)).map n_mask
  have hle : S₁ ≤ S₂ := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨Φ w, hw, rfl⟩
  have hd1 := finrank_ker_map_add_finrank_range (n_mask.comp Φ) ((z_obs.prod z_extra).comp Φ)
  have hd2 := finrank_ker_map_add_finrank_range n_mask (z_obs.prod z_extra)
  have hprod_eq : (n_mask.comp Φ).prod ((z_obs.prod z_extra).comp Φ) =
      (n_mask.prod (z_obs.prod z_extra)).comp Φ := rfl
  rw [hprod_eq] at hd1
  have hfeq : Module.finrank Fq S₁ = Module.finrank Fq S₂ := by
    dsimp only [S₁, S₂] at hd1 hd2 ⊢; omega
  have hSeq : S₁ = S₂ := Submodule.eq_of_le_of_finrank_eq hle hfeq
  intro v hvo hve
  have hmem : n_mask v ∈ S₂ := ⟨v, LinearMap.mem_ker.mpr (Prod.ext hvo hve), rfl⟩
  rw [← hSeq] at hmem
  rcases hmem with ⟨w, hw, hnw⟩
  have hpair : (z_obs (Φ w), z_extra (Φ w)) = (0, 0) := LinearMap.mem_ker.mp hw
  exact ⟨w, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2, hnw⟩

/-- **Layer 3 Simultaneous Rank-Preserving Compression (`Φ : Fin R* →ₗ[Fq] Fin D → Fq`)**:
    Given a finite family of linear maps `f k : (Fin D → Fq) →ₗ[Fq] E k` with
    `finrank (range (f k)) ≤ R*` for all `k : ι`, if `Fintype.card ι * R* < Fintype.card Fq`,
    then there exists a SINGLE linear map `Φ : (Fin R* → Fq) →ₗ[Fq] (Fin D → Fq)` preserving
    `finrank (range ((f k).comp Φ)) = finrank (range (f k))` for EVERY `k : ι`! -/
theorem exists_simultaneous_rank_preserving_compression
    {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {ι : Type} [Fintype ι] {D Rstar : ℕ}
    (E : ι → Type) [∀ k, AddCommGroup (E k)] [∀ k, Module Fq (E k)] [∀ k, FiniteDimensional Fq (E k)]
    (f : ∀ k : ι, (Fin D → Fq) →ₗ[Fq] E k)
    (hrk : ∀ k : ι, Module.finrank Fq (LinearMap.range (f k)) ≤ Rstar)
    (hcard : Fintype.card ι * Rstar < Fintype.card Fq) :
    ∃ Φ : (Fin Rstar → Fq) →ₗ[Fq] (Fin D → Fq),
      ∀ k : ι, Module.finrank Fq (LinearMap.range ((f k).comp Φ)) =
        Module.finrank Fq (LinearMap.range (f k)) := by
  classical
  let r : ι → ℕ := fun k => Module.finrank Fq (LinearMap.range (f k))
  let eBasis := fun k : ι => (Module.finBasis Fq (LinearMap.range (f k))).equivFun
  let g : ∀ k : ι, (Fin D → Fq) →ₗ[Fq] (Fin (r k) → Fq) := fun k =>
    (eBasis k).toLinearMap.comp (LinearMap.rangeRestrict (f k))
  have hg_surj : ∀ k : ι, Function.Surjective (g k) := fun k =>
    (eBasis k).surjective.comp (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  let M : ∀ k : ι, Matrix (Fin (r k)) (Fin D) Fq := fun k => LinearMap.toMatrix' (g k)
  have hM_mulVec : ∀ k v, (M k).mulVec v = g k v := fun k v => by
    simp [M]
  -- Build polynomial matrices M k * Φ with N = D * Rstar variables:
  let N := D * Rstar
  let eVar : Fin D × Fin Rstar ≃ Fin N := finProdFinEquiv
  let MFam : ∀ k : ι, Matrix (Fin (r k)) (Fin Rstar) (MvPolynomial (Fin N) Fq) := fun k i j =>
    ∑ d : Fin D, MvPolynomial.C (M k i d) * MvPolynomial.X (eVar (d, j))
  have hdeg : ∀ k i j, (MFam k i j).totalDegree ≤ 1 := fun k i j => by
    refine le_trans (mvpoly_totalDegree_finset_sum _ _) (Finset.sup_le fun d _ => ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
  let cols : ∀ k : ι, Fin (r k) → Fin Rstar := fun k => Fin.castLE (hrk k)
  have hwit : ∀ k : ι, ∃ x : Fin N → Fq,
      (((MFam k).submatrix id (cols k)).map (MvPolynomial.eval x)).det ≠ 0 := by
    intro k
    obtain ⟨rinv, hrinv⟩ := LinearMap.exists_rightInverse_of_surjective (g k)
      (LinearMap.range_eq_top.mpr (hg_surj k))
    let x : Fin N → Fq := fun var =>
      if hj : (eVar.symm var).2.1 < r k then
        rinv (Pi.single ⟨(eVar.symm var).2.1, hj⟩ 1) (eVar.symm var).1
      else 0
    refine ⟨x, ?_⟩
    have h1 : (((MFam k).submatrix id (cols k)).map (MvPolynomial.eval x)) = 1 := by
      ext i j
      rw [Matrix.map_apply, Matrix.submatrix_apply]
      dsimp only [id_eq, MFam, cols]
      rw [map_sum]
      have hterm : ∀ d : Fin D,
          MvPolynomial.eval x (MvPolynomial.C (M k i d) * MvPolynomial.X (eVar (d, Fin.castLE (hrk k) j))) =
          M k i d * rinv (Pi.single j 1) d := fun d => by
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        dsimp only [x]; rw [Equiv.symm_apply_apply]
        simp only [Fin.val_castLE, j.2, ↓reduceDIte, Fin.eta]
      simp_rw [hterm]
      change (M k).mulVec (rinv (Pi.single j 1)) i = (1 : Matrix (Fin (r k)) (Fin (r k)) Fq) i j
      rw [hM_mulVec k]
      have hrinv_j := congr_fun (LinearMap.congr_fun hrinv (Pi.single j 1)) i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.single_apply, Matrix.one_apply] at hrinv_j ⊢
      simpa [eq_comm] using hrinv_j
    rw [h1, Matrix.det_one]; exact one_ne_zero
  have hsum_r : ∑ k : ι, r k < Fintype.card Fq := by
    calc ∑ k : ι, r k ≤ ∑ _k : ι, Rstar := Finset.sum_le_sum fun k _ => hrk k
      _ = Fintype.card ι * Rstar := by simp
      _ < Fintype.card Fq := hcard
  obtain ⟨xΦ, hxΦ⟩ := exists_simultaneous_full_row_rank r (fun _ => Rstar) MFam hdeg cols hwit hsum_r
  let Φmat : Matrix (Fin D) (Fin Rstar) Fq := fun d j => xΦ (eVar (d, j))
  refine ⟨Φmat.mulVecLin, fun k => ?_⟩
  have hcomp_eq : (g k).comp Φmat.mulVecLin = ((MFam k).map (MvPolynomial.eval xΦ)).mulVecLin := by
    apply LinearMap.ext; intro w; funext i
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hM_mulVec k]
    change ∑ d : Fin D, M k i d * ∑ j : Fin Rstar, xΦ (eVar (d, j)) * w j =
      ∑ j : Fin Rstar, (MvPolynomial.eval xΦ (MFam k i j)) * w j
    dsimp only [MFam]
    simp_rw [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hrank_gΦ : Module.finrank Fq (LinearMap.range ((g k).comp Φmat.mulVecLin)) = r k := by
    rw [hcomp_eq]
    exact finrank_mulVecLin_eq_of_submatrix_det_ne_zero _ (cols k) (hxΦ k)
  have hrange_eq : LinearMap.range ((g k).comp Φmat.mulVecLin) =
      (LinearMap.range ((LinearMap.rangeRestrict (f k)).comp Φmat.mulVecLin)).map (eBasis k).toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, g, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨w, hw⟩ => ⟨_, ⟨w, rfl⟩, hw⟩, fun ⟨_, ⟨w, rfl⟩, hw⟩ => ⟨w, hw⟩⟩
  rw [hrange_eq, LinearEquiv.finrank_map_eq] at hrank_gΦ
  have hrange_sub : Module.finrank Fq (LinearMap.range ((f k).comp Φmat.mulVecLin)) =
      Module.finrank Fq (LinearMap.range ((LinearMap.rangeRestrict (f k)).comp Φmat.mulVecLin)) := by
    let incl := (LinearMap.range (f k)).subtype
    have h1 : LinearMap.range ((f k).comp Φmat.mulVecLin) =
        (LinearMap.range ((LinearMap.rangeRestrict (f k)).comp Φmat.mulVecLin)).map incl := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        incl, Submodule.coe_subtype]
      exact ⟨fun ⟨w, hw⟩ => ⟨⟨f k (Φmat.mulVecLin w), ⟨Φmat.mulVecLin w, rfl⟩⟩, ⟨w, rfl⟩, hw⟩,
             fun ⟨_, ⟨w, rfl⟩, hw⟩ => ⟨w, hw⟩⟩
    rw [h1]
    exact Submodule.finrank_map_subtype_eq _ _
  rw [hrange_sub, hrank_gΦ]

/-! ### Part 5b: Full Three-Layer Vertex Scheme and Theorem 1 Part 2 (Eqs. 8–9) -/

/-- Helper: given linearly independent rows `f : ι → (Fin p → Fq)`, any target vector
    `y : ι → (Fin L → Fq)` is realized by some `E : Fin p → Fin L → Fq` with
    `∑ l, f i l • E l = y i` for all `i : ι`. -/
private lemma exists_linComb_eq_of_linearIndependent {Fq : Type*} [Field Fq]
    {ι : Type*} [Fintype ι] {p L : ℕ}
    (f : ι → (Fin p → Fq)) (hli : LinearIndependent Fq f) (y : ι → (Fin L → Fq)) :
    ∃ E : Fin p → Fin L → Fq, ∀ i : ι, (fun t => ∑ l : Fin p, f i l * E l t) = y i := by
  classical
  -- M : Matrix ι (Fin p) Fq with M i l = f i l has full row rank, hence surjective mulVecLin!
  let M : Matrix ι (Fin p) Fq := fun i l => f i l
  have hsurj : Function.Surjective M.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]
    -- range(M.mulVecLin) has finrank = finrank(span(rows)) = card ι
    have hker_tr : LinearMap.ker M.transpose.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      have h0 : ∑ i : ι, c i • f i = 0 := by
        funext l
        have h1 : (M.transpose.mulVec c) l = 0 := congr_fun (LinearMap.mem_ker.mp hc) l
        rw [Matrix.mulVec, dotProduct] at h1
        change ∑ x : ι, f x l * c x = 0 at h1
        simpa [Finset.sum_apply, mul_comm] using h1
      exact funext (Fintype.linearIndependent_iff.mp hli c h0)
    have hrank_tr : Module.finrank Fq (LinearMap.range M.transpose.mulVecLin) = Fintype.card ι := by
      have h1 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
      rw [hker_tr, finrank_bot, add_zero, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one] at h1
      exact h1
    have heq : Module.finrank Fq (LinearMap.range M.mulVecLin) =
        Module.finrank Fq (LinearMap.range M.transpose.mulVecLin) := by
      simpa [Matrix.rank] using (Matrix.rank_transpose M).symm
    rw [heq, hrank_tr]
  -- Apply surjectivity coordinatewise for each t : Fin L:
  choose col hcol using fun t : Fin L => hsurj (fun i => y i t)
  refine ⟨fun l t => col t l, fun i => funext fun t => ?_⟩
  exact congr_fun (hcol t) i

/-- Helper: given `δE : Fin p → Fin L → Fq` and `αA : Fin p → Fq` with `αA ≠ 0` and
    `∑ l, αA l • δE l = 0`, and `evalA / evalB` from `Layer1Encoder.hPriv`, there exists
    `δR : Fin p → Fin T → Fq` with `∑ l, αA l • δR l = 0` and
    `evalA (δE l) + evalB (δR l) = 0` for all `l : Fin p`. -/
private lemma exists_noise_cancel_of_zero_sum {Fq : Type*} [Field Fq] {p L T : ℕ}
    {E_obs : Type*} [AddCommGroup E_obs] [Module Fq E_obs]
    (evalA : (Fin L → Fq) →ₗ[Fq] E_obs) (evalB : (Fin T → Fq) →ₗ[Fq] E_obs)
    (hle : LinearMap.range evalA ≤ LinearMap.range evalB)
    (αA : Fin p → Fq) (hαA : αA ≠ 0)
    (δE : Fin p → Fin L → Fq) (hsumE : (fun t => ∑ l : Fin p, αA l * δE l t) = 0) :
    ∃ δR : Fin p → Fin T → Fq,
      (fun j => ∑ l : Fin p, αA l * δR l j) = 0 ∧
      ∀ l : Fin p, evalA (δE l) + evalB (δR l) = 0 := by
  classical
  have hex0 : ∃ l₀ : Fin p, αA l₀ ≠ 0 := by
    by_contra h; push Not at h; exact hαA (funext h)
  obtain ⟨l₀, hl₀⟩ := hex0
  choose r_of hr_of using fun l : Fin p => hle ⟨-δE l, rfl⟩
  let δR : Fin p → Fin T → Fq := fun l =>
    if l = l₀ then
      fun j => -(αA l₀)⁻¹ * ∑ l' ∈ Finset.univ.erase l₀, αA l' * r_of l' j
    else r_of l
  refine ⟨δR, ?_, ?_⟩
  · funext j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
    have hrest : ∑ l ∈ Finset.univ.erase l₀, αA l * δR l j =
        ∑ l ∈ Finset.univ.erase l₀, αA l * r_of l j :=
      Finset.sum_congr rfl fun l hl => by
        simp only [δR, (Finset.mem_erase.mp hl).1, ↓reduceIte]
    rw [hrest]
    simp only [δR, ↓reduceIte, Pi.zero_apply]
    field_simp [hl₀]; ring
  · intro l
    by_cases hl : l = l₀
    · subst l
      have hδR_l0 : δR l₀ = -(αA l₀)⁻¹ • ∑ l' ∈ Finset.univ.erase l₀, αA l' • r_of l' := by
        funext j
        simp only [δR, ↓reduceIte, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hδE_l0 : δE l₀ = -(αA l₀)⁻¹ • ∑ l' ∈ Finset.univ.erase l₀, αA l' • δE l' := by
        funext t
        have h0 := congr_fun hsumE t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at h0
        simp only [Pi.zero_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h0 ⊢
        have h1 : αA l₀ * δE l₀ t = -(∑ l' ∈ Finset.univ.erase l₀, αA l' * δE l' t) := eq_neg_of_add_eq_zero_left h0
        calc δE l₀ t = (αA l₀)⁻¹ * (αA l₀ * δE l₀ t) := by rw [← mul_assoc, inv_mul_cancel₀ hl₀, one_mul]
          _ = -(αA l₀)⁻¹ * ∑ l' ∈ Finset.univ.erase l₀, αA l' * δE l' t := by rw [h1]; ring
      rw [hδR_l0, hδE_l0, map_smul, map_smul, map_sum, map_sum]
      have hsum_eq : ∑ l' ∈ Finset.univ.erase l₀, evalB (αA l' • r_of l') =
          -(∑ l' ∈ Finset.univ.erase l₀, evalA (αA l' • δE l')) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [map_smul, map_smul, hr_of l', map_neg, smul_neg]
      rw [hsum_eq, smul_neg, add_neg_cancel]
    · simp only [δR, hl, ↓reduceIte, hr_of l, map_neg, add_neg_cancel]

/-- Helper: Vandermonde recovery of coefficients `c : Fin V₀ → Fq` from evaluations at any
    `V₀`-subset `C ⊆ Fin V` using distinct points `β : Fin V → Fq`. -/
private lemma exists_vandermonde_decoder {Fq : Type*} [Field Fq] {V V₀ : ℕ}
    (β : Fin V → Fq) (hβ_inj : Function.Injective β)
    (C : Finset (Fin V)) (hC : C.card = V₀) :
    ∃ dec : (C → Fq) → (Fin V₀ → Fq),
      ∀ c : Fin V₀ → Fq,
        dec (fun v => ∑ t : Fin V₀, (β v.1) ^ t.1 * c t) = c := by
  classical
  let eC : Fin V₀ ≃ C := (Finset.equivFinOfCardEq hC).symm
  let M : Matrix (Fin V₀) (Fin V₀) Fq := Matrix.vandermonde (fun j => β (eC j).1)
  have hdet : M.det ≠ 0 := by
    apply vandermonde_det_ne_zero
    intro i j hij; exact eC.injective (Subtype.ext (hβ_inj hij))
  let invM := M⁻¹
  have hmul : invM * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨fun y => invM.mulVec (fun j => y (eC j)), fun c => ?_⟩
  have hMc : (fun j => ∑ t : Fin V₀, (β (eC j).1) ^ t.1 * c t) = M.mulVec c := by
    funext j; simp [M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  change invM.mulVec (fun j => ∑ t : Fin V₀, (β (eC j).1) ^ t.1 * c t) = c
  rw [hMc, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private lemma probDist_ext' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

private lemma probDist_map_comp' {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (f : Ω → α) (g : α → β) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext'; intro b
  simp only [ProbDist.map, Function.comp_apply]
  have hpush : ∀ a : α, (if g a = b then ∑ ω : Ω, if f ω = a then P.pmf ω else 0 else 0) =
      ∑ ω : Ω, if g a = b then (if f ω = a then P.pmf ω else 0) else 0 := fun a => by
    by_cases h : g a = b
    · simp only [if_pos h]
    · simp only [if_neg h, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun a _ => by convert hpush a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]
  · rw [if_pos rfl]
  · intro a _ hne; split_ifs with h1 h2
    · exact absurd h2.symm hne
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rvHc_prod_drop_right {Ω₁ Ω₂ α β : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β]
    [DecidableEq Ω₁] [DecidableEq Ω₂] [DecidableEq α] [DecidableEq β]
    (P : ProbDist Ω₁) (Q : ProbDist Ω₂) (f : Ω₁ → α) (g : Ω₁ → β) :
    rvHc (ProbDist.prod P Q) (fun t => f t.1) (fun t => (g t.1, t.2)) = rvHc P f g := by
  unfold rvHc rvH
  have h1 : (ProbDist.prod P Q).map (fun t : Ω₁ × Ω₂ => (f t.1, (g t.1, t.2))) =
      (ProbDist.prod (P.map (fun x => (f x, g x))) (Q.map id)).map
        (fun p : (α × β) × Ω₂ => (p.1.1, (p.1.2, p.2))) := by
    rw [← map_prod_pair P Q (fun x => (f x, g x)) id, probDist_map_comp']; rfl
  have h2 : (ProbDist.prod P Q).map (fun t : Ω₁ × Ω₂ => (g t.1, t.2)) =
      ProbDist.prod (P.map g) (Q.map id) := by
    rw [← map_prod_pair P Q g id]; rfl
  have he : shannonEntropy ((ProbDist.prod (P.map (fun x => (f x, g x))) (Q.map id)).map
      (fun p : (α × β) × Ω₂ => (p.1.1, (p.1.2, p.2)))) =
      shannonEntropy (ProbDist.prod (P.map (fun x => (f x, g x))) (Q.map id)) := by
    have h := rvH_equiv (ProbDist.prod (P.map (fun x => (f x, g x))) (Q.map id)) id
      { toFun := fun p => (p.1.1, (p.1.2, p.2)), invFun := fun p => ((p.1, p.2.1), p.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hid : (ProbDist.prod (P.map (fun x => (f x, g x))) (Q.map id)).map id =
        ProbDist.prod (P.map (fun x => (f x, g x))) (Q.map id) := by
      apply probDist_ext'; intro x; simp [ProbDist.map]
    unfold rvH at h; rw [hid] at h; exact h
  rw [h1, he, h2, shannonEntropy_prod, shannonEntropy_prod]; ring

private lemma rvIc_map {Ω₁ Ω₂ α β γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq Ω₁] [DecidableEq Ω₂] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : ProbDist Ω₁) (e : Ω₁ → Ω₂) (f : Ω₂ → α) (g : Ω₂ → β) (h : Ω₂ → γ) :
    rvIc (P.map e) f g h = rvIc P (f ∘ e) (g ∘ e) (h ∘ e) := by
  unfold rvIc rvH
  simp only [probDist_map_comp']; rfl

private lemma rvIc_W_all_of_W_sdiff {U U₀ V V₀ T : ℕ} (S : Scheme U U₀ V V₀ T)
    {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (Tset : Finset (User U V)) (Y : S.Ω → β) (C : S.Ω → γ)
    (hWT : ∃ φ : γ → (Tset → Fin S.L → S.Fq), ∀ ω, φ (C ω) = S.W_sub Tset ω)
    (h0 : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) Y C = 0) :
    rvIc S.dist S.W_all Y C = 0 := by
  classical
  rcases hWT with ⟨φT, hφT⟩
  -- W_all is a deterministic function of (W_{M\T}, C), so I(W_all; Y | C) ≤ I((W_{M\T}, C); Y | C) = I(W_{M\T}; Y | C) = 0!
  let ψ : ((Finset.univ \ Tset : Finset (User U V)) → Fin S.L → S.Fq) × γ → (User U V → Fin S.L → S.Fq) :=
    fun pair i => if h : i ∈ Tset then φT pair.2 ⟨i, h⟩
      else pair.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hψ : ∀ ω, ψ (S.W_sub (Finset.univ \ Tset) ω, C ω) = S.W_all ω := fun ω => by
    funext i; dsimp only [ψ]; split_ifs with h
    · rw [hφT ω]; rfl
    · rfl
  have hcr := rvIc_chain_rule S.dist Y (S.W_sub (Finset.univ \ Tset)) C C
  have h0_C : rvIc S.dist Y C (fun ω => (S.W_sub (Finset.univ \ Tset) ω, C ω)) = 0 := by
    rw [rvIc_symm, rvIc_eq_sub]
    have hd : rvHc S.dist C (fun ω => (S.W_sub (Finset.univ \ Tset) ω, C ω)) = 0 :=
      rvHc_eq_zero_of_det _ _ _ Prod.snd fun _ => rfl
    have hnn := rvHc_nonneg S.dist C (fun ω => (Y ω, (S.W_sub (Finset.univ \ Tset) ω, C ω)))
    have hred := rvHc_conditioning_reduces S.dist C Y (fun ω => (S.W_sub (Finset.univ \ Tset) ω, C ω))
    linarith
  have hpair : rvIc S.dist (fun ω => (S.W_sub (Finset.univ \ Tset) ω, C ω)) Y C = 0 := by
    rw [rvIc_symm] at h0 ⊢; linarith
  have hdp := rvIc_zero_of_comp_left S.dist _ ψ Y C hpair
  simpa only [hψ] using hdp

private lemma probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) :
    P.map id = P := by
  classical
  cases P with
  | mk pmf hnonneg hsum =>
    unfold ProbDist.map
    congr 1; funext x
    simp only [id_eq]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp

private lemma shannonEntropy_uniform_card {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (ProbDist.uniform (α := α)) = log2 (Fintype.card α : ℝ) := by
  simpa [rvH, probDist_map_id] using (rvH_uniform (α := α))

private lemma uniform_map_linear_surj {Fq α β : Type*} [Field Fq]
    [AddCommGroup α] [Module Fq α] [Fintype α] [DecidableEq α]
    [AddCommGroup β] [Module Fq β] [Fintype β] [DecidableEq β]
    (ψ : α →ₗ[Fq] β) (hsurj : Function.Surjective ψ) :
    (ProbDist.uniform (α := α)).map ψ = ProbDist.uniform (α := β) := by
  classical
  haveI : Nonempty α := ⟨0⟩
  haveI : Nonempty β := ⟨0⟩
  refine uniform_map_of_const_fiber ψ (Fintype.card (LinearMap.ker ψ)) fun y => ?_
  obtain ⟨x₀, hx₀⟩ := hsurj y
  refine Finset.card_bij (fun x hx => (⟨x - x₀, by
      rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx₀, sub_self]⟩ : LinearMap.ker ψ))
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ h => by
      have h' : x₁ - x₀ = x₂ - x₀ := congrArg Subtype.val h
      exact sub_left_inj.mp h')
    (fun k _ => ⟨x₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_add, hx₀, LinearMap.mem_ker.mp k.2, add_zero]⟩, by ext; simp⟩)

set_option maxHeartbeats 3200000 in
/-- **Three-Layer Vertex Achievability (`b ∈ {0, r}`, Theorem 1 Part 2, Eqs. 8–9)**:
    For any admissible `(U, U₀, V, V₀, T)` and `b ∈ {0, rParam V₀ T}`, there exists a field-size
    threshold `Q_b` such that over every finite field `Fq` with `Q_b ≤ Fintype.card Fq`, there
    exists a valid scheme `S : Scheme U U₀ V V₀ T` with `S.Fq = Fq`, `S.L = LVertex U₀ V₀ T b`,
    exact communication rates `(1, 1, 1 / L_b, m_b / L_b)`, exact source key rate `R_Σ = R* / L_b`,
    individual key rate `R_Z ≤ 1 + (p - 1_{T=0}) / L_b`, and exact `R_Z = 1 + p / L_b` whenever `1 ≤ T`. -/
theorem exists_vertex_scheme {U U₀ V V₀ T b : ℕ} (hadm : Admissible U U₀ V V₀ T)
    (hb : b = 0 ∨ b = rParam V₀ T) :
    ∃ Qb : ℕ, ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq],
      Qb ≤ Fintype.card Fq →
      ∃ S : Scheme U U₀ V V₀ T, S.IsValid ∧
        Nonempty (S.Fq ≃+* Fq) ∧
        S.L = LVertex U₀ V₀ T b ∧
        S.R_X1 = 1 ∧
        S.R_Y1 = 1 ∧
        S.xRate = 1 / (LVertex U₀ V₀ T b : ℝ) ∧
        S.yRate = (mVertex V₀ b : ℝ) / (LVertex U₀ V₀ T b : ℝ) ∧
        S.R_Z ≤ 1 + ((pParam U V T - if T = 0 then 1 else 0 : ℕ) : ℝ) / (LVertex U₀ V₀ T b : ℝ) ∧
        S.R_Sigma = (max ((T + U) * LVertex U₀ V₀ T b + T * pParam U V T)
          ((T + V) * LVertex U₀ V₀ T b + T * pParam U V T + min V₀ (LVertex U₀ V₀ T b)) : ℝ) /
            (LVertex U₀ V₀ T b : ℝ) ∧
        (1 ≤ T → S.R_Z = 1 + (pParam U V T : ℝ) / (LVertex U₀ V₀ T b : ℝ) ∧
          ∀ i : User U V, rvH S.dist (S.Z_rv i) = S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
  classical
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, hLr, hLr_pos, _⟩ := admissible_facts hadm
  set L := LVertex U₀ V₀ T b
  set m := mVertex V₀ b
  set s := sVertex V₀ T b
  set p := pParam U V T
  have hb_le_r : b ≤ rParam V₀ T := by rcases hb with rfl | rfl <;> omega
  have hm_eq : m = V₀ - b := rfl
  have hm_pos : 0 < m := by omega
  have hT_lt_UV : T < U₀ * V₀ := lt_of_lt_of_le hT (Nat.mul_le_mul_right V₀ (Nat.sub_le _ _))
  have hLs : U₀ * m = L + s := by
    rcases hb with rfl | rfl
    · dsimp only [L, m, s]; rw [hL0]
      have hm0 : mVertex V₀ 0 = V₀ := by unfold mVertex; omega
      have hs0 : sVertex V₀ T 0 = T := by
        unfold sVertex; rw [hm0, Nat.sub_zero]; exact hdiv
      rw [hm0, hs0]; unfold kParam; omega
    · dsimp only [L, m, s]; rw [hLr]
      have hmr : mVertex V₀ (rParam V₀ T) = V₀ - rParam V₀ T := rfl
      have hsr : sVertex V₀ T (rParam V₀ T) = aParam V₀ T * (V₀ - rParam V₀ T) := by
        unfold sVertex; rw [hmr]; exact Nat.add_sub_cancel _ _
      rw [hmr, hsr]; unfold hParam
      have h1 : (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + aParam V₀ T * (V₀ - rParam V₀ T) =
          U₀ * (V₀ - rParam V₀ T) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      exact h1.symm
  have hL_pos : 0 < L := by
    rcases hb with rfl | rfl
    · dsimp only [L]; rw [hL0]; unfold kParam; omega
    · dsimp only [L]; omega
  have hp_ge2 : 2 ≤ p := by unfold p pParam; omega
  have hp_pos : 0 < p := by omega
  set Rstar := max ((T + U) * L + T * p) ((T + V) * L + T * p + min V₀ L)
  have hRstar_pos : 0 < Rstar := by
    have : 0 < (T + U) * L := Nat.mul_pos (by omega) hL_pos
    exact lt_of_lt_of_le this (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
  obtain ⟨Q₁, hQ₁⟩ := exists_layer1_encoder hadm hb
  obtain ⟨Q₂, hQ₂⟩ := exists_layer2_alpha hadm
  -- Fintype instance on AdmissiblePattern U U₀ V V₀ via injection into 4-tuple of finsets/functions:
  haveI : Finite (AdmissiblePattern U U₀ V V₀) :=
    Finite.of_injective (fun P : AdmissiblePattern U U₀ V V₀ => (P.A_u, P.B, P.C_u, P.D))
      (fun P Q h => by cases P; cases Q; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  haveI : Fintype (AdmissiblePattern U U₀ V V₀) := Fintype.ofFinite _
  -- Index set of all Layer-3 compression checks (server privacy + relay privacy):
  let ι_srv := {x : AdmissiblePattern U U₀ V V₀ × Finset (User U V) // x.2.card ≤ T}
  let ι_rel := {x : AdmissiblePattern U U₀ V V₀ × Finset (User U V) × Fin U // x.2.1.card ≤ T}
  let ι_chk := ι_srv ⊕ ι_rel
  let Q₃ := Fintype.card ι_chk * Rstar + 1
  refine ⟨max (max Q₁ Q₂) (max Q₃ 2), fun Fq _ _ _ hq => ?_⟩
  have hq1 : Q₁ ≤ Fintype.card Fq := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hq2 : Q₂ ≤ Fintype.card Fq := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hq3 : Q₃ ≤ Fintype.card Fq := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hq_ge2 : 2 ≤ Fintype.card Fq := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  obtain ⟨enc1⟩ := hQ₁ Fq hq1
  obtain ⟨enc2⟩ := hQ₂ Fq hq2
  -- Uncompressed key space: V_unc ≃ Fin (p * (L + T)) → Fq
  let D := p * (L + T)
  let eUnc : (Fin D → Fq) ≃ₗ[Fq] ((Fin p → Fin L → Fq) × (Fin p → Fin T → Fq)) :=
    { toFun := fun v =>
        (fun l t => v (finProdFinEquiv (l, finSumFinEquiv (Sum.inl t))),
         fun l j => v (finProdFinEquiv (l, finSumFinEquiv (Sum.inr j))))
      invFun := fun pair idx =>
        let lp := finProdFinEquiv.symm idx
        match finSumFinEquiv.symm lp.2 with
        | Sum.inl t => pair.1 lp.1 t
        | Sum.inr j => pair.2 lp.1 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        funext idx; dsimp only
        have h2 := Equiv.apply_symm_apply finSumFinEquiv (finProdFinEquiv.symm idx).2
        cases h : finSumFinEquiv.symm (finProdFinEquiv.symm idx).2 with
        | inl t => rw [h] at h2; dsimp only; rw [h2, Prod.mk.eta, Equiv.apply_symm_apply]
        | inr j => rw [h] at h2; dsimp only; rw [h2, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun pair => by
        refine Prod.ext (funext fun l => funext fun t => ?_) (funext fun l => funext fun j => ?_)
        · simp [Equiv.symm_apply_apply]
        · simp [Equiv.symm_apply_apply] }
  -- Uncompressed linear maps on (E, R) = eUnc v:
  -- N_i(v) = ∑_l α_{i, l} E_l
  let N_i : User U V → (Fin D → Fq) →ₗ[Fq] (Fin L → Fq) := fun i =>
    { toFun := fun v t => ∑ l : Fin p, enc2.α i l * (eUnc v).1 l t
      map_add' := fun v₁ v₂ => by funext t; simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext t; simp [map_smul, Finset.mul_sum, mul_left_comm] }
  let N_sum : Finset (User U V) → (Fin D → Fq) →ₗ[Fq] (Fin L → Fq) := fun S =>
    ∑ i ∈ S, N_i i
  let R_sum : Finset (User U V) → (Fin D → Fq) →ₗ[Fq] (Fin T → Fq) := fun S =>
    { toFun := fun v j => ∑ l : Fin p, (∑ i ∈ S, enc2.α i l) * (eUnc v).2 l j
      map_add' := fun v₁ v₂ => by funext j; simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext j; simp [map_smul, Finset.mul_sum, mul_left_comm] }
  -- Layer-1 single-user evaluation A_i(E) and B_i(R):
  let evalA_i : User U V → (Fin L → Fq) →ₗ[Fq] Fq := fun i =>
    { toFun := fun E =>
        ∑ t : Fin m, (enc1.β i.2) ^ (b + t.1) *
          ∑ l : Fin L, enc1.G i.1 t ⟨l.1, by omega⟩ * E l
      map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c _ => by simp [Finset.mul_sum, mul_left_comm] }
  let evalB_i : User U V → (Fin T → Fq) →ₗ[Fq] Fq := fun i =>
    { toFun := fun R =>
        let noise := enc1.Ψ.mulVec R
        (∑ t : Fin b, (enc1.β i.2) ^ t.1 * noise ⟨i.1.1 * b + t.1, by
            have : i.1.1 + 1 ≤ U := i.1.2
            have : (i.1.1 + 1) * b ≤ U * b := Nat.mul_le_mul_right b this
            rw [Nat.add_mul, one_mul] at this; omega⟩) +
        (∑ t : Fin m, (enc1.β i.2) ^ (b + t.1) *
          ∑ j : Fin s, enc1.G i.1 t ⟨L + j.1, by omega⟩ * noise ⟨U * b + j.1, by omega⟩)
      map_add' := fun R₁ R₂ => by
        simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c R => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => by ring
        · refine Finset.sum_congr rfl fun t _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring }
  -- Q_{i, l}(v) = evalA_i(E_l) + evalB_i(R_l):
  let Q_i : User U V → (Fin D → Fq) →ₗ[Fq] (Fin p → Fq) := fun i =>
    { toFun := fun v l => evalA_i i ((eUnc v).1 l) + evalB_i i ((eUnc v).2 l)
      map_add' := fun v₁ v₂ => by funext l; simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun c v => by funext l; simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  -- Relay polynomial coefficient map P_{A, u₀}(v) ∈ Fin V₀ → Fq:
  let P_poly : Finset (User U V) → Fin U → (Fin D → Fq) →ₗ[Fq] (Fin V₀ → Fq) := fun A u₀ =>
    { toFun := fun v t =>
        let noise := enc1.Ψ.mulVec (R_sum A v)
        if ht : t.1 < b then
          noise ⟨u₀.1 * b + t.1, by
            have : u₀.1 + 1 ≤ U := u₀.2
            have : (u₀.1 + 1) * b ≤ U * b := Nat.mul_le_mul_right b this
            rw [Nat.add_mul, one_mul] at this; omega⟩
        else
          let j : Fin m := ⟨t.1 - b, by omega⟩
          (∑ l : Fin L, enc1.G u₀ j ⟨l.1, by omega⟩ * N_sum A v l) +
          (∑ k : Fin s, enc1.G u₀ j ⟨L + k.1, by omega⟩ * noise ⟨U * b + k.1, by omega⟩)
      map_add' := fun v₁ v₂ => by
        funext t; simp only [Pi.add_apply]; split_ifs
        · simp only [map_add, Matrix.mulVec_add, Pi.add_apply]
        · simp only [map_add, Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c v => by
        funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
        · simp only [map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        · simp only [map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring }
  -- Key identity: ∑_l (∑_{i' ∈ A} α_{i', l}) * Q_{(u₀, v), l}(x) = ∑_t (β v)^t * P_poly A u₀ x t!
  have hQ_eq_P : ∀ (A : Finset (User U V)) (u₀ : Fin U) (v : Fin V) (x : Fin D → Fq),
      ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * Q_i (u₀, v) x l =
        ∑ t : Fin V₀, (enc1.β v) ^ t.1 * P_poly A u₀ x t := by
    intro A u₀ v x
    have hL1 : ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * evalA_i (u₀, v) ((eUnc x).1 l) =
        evalA_i (u₀, v) (N_sum A x) := by
      have hN : N_sum A x = ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) • (eUnc x).1 l := by
        funext t
        simp only [N_sum, LinearMap.sum_apply, Finset.sum_apply, N_i, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hN, map_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
    have hL2 : ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * evalB_i (u₀, v) ((eUnc x).2 l) =
        evalB_i (u₀, v) (R_sum A x) := by
      have hR : R_sum A x = ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) • (eUnc x).2 l := by
        funext j; simp [R_sum, Finset.sum_apply, smul_eq_mul]
      rw [hR, map_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
    have hLHS : ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * Q_i (u₀, v) x l =
        evalA_i (u₀, v) (N_sum A x) + evalB_i (u₀, v) (R_sum A x) := by
      simp_rw [Q_i, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib, hL1, hL2]
    rw [hLHS]
    -- Split ∑_{t : Fin V₀} into t < b and b ≤ t (using V₀ = b + m):
    have hV0_eq : V₀ = b + m := by omega
    let eBM : Fin b ⊕ Fin m ≃ Fin V₀ := finSumFinEquiv.trans (finCongr hV0_eq.symm)
    rw [← Fintype.sum_equiv eBM (fun z => (enc1.β v) ^ (eBM z).1 * P_poly A u₀ x (eBM z)) _ (fun _ => rfl),
      Fintype.sum_sum_type]
    have hpart1 : ∑ t : Fin b, (enc1.β v) ^ (eBM (Sum.inl t)).1 * P_poly A u₀ x (eBM (Sum.inl t)) =
        ∑ t : Fin b, (enc1.β v) ^ t.1 * (enc1.Ψ.mulVec (R_sum A x)) ⟨u₀.1 * b + t.1, by
          have : u₀.1 + 1 ≤ U := u₀.2
          have : (u₀.1 + 1) * b ≤ U * b := Nat.mul_le_mul_right b this
          rw [Nat.add_mul, one_mul] at this; omega⟩ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hv1 : (eBM (Sum.inl t)).1 = t.1 := by simp [eBM]
      simp only [P_poly, LinearMap.coe_mk, AddHom.coe_mk, hv1, t.2, ↓reduceDIte]
    have hpart2 : ∑ t : Fin m, (enc1.β v) ^ (eBM (Sum.inr t)).1 * P_poly A u₀ x (eBM (Sum.inr t)) =
        evalA_i (u₀, v) (N_sum A x) +
        ∑ t : Fin m, (enc1.β v) ^ (b + t.1) *
          ∑ k : Fin s, enc1.G u₀ t ⟨L + k.1, by omega⟩ * (enc1.Ψ.mulVec (R_sum A x)) ⟨U * b + k.1, by omega⟩ := by
      simp only [evalA_i, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hv2 : (eBM (Sum.inr t)).1 = b + t.1 := by simp [eBM]
      have hnot : ¬ (b + t.1 < b) := by omega
      have hsub : (⟨b + t.1 - b, by rw [Nat.add_sub_cancel_left]; exact t.2⟩ : Fin m) = t := by
        apply Fin.ext; exact Nat.add_sub_cancel_left b t.1
      simp only [P_poly, evalA_i, LinearMap.coe_mk, AddHom.coe_mk, hv2, hnot, ↓reduceDIte, hsub, mul_add]
    rw [hpart1, hpart2]; simp only [evalB_i, LinearMap.coe_mk, AddHom.coe_mk]; ring
  -- Helper linear maps for Tset:
  let N_T : ∀ Tset : Finset (User U V), (Fin D → Fq) →ₗ[Fq] (Tset → Fin L → Fq) := fun Tset =>
    LinearMap.pi fun i => N_i i.1
  let Q_T : ∀ Tset : Finset (User U V), (Fin D → Fq) →ₗ[Fq] (Tset → Fin p → Fq) := fun Tset =>
    LinearMap.pi fun i => Q_i i.1
  -- Rank bound on Q_T Tset: finrank (range (Q_T Tset)) ≤ d_T * p
  let evalB_T : ∀ Tset : Finset (User U V), (Fin T → Fq) →ₗ[Fq] (Tset → Fq) := fun Tset =>
    LinearMap.pi fun i => evalB_i i.1
  let evalA_T : ∀ Tset : Finset (User U V), (Fin L → Fq) →ₗ[Fq] (Tset → Fq) := fun Tset =>
    LinearMap.pi fun i => evalA_i i.1
  have hQ_T_rank : ∀ (Tset : Finset (User U V)) (hcard : Tset.card ≤ T),
      Module.finrank Fq (LinearMap.range (Q_T Tset)) ≤
        Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p := by
    intro Tset hcard
    have hpriv := enc1.hPriv Tset hcard
    -- Swap (Tset → Fin p → Fq) ≃ (Fin p → Tset → Fq)
    let eSwap : (Tset → Fin p → Fq) ≃ₗ[Fq] (Fin p → Tset → Fq) :=
      { toFun := fun f l i => f i l
        invFun := fun g i l => g l i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrange_le : (LinearMap.range (Q_T Tset)).map eSwap.toLinearMap ≤
        Submodule.pi Set.univ (fun _ : Fin p => LinearMap.range (evalB_T Tset)) := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩ l _
      have hA_in : evalA_T Tset ((eUnc v).1 l) ∈ LinearMap.range (evalB_T Tset) :=
        hpriv.2 ⟨(eUnc v).1 l, rfl⟩
      have hB_in : evalB_T Tset ((eUnc v).2 l) ∈ LinearMap.range (evalB_T Tset) :=
        ⟨(eUnc v).2 l, rfl⟩
      exact Submodule.add_mem _ hA_in hB_in
    have hle1 := Submodule.finrank_mono hrange_le
    rw [LinearEquiv.finrank_map_eq] at hle1
    have hpi : Module.finrank Fq (Submodule.pi Set.univ (fun _ : Fin p => LinearMap.range (evalB_T Tset))) =
        Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p := by
      have he : (Submodule.pi Set.univ (fun _ : Fin p => LinearMap.range (evalB_T Tset))) ≃ₗ[Fq]
          (Fin p → LinearMap.range (evalB_T Tset)) :=
        { toFun := fun f l => ⟨f.1 l, f.2 l trivial⟩
          invFun := fun f => ⟨fun l => (f l).1, fun l _ => (f l).2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [he.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    omega
  -- Helper: finrank (ker (evalB_T Tset)) + finrank (range (evalB_T Tset)) = T
  have hB_T_rk_ker : ∀ (Tset : Finset (User U V)),
      Module.finrank Fq (LinearMap.range (evalB_T Tset)) +
        Module.finrank Fq (LinearMap.ker (evalB_T Tset)) = T := fun Tset => by
    have h := LinearMap.finrank_range_add_finrank_ker (evalB_T Tset)
    rwa [Module.finrank_fin_fun] at h
  -- Helper: evalB_T Tset (R_sum A v) = ∑_l α_{A, l} • Q_T Tset v l - evalA_T Tset (N_sum A v)
  have hB_RA_eq : ∀ (Tset A : Finset (User U V)) (v : Fin D → Fq),
      evalB_T Tset (R_sum A v) =
        (fun i => ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * Q_T Tset v i l) - evalA_T Tset (N_sum A v) := by
    intro Tset A v; funext i
    simp only [evalB_T, evalA_T, Q_T, LinearMap.pi_apply, Pi.sub_apply]
    have h1 : ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * evalA_i i.1 ((eUnc v).1 l) =
        evalA_i i.1 (N_sum A v) := by
      have hN : N_sum A v = ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) • (eUnc v).1 l := by
        funext t
        simp only [N_sum, LinearMap.sum_apply, Finset.sum_apply, N_i, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hN, map_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
    have h2 : ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * evalB_i i.1 ((eUnc v).2 l) =
        evalB_i i.1 (R_sum A v) := by
      have hR : R_sum A v = ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) • (eUnc v).2 l := by
        funext j; simp [R_sum, Finset.sum_apply, smul_eq_mul]
      rw [hR, map_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
    simp_rw [Q_i, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib, h1, h2]
    ring
  -- Build the Layer-3 compression family f : ∀ idx : ι_chk, (Fin D → Fq) →ₗ[Fq] E_chk idx
  let J_nc : ι_srv → Finset (Fin U) := fun s =>
    Finset.univ.filter fun u => ¬ (s.1.1.A_u u).image (fun v => (u, v)) ⊆ s.1.2
  let E_chk : ι_chk → Type := fun idx =>
    match idx with
    | Sum.inl s => (J_nc s → Fin L → Fq) × ((s.1.2 → Fin L → Fq) × ((s.1.2 → Fin p → Fq) × (Fin T → Fq)))
    | Sum.inr r => ((cluster r.1.2.2 \ r.1.2.1 : Finset (User U V)) → Fin L → Fq) ×
        ((r.1.2.1 → Fin L → Fq) × ((r.1.2.1 → Fin p → Fq) × (Fin V₀ → Fq)))
  letI : ∀ idx : ι_chk, AddCommGroup (E_chk idx) := fun idx =>
    match idx with | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance
  letI : ∀ idx : ι_chk, Module Fq (E_chk idx) := fun idx =>
    match idx with | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance
  letI : ∀ idx : ι_chk, FiniteDimensional Fq (E_chk idx) := fun idx =>
    match idx with | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance
  let srv_nmask : ∀ s : ι_srv, (Fin D → Fq) →ₗ[Fq] (J_nc s → Fin L → Fq) := fun s =>
    LinearMap.pi fun u => N_sum ((s.1.1.A_u u.1).image fun v => (u.1, v))
  let srv_zextra : ∀ s : ι_srv, (Fin D → Fq) →ₗ[Fq] ((s.1.2 → Fin p → Fq) × (Fin T → Fq)) := fun s =>
    (Q_T s.1.2).prod (R_sum s.1.1.A_set)
  let rel_nmask : ∀ r : ι_rel, (Fin D → Fq) →ₗ[Fq] ((cluster r.1.2.2 \ r.1.2.1 : Finset (User U V)) → Fin L → Fq) :=
    fun r => LinearMap.pi fun i => N_i i.1
  let rel_zextra : ∀ r : ι_rel, (Fin D → Fq) →ₗ[Fq] ((r.1.2.1 → Fin p → Fq) × (Fin V₀ → Fq)) := fun r =>
    (Q_T r.1.2.1).prod (P_poly r.1.1.A_set r.1.2.2)
  let f_chk : ∀ idx : ι_chk, (Fin D → Fq) →ₗ[Fq] E_chk idx := fun idx =>
    match idx with
    | Sum.inl s => (srv_nmask s).prod ((N_T s.1.2).prod (srv_zextra s))
    | Sum.inr r => (rel_nmask r).prod ((N_T r.1.2.1).prod (rel_zextra r))
  -- Rank bound: finrank (range (f_chk idx)) ≤ Rstar for all idx : ι_chk!
  have hchk_rk : ∀ idx : ι_chk, Module.finrank Fq (LinearMap.range (f_chk idx)) ≤ Rstar := by
    intro idx
    rcases idx with s | r
    · -- Server check: rank ≤ (T + U) * L + d_T * p + (T - d_T) ≤ (T + U) * L + T * p ≤ Rstar
      let P := s.1.1; let Tset := s.1.2; have hTc : Tset.card ≤ T := s.2
      let f1 := (srv_nmask s).prod ((N_T Tset).prod (Q_T Tset))
      let f2 := R_sum P.A_set
      -- Reassociate f_chk (Sum.inl s) ≃ f2.prod f1
      let eAssoc : E_chk (Sum.inl s) ≃ₗ[Fq]
          ((Fin T → Fq) × ((J_nc s → Fin L → Fq) × ((Tset → Fin L → Fq) × (Tset → Fin p → Fq)))) :=
        { toFun := fun x => (x.2.2.2, (x.1, (x.2.1, x.2.2.1)))
          invFun := fun y => (y.2.1, (y.2.2.1, (y.2.2.2, y.1)))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq_rk : Module.finrank Fq (LinearMap.range (f_chk (Sum.inl s))) =
          Module.finrank Fq (LinearMap.range (f2.prod f1)) := by
        have h1 : LinearMap.range (f2.prod f1) = (LinearMap.range (f_chk (Sum.inl s))).map eAssoc.toLinearMap := by
          ext y; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
          exact ⟨fun ⟨v, hv⟩ => ⟨f_chk (Sum.inl s) v, ⟨v, rfl⟩, hv⟩,
                 fun ⟨_, ⟨v, rfl⟩, hv⟩ => ⟨v, hv⟩⟩
        rw [h1, LinearEquiv.finrank_map_eq]
      rw [heq_rk, ← finrank_ker_map_add_finrank_range f2 f1]
      -- Bound 1: map f2 (ker f1) ≤ ker (evalB_T Tset)
      have hker_le : (LinearMap.ker f1).map f2 ≤ LinearMap.ker (evalB_T Tset) := by
        rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hv
        rw [LinearMap.mem_ker]
        have hv1 : srv_nmask s v = 0 := (Prod.mk.inj hv).1
        have hv2 : N_T Tset v = 0 := (Prod.mk.inj (Prod.mk.inj hv).2).1
        have hv3 : Q_T Tset v = 0 := (Prod.mk.inj (Prod.mk.inj hv).2).2
        have hNA0 : N_sum P.A_set v = 0 := by
          have hA_part : P.A_set = P.B.biUnion (fun u => (P.A_u u).image (fun w => (u, w))) := by
            ext ⟨u, w⟩; simp only [AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨hu, hw⟩ => ⟨u, hu, w, hw, rfl, rfl⟩, by rintro ⟨_, hu, _, hw, rfl, rfl⟩; exact ⟨hu, hw⟩⟩
          rw [hA_part]; dsimp only [N_sum]
          rw [Finset.sum_biUnion (fun u₁ _ u₂ _ hne => by
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm)]
          simp only [LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases huJ : u ∈ J_nc s
          · have h := congr_fun hv1 ⟨u, huJ⟩
            simpa only [srv_nmask, N_sum, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply] using h
          · have hsub : (P.A_u u).image (fun w => (u, w)) ⊆ Tset := by
              simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huJ; exact huJ
            exact Finset.sum_eq_zero fun i hi => congr_fun hv2 ⟨i, hsub hi⟩
        rw [hB_RA_eq Tset P.A_set v, hNA0, map_zero, sub_zero]
        funext i; exact Finset.sum_eq_zero fun l _ => by
          have : Q_T Tset v i l = 0 := congr_fun (congr_fun hv3 i) l
          rw [this, mul_zero]
      have h1_le : Module.finrank Fq ((LinearMap.ker f1).map f2) ≤
          Module.finrank Fq (LinearMap.ker (evalB_T Tset)) := Submodule.finrank_mono hker_le
      -- Bound 2: finrank (range f1) ≤ (U + T) * L + finrank (range (evalB_T Tset)) * p
      have h2_le : Module.finrank Fq (LinearMap.range f1) ≤
          (T + U) * L + Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p := by
        have hp1 : Module.finrank Fq (LinearMap.range f1) ≤
            Module.finrank Fq (LinearMap.range (srv_nmask s)) +
              Module.finrank Fq (LinearMap.range ((N_T Tset).prod (Q_T Tset))) :=
          finrank_range_prod_le (srv_nmask s) ((N_T Tset).prod (Q_T Tset))
        have hp2 := finrank_range_prod_le (N_T Tset) (Q_T Tset)
        have ha1 : Module.finrank Fq (LinearMap.range (srv_nmask s)) ≤ U * L := by
          calc Module.finrank Fq (LinearMap.range (srv_nmask s))
              ≤ Module.finrank Fq (J_nc s → Fin L → Fq) := Submodule.finrank_le _
            _ = (J_nc s).card * L := by
                simp only [Module.finrank_pi_fintype, Module.finrank_fin_fun Fq, Finset.sum_const,
                  Finset.card_univ, Fintype.card_coe, smul_eq_mul]
            _ ≤ U * L := by
                apply Nat.mul_le_mul_right L
                have hle : (J_nc s).card ≤ Fintype.card (Fin U) := Finset.card_le_univ (J_nc s)
                rwa [Fintype.card_fin] at hle
        have ha2 : Module.finrank Fq (LinearMap.range (N_T Tset)) ≤ T * L := by
          calc Module.finrank Fq (LinearMap.range (N_T Tset))
              ≤ Module.finrank Fq (Tset → Fin L → Fq) := Submodule.finrank_le _
            _ = Tset.card * L := by
                simp only [Module.finrank_pi_fintype, Module.finrank_fin_fun Fq, Finset.sum_const,
                  Finset.card_univ, Fintype.card_coe, smul_eq_mul]
            _ ≤ T * L := Nat.mul_le_mul_right L hTc
        have ha3 := hQ_T_rank Tset hTc
        rw [Nat.add_mul]; omega
      have hBT := hB_T_rk_ker Tset
      have hd_le_T : Module.finrank Fq (LinearMap.range (evalB_T Tset)) ≤ T := by omega
      have hmul_le : Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p +
          Module.finrank Fq (LinearMap.ker (evalB_T Tset)) ≤ T * p := by
        have h1 : (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * 1 ≤
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * (p - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p +
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * p = T * p := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hd_le_T]
        have h3 : (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * (p - 1) +
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) =
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * p := by
          have : (p - 1) + 1 = p := by omega
          calc _ = (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * ((p - 1) + 1) := by
                rw [Nat.mul_add, mul_one]
            _ = _ := by rw [this]
        omega
      exact le_trans (by omega) (le_max_left _ _)
    · -- Relay check: rank ≤ (T + V) * L + d_T * p + min V₀ L + (T - d_T) ≤ Rstar
      let P := r.1.1; let Tset := r.1.2.1; let u₀ := r.1.2.2; have hTc : Tset.card ≤ T := r.2
      let f1 := (rel_nmask r).prod ((N_T Tset).prod (Q_T Tset))
      let f2 := P_poly P.A_set u₀
      let eAssoc : E_chk (Sum.inr r) ≃ₗ[Fq]
          ((Fin V₀ → Fq) × (((cluster u₀ \ Tset : Finset (User U V)) → Fin L → Fq) ×
            ((Tset → Fin L → Fq) × (Tset → Fin p → Fq)))) :=
        { toFun := fun x => (x.2.2.2, (x.1, (x.2.1, x.2.2.1)))
          invFun := fun y => (y.2.1, (y.2.2.1, (y.2.2.2, y.1)))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq_rk : Module.finrank Fq (LinearMap.range (f_chk (Sum.inr r))) =
          Module.finrank Fq (LinearMap.range (f2.prod f1)) := by
        have h1 : LinearMap.range (f2.prod f1) = (LinearMap.range (f_chk (Sum.inr r))).map eAssoc.toLinearMap := by
          ext y; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
          exact ⟨fun ⟨v, hv⟩ => ⟨f_chk (Sum.inr r) v, ⟨v, rfl⟩, hv⟩,
                 fun ⟨_, ⟨v, rfl⟩, hv⟩ => ⟨v, hv⟩⟩
        rw [h1, LinearEquiv.finrank_map_eq]
      rw [heq_rk, ← finrank_ker_map_add_finrank_range f2 f1]
      -- Bound 1: finrank (map f2 (ker f1)) ≤ min V₀ L + finrank (ker (evalB_T Tset))
      have h1_le : Module.finrank Fq ((LinearMap.ker f1).map f2) ≤
          min V₀ L + Module.finrank Fq (LinearMap.ker (evalB_T Tset)) := by
        have hb1 : Module.finrank Fq ((LinearMap.ker f1).map f2) ≤ V₀ := by
          calc _ ≤ Module.finrank Fq (Fin V₀ → Fq) := Submodule.finrank_le _
            _ = V₀ := Module.finrank_fin_fun Fq
        -- Also f2 factors through (N_sum P.A_set, R_sum P.A_set), whose image on ker f1 has dim ≤ L + finrank (ker evalB_T)!
        let fNR : (Fin D → Fq) →ₗ[Fq] ((Fin L → Fq) × (Fin T → Fq)) :=
          (N_sum P.A_set).prod (R_sum P.A_set)
        let gP : ((Fin L → Fq) × (Fin T → Fq)) →ₗ[Fq] (Fin V₀ → Fq) :=
          { toFun := fun pair t =>
              let noise := enc1.Ψ.mulVec pair.2
              if ht : t.1 < b then
                noise ⟨u₀.1 * b + t.1, by
                  have : u₀.1 + 1 ≤ U := u₀.2
                  have : (u₀.1 + 1) * b ≤ U * b := Nat.mul_le_mul_right b this
                  rw [Nat.add_mul, one_mul] at this; omega⟩
              else
                let j : Fin m := ⟨t.1 - b, by omega⟩
                (∑ l : Fin L, enc1.G u₀ j ⟨l.1, by omega⟩ * pair.1 l) +
                (∑ k : Fin s, enc1.G u₀ j ⟨L + k.1, by omega⟩ * noise ⟨U * b + k.1, by omega⟩)
            map_add' := fun p₁ p₂ => by
              funext t; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs
              · simp only [Matrix.mulVec_add, Pi.add_apply]
              · simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
            map_smul' := fun c p₁ => by
              funext t; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; split_ifs
              · simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              · simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring }
        have hf2_eq : f2 = gP.comp fNR := rfl
        have hb2 : Module.finrank Fq ((LinearMap.ker f1).map f2) ≤
            L + Module.finrank Fq (LinearMap.ker (evalB_T Tset)) := by
          rw [hf2_eq, Submodule.map_comp]
          refine le_trans (Submodule.finrank_map_le gP _) ?_
          -- finrank (map fNR (ker f1)) ≤ L + finrank (ker evalB_T):
          let g1 : (LinearMap.ker f1) →ₗ[Fq] (Fin L → Fq) := (N_sum P.A_set).comp (LinearMap.ker f1).subtype
          let g2 : (LinearMap.ker f1) →ₗ[Fq] (Fin T → Fq) := (R_sum P.A_set).comp (LinearMap.ker f1).subtype
          have hmap_eq : (LinearMap.ker f1).map fNR =
              (LinearMap.range (g2.prod g1)).map (LinearEquiv.prodComm Fq _ _).toLinearMap := by
            ext ⟨a, b'⟩
            simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
              LinearEquiv.prodComm_apply, Prod.swap, Prod.mk.injEq]
            constructor
            · rintro ⟨v, hv, h⟩
              exact ⟨(R_sum P.A_set v, N_sum P.A_set v), ⟨⟨v, hv⟩, rfl⟩, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
            · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, h1, h2⟩
              exact ⟨v, hv, Prod.ext h1 h2⟩
          rw [hmap_eq, LinearEquiv.finrank_map_eq, ← finrank_ker_map_add_finrank_range g2 g1]
          have hg1_le : Module.finrank Fq (LinearMap.range g1) ≤ L := by
            calc _ ≤ Module.finrank Fq (Fin L → Fq) := Submodule.finrank_le _
              _ = L := Module.finrank_fin_fun Fq
          have hg2_le : Module.finrank Fq ((LinearMap.ker g1).map g2) ≤
              Module.finrank Fq (LinearMap.ker (evalB_T Tset)) := by
            apply Submodule.finrank_mono
            rintro _ ⟨⟨v, hv1⟩, hvg1, rfl⟩
            change f1 v = 0 at hv1
            change N_sum P.A_set v = 0 at hvg1
            change evalB_T Tset (R_sum P.A_set v) = 0
            have hv3 : Q_T Tset v = 0 := (Prod.mk.inj (Prod.mk.inj hv1).2).2
            rw [hB_RA_eq Tset P.A_set v, hvg1, map_zero, sub_zero]
            funext i; exact Finset.sum_eq_zero fun l _ => by
              have : Q_T Tset v i l = 0 := congr_fun (congr_fun hv3 i) l
              rw [this, mul_zero]
          omega
        exact le_trans (le_min hb1 hb2) (by omega)
      -- Bound 2: finrank (range f1) ≤ (T + V) * L + finrank (range (evalB_T Tset)) * p
      have h2_le : Module.finrank Fq (LinearMap.range f1) ≤
          (T + V) * L + Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p := by
        have hp1 : Module.finrank Fq (LinearMap.range f1) ≤
            Module.finrank Fq (LinearMap.range (rel_nmask r)) +
              Module.finrank Fq (LinearMap.range ((N_T Tset).prod (Q_T Tset))) :=
          finrank_range_prod_le (rel_nmask r) ((N_T Tset).prod (Q_T Tset))
        have hp2 := finrank_range_prod_le (N_T Tset) (Q_T Tset)
        have ha1 : Module.finrank Fq (LinearMap.range (rel_nmask r)) ≤ V * L := by
          calc _ ≤ Module.finrank Fq ((cluster u₀ \ Tset : Finset (User U V)) → Fin L → Fq) := Submodule.finrank_le _
            _ = (cluster u₀ \ Tset : Finset (User U V)).card * L := by
                simp only [Module.finrank_pi_fintype, Module.finrank_fin_fun Fq, Finset.sum_const,
                  Finset.card_univ, Fintype.card_coe, smul_eq_mul]
            _ ≤ V * L := by
                apply Nat.mul_le_mul_right L
                have hcl : (cluster u₀ : Finset (User U V)).card = V := by
                  unfold cluster
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                    Finset.card_univ, Fintype.card_fin]
                exact le_trans (Finset.card_le_card Finset.sdiff_subset) (le_of_eq hcl)
        have ha2 : Module.finrank Fq (LinearMap.range (N_T Tset)) ≤ T * L := by
          calc _ ≤ Module.finrank Fq (Tset → Fin L → Fq) := Submodule.finrank_le _
            _ = Tset.card * L := by
                simp only [Module.finrank_pi_fintype, Module.finrank_fin_fun Fq, Finset.sum_const,
                  Finset.card_univ, Fintype.card_coe, smul_eq_mul]
            _ ≤ T * L := Nat.mul_le_mul_right L hTc
        have ha3 := hQ_T_rank Tset hTc
        rw [Nat.add_mul]; omega
      have hBT := hB_T_rk_ker Tset
      have hd_le_T : Module.finrank Fq (LinearMap.range (evalB_T Tset)) ≤ T := by omega
      have hmul_le : Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p +
          Module.finrank Fq (LinearMap.ker (evalB_T Tset)) ≤ T * p := by
        have h1 : (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * 1 ≤
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * (p - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : Module.finrank Fq (LinearMap.range (evalB_T Tset)) * p +
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * p = T * p := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hd_le_T]
        have h3 : (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * (p - 1) +
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) =
            (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * p := by
          have : (p - 1) + 1 = p := by omega
          calc _ = (T - Module.finrank Fq (LinearMap.range (evalB_T Tset))) * ((p - 1) + 1) := by
                rw [Nat.mul_add, mul_one]
            _ = _ := by rw [this]
        omega
      exact le_trans (by omega) (le_max_right _ _)
  -- Apply Layer 3 simultaneous rank-preserving compression!
  obtain ⟨Φ, hΦ⟩ := exists_simultaneous_rank_preserving_compression E_chk f_chk hchk_rk (by omega)
  -- Build the Scheme!
  -- When T = 0, drop coordinate 0 of Q_i (recoverable from N_i and Q_i 1..p-1 via α_{i, 0} ≠ 0!).
  let pZ := p - if T = 0 then 1 else 0
  have hQ0_rec : T = 0 → ∀ (i : User U V) (v : Fin D → Fq),
      Q_i i v ⟨0, hp_pos⟩ =
        (enc2.α i ⟨0, hp_pos⟩)⁻¹ *
          (evalA_i i (N_i i v) - ∑ l ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), enc2.α i l * Q_i i v l) := by
    intro hT0 i v
    have hB0 : ∀ R : Fin T → Fq, evalB_i i R = 0 := fun R => by
      subst hT0
      have hR0 : R = 0 := funext fun j => Fin.elim0 j
      rw [hR0, map_zero]
    have hQ_eqA : ∀ l : Fin p, Q_i i v l = evalA_i i ((eUnc v).1 l) := fun l => by
      simp only [Q_i, LinearMap.coe_mk, AddHom.coe_mk, hB0, add_zero]
    have hN_eq : N_i i v = ∑ l : Fin p, enc2.α i l • (eUnc v).1 l := by
      funext t; simp [N_i, Finset.sum_apply, smul_eq_mul]
    have hAN : evalA_i i (N_i i v) = ∑ l : Fin p, enc2.α i l * Q_i i v l := by
      rw [hN_eq, map_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, hQ_eqA l]
    rw [hAN, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)), add_sub_cancel_right]
    have hnz := enc2.h_nz i hp_pos
    rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  -- Reconstruct full Q_i from compressed Z_i = (N_i, Q_i_short):
  let recQ : User U V → ((Fin L → Fq) × (Fin pZ → Fq)) → (Fin p → Fq) := fun i z l =>
    if hT0 : T = 0 then
      if hl : l.1 = 0 then
        (enc2.α i ⟨0, hp_pos⟩)⁻¹ *
          (evalA_i i z.1 - ∑ l' : Fin pZ, enc2.α i ⟨l'.1 + 1, by
            have hpZ : pZ = p - 1 := by simp [pZ, hT0]
            omega⟩ * z.2 l')
      else
        z.2 ⟨l.1 - 1, by have hpZ : pZ = p - 1 := by simp [pZ, hT0]
                         omega⟩
    else
      z.2 ⟨l.1, by have hpZ : pZ = p := by simp [pZ, hT0]
                   omega⟩
  let keyAssignFn : User U V → (Fin Rstar → Fq) → ((Fin L → Fq) × (Fin pZ → Fq)) := fun i z =>
    (N_i i (Φ z), fun j =>
      if hT0 : T = 0 then Q_i i (Φ z) ⟨j.1 + 1, by have hpZ : pZ = p - 1 := by simp [pZ, hT0]
                                                   omega⟩
      else Q_i i (Φ z) ⟨j.1, by have hpZ : pZ = p := by simp [pZ, hT0]
                                omega⟩)
  have hrecQ_eq : ∀ (i : User U V) (z : Fin Rstar → Fq), recQ i (keyAssignFn i z) = Q_i i (Φ z) := by
    intro i z; funext l
    by_cases hT0 : T = 0
    · simp only [recQ, hT0, ↓reduceDIte]
      by_cases hl : l.1 = 0
      · simp only [hl, ↓reduceDIte]
        have hl0 : l = ⟨0, hp_pos⟩ := Fin.ext hl
        rw [hl0, hQ0_rec hT0 i (Φ z)]
        congr 2
        let eShift : Fin pZ ≃ (Finset.univ.erase (⟨0, hp_pos⟩ : Fin p)) :=
          { toFun := fun j => ⟨⟨j.1 + 1, by have hpZ : pZ = p - 1 := by simp [pZ, hT0]
                                            omega⟩,
              Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩
            invFun := fun k => ⟨k.1.1 - 1, by
              have hne : k.1.1 ≠ 0 := fun h => (Finset.mem_erase.mp k.2).1 (Fin.ext h)
              have hpZ : pZ = p - 1 := by simp [pZ, hT0]
              omega⟩
            left_inv := fun j => by apply Fin.ext; simp
            right_inv := fun k => by
              have hne : k.1.1 ≠ 0 := fun h => (Finset.mem_erase.mp k.2).1 (Fin.ext h)
              apply Subtype.ext; apply Fin.ext; simp; omega }
        rw [← Finset.sum_attach (Finset.univ.erase (⟨0, hp_pos⟩ : Fin p))]
        exact Fintype.sum_equiv eShift (fun j => enc2.α i ⟨j.1 + 1, by
            have hpZ : pZ = p - 1 := by simp [pZ, hT0]
            omega⟩ * (keyAssignFn i z).2 j) _
          (fun j => by simp [eShift, keyAssignFn, hT0])
      · simp only [hl, ↓reduceDIte, keyAssignFn, hT0]
        have hl' : (⟨l.1 - 1 + 1, by omega⟩ : Fin p) = l := Fin.ext (by dsimp only; omega)
        exact congrArg (Q_i i (Φ z)) hl'
    · simp only [recQ, keyAssignFn, hT0, ↓reduceDIte, Fin.eta]
  -- Vandermonde decoder for any C : Finset (Fin V) with V₀ ≤ C.card (picks a V₀-subset C' ⊆ C!):
  let vDec : ∀ C : Finset (Fin V), (C → Fq) → (Fin V₀ → Fq) := fun C xs =>
    if hC : V₀ ≤ C.card then
      let C' := (Finset.exists_subset_card_eq hC).choose
      let hC' := (Finset.exists_subset_card_eq hC).choose_spec
      (exists_vandermonde_decoder enc1.β enc1.hβ_inj C' hC'.2).choose (fun v => xs ⟨v.1, hC'.1 v.2⟩)
    else fun _ => 0
  have hvDec_spec : ∀ (C : Finset (Fin V)) (hC : V₀ ≤ C.card) (c : Fin V₀ → Fq),
      vDec C (fun v => ∑ t : Fin V₀, (enc1.β v.1) ^ t.1 * c t) = c := fun C hC c => by
    simp only [vDec, hC, ↓reduceDIte]
    exact (exists_vandermonde_decoder enc1.β enc1.hβ_inj
      (Finset.exists_subset_card_eq hC).choose (Finset.exists_subset_card_eq hC).choose_spec.2).choose_spec c
  -- Assemble Scheme S:
  let S : Scheme U U₀ V V₀ T :=
    { Fq := Fq
      L := L
      hL := hL_pos
      ZSigmaType := Fin Rstar → Fq
      ZType := fun _ => (Fin L → Fq) × (Fin pZ → Fq)
      X1Type := Fin L → Fq
      Y1Type := Fin L → Fq
      X2Type := Fq
      Y2Type := Fin m → Fq
      P_Z := ProbDist.uniform
      keyAssign := keyAssignFn
      f1 := fun _ W z => W + z.1
      g1 := fun _ _ xs => ∑ v : _, xs v
      f2 := fun i _ z A => ∑ l : Fin p, (∑ i' ∈ A, enc2.α i' l) * recQ i z l
      g2 := fun _ C _ xs => fun j => vDec C xs ⟨b + j.1, by omega⟩ }
  -- Prove S.IsValid!
  have hval : S.IsValid := by
    refine ⟨?_, ?_, ?_⟩
    · -- 1. Decodability: from (Y1_B P, Y2_D P), recover S_{P.A_set}!
      intro P
      have hY2_eq : ∀ (ω : S.Ω) (u : P.D) (j : Fin m),
          S.Y2_D P ω u j =
            (∑ l : Fin L, enc1.G u.1 j ⟨l.1, by omega⟩ * N_sum P.A_set (Φ ω.2) l) +
            (∑ k : Fin s, enc1.G u.1 j ⟨L + k.1, by omega⟩ * (enc1.Ψ.mulVec (R_sum P.A_set (Φ ω.2))) ⟨U * b + k.1, by omega⟩) := by
        intro ω u j
        have huB : u.1 ∈ P.B := P.hD_sub u.2
        have hC_card : V₀ ≤ (P.C_u u.1).card := P.hC_card u.1 huB
        have hxs : (fun v : P.C_u u.1 => S.X2_rv (u.1, v.1) P.A_set ω) =
            (fun v : P.C_u u.1 => ∑ t : Fin V₀, (enc1.β v.1) ^ t.1 * P_poly P.A_set u.1 (Φ ω.2) t) := by
          funext v
          change ∑ l : Fin p, (∑ i' ∈ P.A_set, enc2.α i' l) * recQ (u.1, v.1) (keyAssignFn (u.1, v.1) ω.2) l = _
          rw [hrecQ_eq (u.1, v.1) ω.2]
          exact hQ_eq_P P.A_set u.1 v.1 (Φ ω.2)
        have hdec_u : S.Y2_D P ω u j = P_poly P.A_set u.1 (Φ ω.2) ⟨b + j.1, by omega⟩ := by
          change vDec (P.C_u u.1) (fun v : P.C_u u.1 => S.X2_rv (u.1, v.1) P.A_set ω) ⟨b + j.1, by omega⟩ = _
          rw [hxs, hvDec_spec (P.C_u u.1) hC_card]
        rw [hdec_u]
        have hnot : ¬ (b + j.1 < b) := by omega
        have hsub : (⟨b + j.1 - b, by omega⟩ : Fin m) = j := by apply Fin.ext; dsimp only; omega
        simp only [P_poly, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte, hsub]
      -- Pick a U₀-subset D' ⊆ P.D and apply enc1.hMDS!
      obtain ⟨D', hD'_sub, hD'_card⟩ := Finset.exists_subset_card_eq P.hD_card
      let eD : Fin U₀ ≃ D' := (Finset.equivFinOfCardEq hD'_card).symm
      let eRow : Fin (U₀ * m) ≃ Fin U₀ × Fin m := finProdFinEquiv.symm
      let M_D : Matrix (Fin (U₀ * m)) (Fin (L + s)) Fq := fun r k => enc1.G (eD (eRow r).1).1 (eRow r).2 k
      have hMD_rank : Module.finrank Fq (LinearMap.range M_D.mulVecLin) = U₀ * m := enc1.hMDS D' hD'_card
      have hMD_inj : Function.Injective M_D.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        have h1 := LinearMap.finrank_range_add_finrank_ker M_D.mulVecLin
        rw [hMD_rank, Module.finrank_fin_fun] at h1
        have hker0 : Module.finrank Fq (LinearMap.ker M_D.mulVecLin) = 0 := by omega
        have hbot : LinearMap.ker M_D.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
        intro x hx; rw [hbot] at hx; exact hx
      have hMD_surj : Function.Surjective M_D.mulVecLin := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [hMD_rank, Module.finrank_fin_fun]
      let eMD : (Fin (L + s) → Fq) ≃ₗ[Fq] (Fin (U₀ * m) → Fq) :=
        LinearEquiv.ofBijective M_D.mulVecLin ⟨hMD_inj, hMD_surj⟩
      let decFn : ((∀ _ : P.B, Fin L → Fq) × (∀ _ : P.D, Fin m → Fq)) → (Fin L → Fq) := fun pair l =>
        (∑ u : P.B, pair.1 u l) -
          (eMD.symm (fun r => pair.2 ⟨(eD (eRow r).1).1, hD'_sub (eD (eRow r).1).2⟩ (eRow r).2)) ⟨l.1, by omega⟩
      refine rvHc_eq_zero_of_det S.dist (S.sumSet P.A_set) (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) decFn fun ω => ?_
      let vec : Fin (L + s) → Fq := fun k =>
        if hk : k.1 < L then N_sum P.A_set (Φ ω.2) ⟨k.1, hk⟩
        else (enc1.Ψ.mulVec (R_sum P.A_set (Φ ω.2))) ⟨U * b + (k.1 - L), by omega⟩
      have hvec_eq : eMD vec = fun r => S.Y2_D P ω ⟨(eD (eRow r).1).1, hD'_sub (eD (eRow r).1).2⟩ (eRow r).2 := by
        funext r
        rw [hY2_eq ω ⟨(eD (eRow r).1).1, hD'_sub (eD (eRow r).1).2⟩ (eRow r).2]
        change ∑ k : Fin (L + s), M_D r k * vec k = _
        rw [← Fintype.sum_equiv (finSumFinEquiv (m := L) (n := s))
          (fun z => M_D r (finSumFinEquiv z) * vec (finSumFinEquiv z)) _ (fun _ => rfl),
          Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          simp only [M_D, vec, finSumFinEquiv_apply_left, Fin.val_castAdd, l.2, ↓reduceDIte, Fin.eta]
          rfl
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hnot : ¬ (L + k.1 < L) := by omega
          have hsub : L + k.1 - L = k.1 := by omega
          simp only [M_D, vec, finSumFinEquiv_apply_right, Fin.val_natAdd, hnot, ↓reduceDIte, hsub]
          rfl
      have hNA_rec : ∀ l : Fin L,
          (eMD.symm (fun r => S.Y2_D P ω ⟨(eD (eRow r).1).1, hD'_sub (eD (eRow r).1).2⟩ (eRow r).2)) ⟨l.1, by omega⟩ =
            N_sum P.A_set (Φ ω.2) l := fun l => by
        rw [← hvec_eq, LinearEquiv.symm_apply_apply]
        simp only [vec, l.2, ↓reduceDIte, Fin.eta]
      funext l
      simp only [decFn, hNA_rec l, Scheme.sumSet]
      have hY1_sum : ∑ u : P.B, S.Y1_B P ω u l =
          (∑ i ∈ P.A_set, ω.1 i l) + N_sum P.A_set (Φ ω.2) l := by
        have hA_part : P.A_set = P.B.biUnion (fun u => (P.A_u u).image (fun w => (u, w))) := by
          ext ⟨u, w⟩; simp only [AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨hu, hw⟩ => ⟨u, hu, w, hw, rfl, rfl⟩, fun ⟨_, hu, _, hw, h1, h2⟩ => ⟨h1 ▸ hu, by subst h1; subst h2; exact hw⟩⟩
        rw [hA_part]; dsimp only [N_sum]
        have hdisj : (P.B : Set (Fin U)).PairwiseDisjoint (fun u => (P.A_u u).image (fun w => (u, w))) :=
          fun u₁ _ u₂ _ hne => by
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
        rw [Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
        simp only [LinearMap.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
        rw [← Finset.sum_attach P.B]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Scheme.Y1_B, Scheme.Y1_rv, Scheme.X1_rv, S, Finset.sum_apply, Pi.add_apply]
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), ← Finset.sum_attach (P.A_u u.1)]
        rfl
      rw [hY1_sum]; ring
    · -- 2. Server privacy: I(W_{M \ T}; (Y1_all, Y2_D) | S_A, K_T) = 0!
      intro P Tset hTc
      let s_idx : ι_srv := ⟨(P, Tset), hTc⟩
      -- Apply rvIc_linear_additive_mask_zero with:
      -- X = W_{M \ T}, K = (W_T, Z_Σ),
      -- obs(X, K) = (Y1_all_{J_nc}, W_T, N_T, Q_T, R_A),
      -- cond(X, K) = (S_{A \ T}, W_T, N_T, Q_T, R_A) — wait:
      -- Even cleaner: let X = W_{M \ T}, K = Z_Σ (uniform on Fin Rstar → Fq!),
      -- Condition on W_T as well by including W_T in cond (using independence of W_{M\T} and (W_T, Z_Σ))!
      -- Specifically:
      -- Define linear maps on X_vec := (Finset.univ \ Tset → Fin L → Fq) and Z_vec := (Fin Rstar → Fq):
      --   A_cond : X_vec →ₗ (Fin L → Fq), X ↦ ∑_{i ∈ A \ T} X_i
      --   A_obs  : X_vec →ₗ (J_nc s_idx → Fin L → Fq), X ↦ (u ↦ ∑_{v ∈ A_u, (u,v) ∉ T} X_{(u,v)})
      --   B_obs  : Z_vec →ₗ (J_nc s_idx → Fin L → Fq), z ↦ srv_nmask s_idx (Φ z)
      --   C_key  : Z_vec →ₗ ((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin T → Fq))),
      --            z ↦ (N_T Tset (Φ z), (Q_T Tset (Φ z), R_sum P.A_set (Φ z)))
      -- First prove absorption: ∀ δX ∈ ker A_cond, ∃ δz ∈ ker C_key, B_obs δz = -A_obs δX!
      let X_vec := ((Finset.univ \ Tset : Finset (User U V)) → Fin L → Fq)
      let A_cond : X_vec →ₗ[Fq] (Fin L → Fq) :=
        { toFun := fun x l => ∑ i ∈ (P.A_set \ Tset).attach,
            x ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ l
          map_add' := fun _ _ => by funext l; simp only [Pi.add_apply]; exact Finset.sum_add_distrib
          map_smul' := fun _ _ => by funext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact (Finset.mul_sum _ _ _).symm }
      let A_obs : X_vec →ₗ[Fq] (J_nc s_idx → Fin L → Fq) :=
        { toFun := fun x u l =>
            ∑ i ∈ (((P.A_u u.1).image (fun v => (u.1, v))) \ Tset).attach,
              x ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ l
          map_add' := fun _ _ => by funext u l; simp only [Pi.add_apply]; exact Finset.sum_add_distrib
          map_smul' := fun _ _ => by funext u l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact (Finset.mul_sum _ _ _).symm }
      let B_obs : (Fin Rstar → Fq) →ₗ[Fq] (J_nc s_idx → Fin L → Fq) := (srv_nmask s_idx).comp Φ
      let C_key : (Fin Rstar → Fq) →ₗ[Fq] ((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin T → Fq))) :=
        ((N_T Tset).prod (srv_zextra s_idx)).comp Φ
      have habsorb : ∀ x : X_vec, A_cond x = 0 →
          ∃ z : Fin Rstar → Fq, C_key z = 0 ∧ B_obs z = -A_obs x := by
        intro x hx0
        -- Step A: Construct uncompressed v = eUnc.symm (δE, δR) with
        -- N_T Tset v = 0, srv_nmask s_idx v = -A_obs x, Q_T Tset v = 0, R_sum P.A_set v = 0!
        have hli := enc2.h_srv Tset hTc P.A_u P.hA
        let target : (Tset ⊕ J_nc s_idx) → (Fin L → Fq) := Sum.elim (fun _ => 0) (fun u => -(A_obs x u))
        obtain ⟨δE, hδE⟩ := exists_linComb_eq_of_linearIndependent _ hli target
        -- Verify N_sum P.A_set (eUnc.symm (δE, 0)) = 0:
        have hsumE : (fun t => ∑ l : Fin p, (∑ i' ∈ P.A_set, enc2.α i' l) * δE l t) = 0 := by
          have hA_part : P.A_set = P.B.biUnion (fun u => (P.A_u u).image (fun w => (u, w))) := by
            ext ⟨u, w⟩; simp only [AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨hu, hw⟩ => ⟨u, hu, w, hw, rfl, rfl⟩, fun ⟨_, hu, _, hw, h1, h2⟩ => ⟨h1 ▸ hu, by subst h1; subst h2; exact hw⟩⟩
          funext t
          have h1 : ∑ l : Fin p, (∑ i' ∈ P.A_set, enc2.α i' l) * δE l t =
              ∑ u ∈ P.B, ∑ l : Fin p, (∑ v ∈ P.A_u u, enc2.α (u, v) l) * δE l t := by
            rw [hA_part]
            have hdisj : (P.B : Set (Fin U)).PairwiseDisjoint (fun u => (P.A_u u).image (fun w => (u, w))) :=
              fun u₁ _ u₂ _ hne => by
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
                rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hy2 with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm
            simp_rw [Finset.sum_biUnion hdisj, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp_rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          rw [h1]
          have hterm : ∀ u ∈ P.B, ∑ l : Fin p, (∑ v ∈ P.A_u u, enc2.α (u, v) l) * δE l t =
              -(∑ i ∈ (((P.A_u u).image (fun v => (u, v))) \ Tset).attach,
                x ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ t) := by
            intro u _
            by_cases huJ : u ∈ J_nc s_idx
            · exact congr_fun (hδE (Sum.inr ⟨u, huJ⟩)) t
            · have hsub : (P.A_u u).image (fun v => (u, v)) ⊆ Tset := by
                simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huJ; exact huJ
              have hemp : (((P.A_u u).image (fun v => (u, v))) \ Tset).attach = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨i, hi⟩ _
                exact (Finset.mem_sdiff.mp hi).2 (hsub (Finset.mem_sdiff.mp hi).1)
              rw [hemp, Finset.sum_empty, neg_zero]
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun v hv => ?_
              have hiT : (u, v) ∈ Tset := hsub (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
              exact congr_fun (hδE (Sum.inl ⟨(u, v), hiT⟩)) t
          rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
          -- And ∑_{u ∈ P.B} ∑_{i ∈ A_u \ T} x_i = A_cond x t = 0!
          have hsumA : ∑ u ∈ P.B, ∑ i ∈ (((P.A_u u).image (fun v => (u, v))) \ Tset).attach,
              x ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ t = A_cond x t := by
            have hpart : P.A_set \ Tset = P.B.biUnion (fun u => ((P.A_u u).image (fun v => (u, v))) \ Tset) := by
              rw [hA_part]; ext y; simp only [Finset.mem_sdiff, Finset.mem_biUnion]
              exact ⟨fun ⟨⟨u, hu, hi⟩, hn⟩ => ⟨u, hu, hi, hn⟩, fun ⟨u, hu, hi, hn⟩ => ⟨⟨u, hu, hi⟩, hn⟩⟩
            simp only [A_cond, LinearMap.coe_mk, AddHom.coe_mk]
            let g : User U V → Fq := fun i => if h : i ∈ Finset.univ \ Tset then x ⟨i, h⟩ t else 0
            have hL : ∑ u ∈ P.B, ∑ i ∈ (((P.A_u u).image (fun v => (u, v))) \ Tset).attach,
                x ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ t =
                ∑ u ∈ P.B, ∑ i ∈ ((P.A_u u).image (fun v => (u, v))) \ Tset, g i := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_attach (((P.A_u u).image (fun v => (u, v))) \ Tset) g]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [g, (Finset.mem_sdiff.mp i.2).2]
            have hR : ∑ i ∈ (P.A_set \ Tset).attach,
                x ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ t =
                ∑ i ∈ P.A_set \ Tset, g i := by
              rw [← Finset.sum_attach (P.A_set \ Tset) g]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [g, (Finset.mem_sdiff.mp i.2).2]
            rw [hL, hR, hpart, Finset.sum_biUnion]
            intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hy1).1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hy2).1 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
          rw [hsumA, hx0, Pi.zero_apply, neg_zero]
        -- Also α_A ≠ 0 (since |P.A_set| ≥ U₀ * V₀ > T ≥ |Tset|, so P.B ∩ J_nc s_idx is nonempty!):
        have hαA_nz : (fun l : Fin p => ∑ i' ∈ P.A_set, enc2.α i' l) ≠ 0 := by
          have hA_gt_T : Tset.card < P.A_set.card := by
            have h1 : U₀ * V₀ ≤ P.A_set.card := by
              have hA_part : P.A_set = P.B.biUnion (fun u => (P.A_u u).image (fun w => (u, w))) := by
                ext ⟨u, w⟩; simp only [AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
                exact ⟨fun ⟨hu, hw⟩ => ⟨u, hu, w, hw, rfl, rfl⟩, fun ⟨_, hu, _, hw, h1, h2⟩ => ⟨h1 ▸ hu, by subst h1; subst h2; exact hw⟩⟩
              rw [hA_part, Finset.card_biUnion (fun u₁ _ u₂ _ hne => by
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
                rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hy2 with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm)]
              calc U₀ * V₀ ≤ P.B.card * V₀ := Nat.mul_le_mul_right V₀ P.hB
                _ = ∑ _u ∈ P.B, V₀ := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ u ∈ P.B, ((P.A_u u).image (fun w => (u, w))).card := Finset.sum_le_sum fun u _ => by
                    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; exact P.hA u
            have : T < U₀ * V₀ := lt_of_lt_of_le hT (Nat.mul_le_mul_right V₀ (Nat.sub_le _ _))
            omega
          have hnot_sub : ¬ P.A_set ⊆ Tset := fun h => absurd (Finset.card_le_card h) (by omega)
          rw [Finset.not_subset] at hnot_sub
          rcases hnot_sub with ⟨⟨u₀, v₀⟩, hmemA, hnotT⟩
          have hu₀B : u₀ ∈ P.B := (Finset.mem_filter.mp hmemA).2.1
          have hv₀A : v₀ ∈ P.A_u u₀ := (Finset.mem_filter.mp hmemA).2.2
          have hu₀J : u₀ ∈ J_nc s_idx := by
            simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hsub; exact hnotT (hsub (Finset.mem_image.mpr ⟨v₀, hv₀A, rfl⟩))
          intro hzero
          let c : (Tset ⊕ J_nc s_idx) → Fq := Sum.elim
            (fun i => if i.1 ∈ P.A_set ∧ i.1.1 ∉ J_nc s_idx then 1 else 0)
            (fun u => if u.1 ∈ P.B then 1 else 0)
          have hcomb0 : ∑ z : Tset ⊕ J_nc s_idx, c z •
              Sum.elim (fun i : Tset => enc2.α i.1) (fun u : J_nc s_idx => fun l => ∑ v ∈ P.A_u u.1, enc2.α (u.1, v) l) z = 0 := by
            funext l
            rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
            have hA_eq : ∑ i' ∈ P.A_set, enc2.α i' l =
                (∑ i : Tset, c (Sum.inl i) * enc2.α i.1 l) +
                (∑ u : J_nc s_idx, c (Sum.inr u) * ∑ v ∈ P.A_u u.1, enc2.α (u.1, v) l) := by
              have hpart : P.A_set = (P.A_set.filter fun i => i.1 ∉ J_nc s_idx) ∪
                  (P.B ∩ J_nc s_idx).biUnion (fun u => (P.A_u u).image (fun v => (u, v))) := by
                ext ⟨u, v⟩
                simp only [AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_image, Prod.mk.injEq]
                by_cases huJ : u ∈ J_nc s_idx
                · simp only [huJ, not_true_eq_false, and_false, false_or]
                  exact ⟨fun ⟨hu, hv⟩ => ⟨u, ⟨hu, huJ⟩, v, hv, rfl, rfl⟩,
                    fun ⟨_, ⟨hu, _⟩, _, hv, h1, h2⟩ => ⟨h1 ▸ hu, by subst h1; subst h2; exact hv⟩⟩
                · simp only [huJ, not_false_eq_true, and_true]
                  constructor
                  · exact Or.inl
                  · rintro (h | ⟨_, ⟨_, h'⟩, _, _, rfl, _⟩); exact h; exact absurd h' huJ
              have hdisj : Disjoint (P.A_set.filter fun i => i.1 ∉ J_nc s_idx)
                  ((P.B ∩ J_nc s_idx).biUnion (fun u => (P.A_u u).image (fun v => (u, v)))) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                rcases Finset.mem_biUnion.mp hx2 with ⟨u, hu, hxu⟩
                rcases Finset.mem_image.mp hxu with ⟨_, _, rfl⟩
                exact (Finset.mem_filter.mp hx1).2 (Finset.mem_inter.mp hu).2
              rw [hpart, Finset.sum_union hdisj]
              congr 1
              · have hsubT : P.A_set.filter (fun i => i.1 ∉ J_nc s_idx) ⊆ Tset := by
                  intro ⟨u, v⟩ hx
                  have hxA := (Finset.mem_filter.mp hx).1
                  have hnotJ := (Finset.mem_filter.mp hx).2
                  simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotJ
                  exact hnotJ (Finset.mem_image.mpr ⟨v, (Finset.mem_filter.mp hxA).2.2, rfl⟩)
                have hfiltT : Tset.filter (fun i => i ∈ P.A_set ∧ i.1 ∉ J_nc s_idx) =
                    P.A_set.filter (fun i => i.1 ∉ J_nc s_idx) := by
                  ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hsubT (Finset.mem_filter.mpr ⟨h1, h2⟩), h1, h2⟩⟩
                rw [← hfiltT, Finset.sum_filter, ← Finset.sum_attach Tset]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [c, Sum.elim_inl]; split_ifs <;> simp
              · rw [Finset.sum_biUnion (fun u₁ _ u₂ _ hne => by
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
                  rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
                  rcases Finset.mem_image.mp hy2 with ⟨_, _, heq⟩
                  exact hne (Prod.mk.inj heq).1.symm)]
                have hfiltJ : (J_nc s_idx).filter (fun u => u ∈ P.B) = P.B ∩ J_nc s_idx := by
                  ext u; simp [and_comm]
                rw [← hfiltJ, Finset.sum_filter, ← Finset.sum_attach (J_nc s_idx)]
                refine Finset.sum_congr rfl fun u _ => ?_
                simp only [c, Sum.elim_inr]; split_ifs
                · rw [one_mul, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
                · rw [zero_mul]
            have h0l := congr_fun hzero l
            simpa [Finset.sum_apply, smul_eq_mul] using hA_eq.symm.trans h0l
          have hc0 := Fintype.linearIndependent_iff.mp hli c hcomb0 (Sum.inr ⟨u₀, hu₀J⟩)
          simp [c, hu₀B] at hc0
        -- Step B: Construct δR with R_sum = 0 and Q_T = 0!
        have hpriv := enc1.hPriv Tset hTc
        obtain ⟨δR, hsumR, hQ0⟩ := exists_noise_cancel_of_zero_sum (evalA_T Tset) (evalB_T Tset) hpriv.2
          (fun l => ∑ i' ∈ P.A_set, enc2.α i' l) hαA_nz δE hsumE
        let v_unc : Fin D → Fq := eUnc.symm (δE, δR)
        have hv_NT : N_T Tset v_unc = 0 := by
          funext i t
          have h1 : (eUnc v_unc).1 = δE := by simp [v_unc]
          simpa [N_T, N_i, h1, target] using congr_fun (hδE (Sum.inl i)) t
        have hv_QT : Q_T Tset v_unc = 0 := by
          funext i l
          have h1 : (eUnc v_unc).1 = δE := by simp [v_unc]
          have h2 : (eUnc v_unc).2 = δR := by simp [v_unc]
          have hql := congr_fun (hQ0 l) i
          simpa [Q_T, Q_i, evalA_T, evalB_T, h1, h2] using hql
        have hv_RA : R_sum P.A_set v_unc = 0 := by
          funext j
          have h2 : (eUnc v_unc).2 = δR := by simp [v_unc]
          simpa [R_sum, h2] using congr_fun hsumR j
        have hv_nm : srv_nmask s_idx v_unc = -A_obs x := by
          funext u t
          have h1 : (eUnc v_unc).1 = δE := by simp [v_unc]
          have h2 := congr_fun (hδE (Sum.inr u)) t
          simp only [srv_nmask, LinearMap.pi_apply, N_sum, LinearMap.sum_apply, Finset.sum_apply,
            N_i, LinearMap.coe_mk, AddHom.coe_mk, h1, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          rw [Finset.sum_comm]
          simpa [Finset.sum_mul, target] using h2
        -- Step C: Transfer v_unc to z ∈ Fin Rstar → Fq via absorb_preserved_of_rank_eq!
        obtain ⟨z, hz1, hz2, hzn⟩ := absorb_preserved_of_rank_eq (srv_nmask s_idx) (N_T Tset) (srv_zextra s_idx) Φ
          (hΦ (Sum.inl s_idx)) v_unc hv_NT (Prod.ext hv_QT hv_RA)
        exact ⟨z, Prod.ext hz1 hz2, hzn.trans hv_nm⟩
      have hI_lin_pair := rvIc_linear_additive_mask_zero A_cond A_obs B_obs C_key
        (0 : (Fin Rstar → Fq) →ₗ[Fq] Unit) (fun x hx => by
          obtain ⟨z, hz1, hz2⟩ := habsorb x hx
          exact ⟨-z, by simp [hz1], rfl, by simp [hz2]⟩)
      have hI_lin : rvIc (ProbDist.uniform (α := X_vec × (Fin Rstar → Fq)))
          (fun p => p.1) (fun p => A_obs p.1 + B_obs p.2) (fun p => (A_cond p.1, C_key p.2)) = 0 :=
        rvIc_zero_of_comp_right (ProbDist.uniform (α := X_vec × (Fin Rstar → Fq)))
          (fun p => p.1) (fun p => (A_obs p.1 + B_obs p.2, (0 : (Fin Rstar → Fq) →ₗ[Fq] Unit) p.2))
          Prod.fst (fun p => (A_cond p.1, C_key p.2)) hI_lin_pair
      -- Lift to S.dist via independence of W_T and data processing (Y1_all, Y2_D) from (A_obs + B_obs, W_T, C_key)!
      -- Note: on S.dist, ω = (W, z) with W uniform on (User U V → Fin L → Fq) and z uniform on (Fin Rstar → Fq).
      -- Split W into (W_{M \ T}, W_T) via an equivalence!
      let eW : (User U V → Fin L → Fq) ≃ (X_vec × (Tset → Fin L → Fq)) :=
        { toFun := fun W => (fun i => W i.1, fun i => W i.1)
          invFun := fun pair i => if h : i ∈ Tset then pair.2 ⟨i, h⟩
            else pair.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
          left_inv := fun W => by funext i; dsimp only; split_ifs <;> rfl
          right_inv := fun pair => by
            refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
            · simp [(Finset.mem_sdiff.mp i.2).2]
            · simp [i.2] }
      let eΩ : S.Ω ≃ ((X_vec × (Fin Rstar → Fq)) × (Tset → Fin L → Fq)) :=
        { toFun := fun ω => (((eW ω.1).1, ω.2), (eW ω.1).2)
          invFun := fun t => (eW.symm (t.1.1, t.2), t.1.2)
          left_inv := fun ω => by ext1; exact eW.left_inv ω.1; rfl
          right_inv := fun t => by
            refine Prod.ext (Prod.ext ?_ rfl) ?_
            · dsimp only; exact congrArg Prod.fst (eW.right_inv (t.1.1, t.2))
            · dsimp only; exact congrArg Prod.snd (eW.right_inv (t.1.1, t.2)) }
      -- Under eΩ, S.dist is the product of ProbDist.uniform on (X_vec × (Fin Rstar → Fq)) and ProbDist.uniform on (Tset → Fin L → Fq)!
      -- Adding an independent variable W_T to the conditioning preserves I = 0!
      have hI_prod : rvIc (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
          (fun t => t.1.1)
          (fun t => (A_obs t.1.1 + B_obs t.1.2, t.2))
          (fun t => (A_cond t.1.1, C_key t.1.2, t.2)) = 0 := by
        -- First drop t.2 from second arg (it's already in conditioning), then drop independent t.2 from conditioning!
        have h1 : rvIc (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
              (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
            (fun t => t.1.1)
            (fun t => A_obs t.1.1 + B_obs t.1.2)
            (fun t => (A_cond t.1.1, C_key t.1.2, t.2)) = 0 := by
          -- Directly: for independent U, V, H(f(U) | g(U), V) = H(f(U) | g(U))!
          have h1a := rvHc_prod_drop_right (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq))
            (fun u => u.1) (fun u => (A_cond u.1, C_key u.2))
          have h1b := rvHc_prod_drop_right (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq))
            (fun u => u.1) (fun u => (A_obs u.1 + B_obs u.2, (A_cond u.1, C_key u.2)))
          rw [rvIc_eq_sub] at hI_lin ⊢
          have he1 := rvHc_cond_equiv (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
              (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
            (fun t => t.1.1) (fun t => (A_cond t.1.1, C_key t.1.2, t.2))
            { toFun := fun x => ((x.1, x.2.1), x.2.2), invFun := fun y => (y.1.1, y.1.2, y.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have he2 := rvHc_cond_equiv (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
              (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
            (fun t => t.1.1) (fun t => (A_obs t.1.1 + B_obs t.1.2, (A_cond t.1.1, C_key t.1.2, t.2)))
            { toFun := fun x => ((x.1, (x.2.1, x.2.2.1)), x.2.2.2), invFun := fun y => (y.1.1, (y.1.2.1, y.1.2.2, y.2)),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          dsimp only [Equiv.coe_fn_mk] at he1 he2
          linarith
        -- Now (A_obs + B_obs, t.2) is a deterministic function of (A_obs + B_obs, cond), so I = 0!
        have hcr := rvIc_chain_rule (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
          (fun t => t.1.1) (fun t => A_obs t.1.1 + B_obs t.1.2) (fun t => t.2)
          (fun t => (A_cond t.1.1, C_key t.1.2, t.2))
        have h0' : rvIc (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
          (fun t => t.1.1) (fun t => t.2)
          (fun t => (A_obs t.1.1 + B_obs t.1.2, (A_cond t.1.1, C_key t.1.2, t.2))) = 0 := by
          rw [rvIc_symm, rvIc_eq_sub]
          have hd : rvHc (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
              (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
            (fun t => t.2) (fun t => (A_obs t.1.1 + B_obs t.1.2, (A_cond t.1.1, C_key t.1.2, t.2))) = 0 :=
            rvHc_eq_zero_of_det _ _ _ (fun x => x.2.2.2) fun _ => rfl
          have hnn := rvHc_nonneg (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
              (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
            (fun t => t.2) (fun t => (t.1.1, (A_obs t.1.1 + B_obs t.1.2, (A_cond t.1.1, C_key t.1.2, t.2))))
          have hred := rvHc_conditioning_reduces (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
              (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
            (fun t => t.2) (fun t => t.1.1) (fun t => (A_obs t.1.1 + B_obs t.1.2, (A_cond t.1.1, C_key t.1.2, t.2)))
          linarith
        linarith
      -- Transport hI_prod along eΩ.symm to S.dist!
      have hdist_eq : S.dist.map eΩ = ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
          (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)) := by
        apply probDist_ext'; intro t
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Scheme.dist, S]
        rw [Finset.sum_eq_single (eΩ.symm t)]
        · rw [ite_eq_left (eΩ.apply_symm_apply t)]
          have hc : (Fintype.card (User U V → Fin L → Fq) : ℝ) * (Fintype.card (Fin Rstar → Fq) : ℝ) =
              ((Fintype.card X_vec : ℝ) * (Fintype.card (Fin Rstar → Fq) : ℝ)) *
                (Fintype.card (Tset → Fin L → Fq) : ℝ) := by
            have hW := Fintype.card_congr eW
            rw [Fintype.card_prod] at hW
            have hW' : (Fintype.card (User U V → Fin L → Fq) : ℝ) =
                (Fintype.card X_vec : ℝ) * (Fintype.card (Tset → Fin L → Fq) : ℝ) := by exact_mod_cast hW
            rw [hW']; ring
          rw [Fintype.card_prod]; push_cast; rw [one_div, one_div, one_div, one_div, ← mul_inv, ← mul_inv, hc]
        · intro ω _ hne; rw [ite_eq_right (fun h => hne (eΩ.injective (h.trans (eΩ.apply_symm_apply t).symm)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hI_S : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω))
          (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)) = 0 := by
        have hmap := rvIc_map S.dist eΩ (fun t => t.1.1) (fun t => (A_obs t.1.1 + B_obs t.1.2, t.2))
          (fun t => (A_cond t.1.1, C_key t.1.2, t.2))
        rw [hdist_eq] at hmap
        exact hmap.symm.trans hI_prod
      -- Step 2a: I(W_{M\T}; R_sum P.A_set (Φ ω.2) | S_A, K_T) = 0!
      have hI_RA : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => R_sum P.A_set (Φ ω.2))
          (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) = 0 := by
        have hWZ : rvIc S.dist (fun ω => ω.1) (fun ω => ω.2) (fun _ => ()) = 0 := by
          rw [rvIc_eq_sub]
          have h1 := rvHc_prod_drop_right (ProbDist.uniform : ProbDist (User U V → Fin L → Fq))
            (ProbDist.uniform : ProbDist (Fin Rstar → Fq)) id (fun _ => ())
          have h1' : rvHc S.dist (fun ω => ω.1) (fun _ => ()) =
              rvHc (ProbDist.uniform : ProbDist (User U V → Fin L → Fq)) id (fun _ => ()) := by
            unfold rvHc rvH
            have hA := map_prod_fst (ProbDist.uniform : ProbDist (User U V → Fin L → Fq))
              (ProbDist.uniform : ProbDist (Fin Rstar → Fq)) (fun x => (x, ()))
            have hB := map_prod_fst (ProbDist.uniform : ProbDist (User U V → Fin L → Fq))
              (ProbDist.uniform : ProbDist (Fin Rstar → Fq)) (fun _ => ())
            exact congrArg₂ (· - ·) (congrArg shannonEntropy hA) (congrArg shannonEntropy hB)
          have h2 : rvHc S.dist (fun ω => ω.1) (fun ω => (ω.2, ())) = rvHc S.dist (fun ω => ω.1) (fun _ => ()) := by
            have := rvHc_cond_equiv S.dist (fun ω => ω.1) (fun ω => (ω.2, ())) (Equiv.prodComm _ _)
            dsimp only [Equiv.prodComm_apply, Prod.swap] at this
            rw [← this, h1']; exact h1
          linarith
        -- From I(W; Z_Σ) = 0, data processing gives I((W_{M\T}, S_A, W_T); (R_A, Z_T)) = 0!
        have hdp1 := rvIc_zero_of_comp_left S.dist (fun ω => ω.1)
          (fun W => (fun i : (Finset.univ \ Tset : Finset (User U V)) => W i.1,
            (fun l => ∑ i ∈ P.A_set, W i l, fun i : Tset => W i.1)))
          (fun ω => ω.2) (fun _ => ()) hWZ
        have hdp2 := rvIc_zero_of_comp_right S.dist _ (fun ω => ω.2)
          (fun z => (R_sum P.A_set (Φ z), fun i : Tset => keyAssignFn i.1 z)) (fun _ => ()) hdp1
        -- Chain rule on left (W_{M\T} | S_A, W_T) and right (R_A | Z_T):
        have hcrL := rvIc_chain_rule S.dist
          (fun ω => (R_sum P.A_set (Φ ω.2), S.Z_sub Tset ω))
          (fun ω => (S.sumSet P.A_set ω, S.W_sub Tset ω))
          (S.W_sub (Finset.univ \ Tset)) (fun _ => ())
        rw [rvIc_symm] at hdp2
        have hI1 : rvIc S.dist (fun ω => (R_sum P.A_set (Φ ω.2), S.Z_sub Tset ω))
            (S.W_sub (Finset.univ \ Tset)) (fun ω => ((S.sumSet P.A_set ω, S.W_sub Tset ω), ())) = 0 := by
          have heq : rvIc S.dist (fun ω => (R_sum P.A_set (Φ ω.2), S.Z_sub Tset ω))
              (fun ω => ((S.sumSet P.A_set ω, S.W_sub Tset ω), S.W_sub (Finset.univ \ Tset) ω)) (fun _ => ()) = 0 := by
            have := rvIc_zero_of_comp_right S.dist _ _ (fun t => ((t.2.1, t.2.2), t.1)) (fun _ => ()) hdp2
            exact this
          linarith [rvIc_nonneg S.dist (fun ω => (R_sum P.A_set (Φ ω.2), S.Z_sub Tset ω))
              (fun ω => (S.sumSet P.A_set ω, S.W_sub Tset ω)) (fun _ => ()),
            rvIc_nonneg S.dist (fun ω => (R_sum P.A_set (Φ ω.2), S.Z_sub Tset ω))
              (S.W_sub (Finset.univ \ Tset)) (fun ω => ((S.sumSet P.A_set ω, S.W_sub Tset ω), ()))]
        rw [rvIc_symm] at hI1
        have hcrR := rvIc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset))
          (S.Z_sub Tset) (fun ω => R_sum P.A_set (Φ ω.2))
          (fun ω => ((S.sumSet P.A_set ω, S.W_sub Tset ω), ()))
        have hI2 : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => R_sum P.A_set (Φ ω.2))
            (fun ω => (S.Z_sub Tset ω, ((S.sumSet P.A_set ω, S.W_sub Tset ω), ()))) = 0 := by
          have hsw := rvIc_zero_of_comp_right S.dist _ _ (fun t => (t.2, t.1)) _ hI1
          linarith [rvIc_nonneg S.dist (S.W_sub (Finset.univ \ Tset)) (S.Z_sub Tset)
              (fun ω => ((S.sumSet P.A_set ω, S.W_sub Tset ω), ())),
            rvIc_nonneg S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => R_sum P.A_set (Φ ω.2))
              (fun ω => (S.Z_sub Tset ω, ((S.sumSet P.A_set ω, S.W_sub Tset ω), ())))]
        -- Reassociate conditioning to (S_A, K_T):
        rw [rvIc_eq_sub] at hI2 ⊢
        let eC : ((∀ i : Tset, S.ZType i.1) × (((Fin L → Fq) × (∀ _ : Tset, Fin L → Fq)) × Unit)) ≃
            ((Fin L → Fq) × ((∀ _ : Tset, Fin L → Fq) × (∀ i : Tset, S.ZType i.1))) :=
          { toFun := fun x => (x.2.1.1, (x.2.1.2, x.1)), invFun := fun y => (y.2.2, ((y.1, y.2.1), ())),
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have ha := rvHc_cond_equiv S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (S.Z_sub Tset ω, ((S.sumSet P.A_set ω, S.W_sub Tset ω), ()))) eC
        have hb' := rvHc_cond_equiv S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (R_sum P.A_set (Φ ω.2), (S.Z_sub Tset ω, ((S.sumSet P.A_set ω, S.W_sub Tset ω), ()))))
          (Equiv.prodCongr (Equiv.refl _) eC)
        change rvHc S.dist (S.W_sub (Finset.univ \ Tset))
            (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) = _ at ha
        change rvHc S.dist (S.W_sub (Finset.univ \ Tset))
            (fun ω => (R_sum P.A_set (Φ ω.2), (S.sumSet P.A_set ω, S.K_T Tset ω))) = _ at hb'
        linarith
      -- Step 2b: (Y1_all P, Y2_B P) is a deterministic function of ((A_obs + B_obs, W_T), (A_cond, C_key, W_T))!
      let φY : (((J_nc s_idx → Fin L → Fq) × (Tset → Fin L → Fq)) ×
          ((Fin L → Fq) × ((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin T → Fq))) × (Tset → Fin L → Fq))) →
          ((Fin U → Fin L → Fq) × (∀ _ : P.B, Fin m → Fq)) := fun pair =>
        (fun u l =>
          if huJ : u ∈ J_nc s_idx then
            pair.1.1 ⟨u, huJ⟩ l +
              ∑ i ∈ (((P.A_u u).image (fun v => (u, v))) ∩ Tset).attach,
                pair.1.2 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l
          else
            have hsub : (P.A_u u).image (fun v => (u, v)) ⊆ Tset := by
              simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huJ; exact huJ
            ∑ i ∈ ((P.A_u u).image (fun v => (u, v))).attach,
              (pair.1.2 ⟨i.1, hsub i.2⟩ l + pair.2.2.1.1 ⟨i.1, hsub i.2⟩ l),
         fun u j =>
          let N_A : Fin L → Fq := fun l =>
            (∑ u' ∈ P.B,
              if hu'J : u' ∈ J_nc s_idx then
                pair.1.1 ⟨u', hu'J⟩ l +
                  ∑ i ∈ (((P.A_u u').image (fun v => (u', v))) ∩ Tset).attach,
                    pair.1.2 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l
              else
                have hsub : (P.A_u u').image (fun v => (u', v)) ⊆ Tset := by
                  simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu'J; exact hu'J
                ∑ i ∈ ((P.A_u u').image (fun v => (u', v))).attach,
                  (pair.1.2 ⟨i.1, hsub i.2⟩ l + pair.2.2.1.1 ⟨i.1, hsub i.2⟩ l)) -
            (pair.2.1 l + ∑ i ∈ (P.A_set ∩ Tset).attach, pair.1.2 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l)
          let noise := enc1.Ψ.mulVec pair.2.2.1.2.2
          (∑ l : Fin L, enc1.G u.1 j ⟨l.1, by omega⟩ * N_A l) +
          (∑ k : Fin s, enc1.G u.1 j ⟨L + k.1, by omega⟩ * noise ⟨U * b + k.1, by omega⟩))
      have hφY_eq : ∀ ω : S.Ω,
          φY ((A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω),
              (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)) =
            (S.Y1_all P ω, S.Y2_B P ω) := by
        intro ω
        have hY1_u : ∀ u : Fin U, ∀ l : Fin L,
            (if huJ : u ∈ J_nc s_idx then
              (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2) ⟨u, huJ⟩ l +
                ∑ i ∈ (((P.A_u u).image (fun v => (u, v))) ∩ Tset).attach,
                  S.W_sub Tset ω ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l
            else
              have hsub : (P.A_u u).image (fun v => (u, v)) ⊆ Tset := by
                simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huJ; exact huJ
              ∑ i ∈ ((P.A_u u).image (fun v => (u, v))).attach,
                (S.W_sub Tset ω ⟨i.1, hsub i.2⟩ l + N_T Tset (Φ ω.2) ⟨i.1, hsub i.2⟩ l)) =
              S.Y1_all P ω u l := by
          intro u l
          have hY1_sum : S.Y1_all P ω u l =
              ∑ i ∈ (P.A_u u).image (fun v => (u, v)), (ω.1 i l + N_i i (Φ ω.2) l) := by
            simp only [Scheme.Y1_all, Scheme.Y1_rv, Scheme.X1_rv, S, Finset.sum_apply, Pi.add_apply]
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), ← Finset.sum_attach (P.A_u u)]; rfl
          rw [hY1_sum]
          by_cases huJ : u ∈ J_nc s_idx
          · simp only [huJ, ↓reduceDIte, Pi.add_apply, A_obs, B_obs, srv_nmask, N_sum,
              LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.sum_apply, Finset.sum_apply, Scheme.W_sub]
            rw [Finset.sum_attach (((P.A_u u).image (fun v => (u, v))) \ Tset) (fun i => ω.1 i l),
              Finset.sum_attach (((P.A_u u).image (fun v => (u, v))) ∩ Tset) (fun i => ω.1 i l),
              Finset.sum_add_distrib]
            have hW_split : ∑ i ∈ (P.A_u u).image (fun v => (u, v)), ω.1 i l =
                (∑ i ∈ ((P.A_u u).image (fun v => (u, v))) \ Tset, ω.1 i l) +
                (∑ i ∈ ((P.A_u u).image (fun v => (u, v))) ∩ Tset, ω.1 i l) := by
              conv_lhs => rw [(Finset.sdiff_union_inter ((P.A_u u).image (fun v => (u, v))) Tset).symm]
              exact Finset.sum_union (Finset.disjoint_sdiff_inter _ _)
            rw [hW_split]; ring
          · simp only [huJ, ↓reduceDIte, Scheme.W_sub, N_T, LinearMap.pi_apply]
            rw [Finset.sum_attach ((P.A_u u).image (fun v => (u, v))) (fun i => ω.1 i l + N_i i (Φ ω.2) l)]
        refine Prod.ext (funext fun u => funext fun l => hY1_u u l) (funext fun u => funext fun j => ?_)
        have hNA_eq : ∀ l : Fin L,
            (∑ u' ∈ P.B, S.Y1_all P ω u' l) -
              (A_cond (S.W_sub (Finset.univ \ Tset) ω) l +
                ∑ i ∈ (P.A_set ∩ Tset).attach, S.W_sub Tset ω ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l) =
              N_sum P.A_set (Φ ω.2) l := by
          intro l
          have hSA_eq : A_cond (S.W_sub (Finset.univ \ Tset) ω) l +
              ∑ i ∈ (P.A_set ∩ Tset).attach, S.W_sub Tset ω ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l =
              ∑ i ∈ P.A_set, ω.1 i l := by
            simp only [A_cond, LinearMap.coe_mk, AddHom.coe_mk, Scheme.W_sub]
            rw [Finset.sum_attach (P.A_set \ Tset) (fun i => ω.1 i l),
              Finset.sum_attach (P.A_set ∩ Tset) (fun i => ω.1 i l)]
            conv_rhs => rw [(Finset.sdiff_union_inter P.A_set Tset).symm]
            exact (Finset.sum_union (Finset.disjoint_sdiff_inter _ _)).symm
          have hY1_sum : ∑ u' ∈ P.B, S.Y1_all P ω u' l =
              (∑ i ∈ P.A_set, ω.1 i l) + N_sum P.A_set (Φ ω.2) l := by
            have hA_part : P.A_set = P.B.biUnion (fun u' => (P.A_u u').image (fun w => (u', w))) := by
              ext ⟨u', w⟩; simp only [AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
              exact ⟨fun ⟨hu, hw⟩ => ⟨u', hu, w, hw, rfl, rfl⟩, by rintro ⟨_, hu, _, hw, rfl, rfl⟩; exact ⟨hu, hw⟩⟩
            have hdisj : (P.B : Set (Fin U)).PairwiseDisjoint (fun u' => (P.A_u u').image (fun w => (u', w))) :=
              fun u₁ _ u₂ _ hne => by
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
                rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hy2 with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm
            rw [hA_part]; dsimp only [N_sum]
            rw [Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
            simp only [LinearMap.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u' _ => ?_
            simp only [Scheme.Y1_all, Scheme.Y1_rv, Scheme.X1_rv, S, Finset.sum_apply, Pi.add_apply]
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), ← Finset.sum_attach (P.A_u u')]; rfl
          rw [hSA_eq, hY1_sum]; ring
        have hY2_u : S.Y2_B P ω u j =
            (∑ l : Fin L, enc1.G u.1 j ⟨l.1, by omega⟩ * N_sum P.A_set (Φ ω.2) l) +
            (∑ k : Fin s, enc1.G u.1 j ⟨L + k.1, by omega⟩ * (enc1.Ψ.mulVec (R_sum P.A_set (Φ ω.2))) ⟨U * b + k.1, by omega⟩) := by
          have huB : u.1 ∈ P.B := u.2
          have hC_card : V₀ ≤ (P.C_u u.1).card := P.hC_card u.1 huB
          have hxs : (fun v : P.C_u u.1 => S.X2_rv (u.1, v.1) P.A_set ω) =
              (fun v : P.C_u u.1 => ∑ t : Fin V₀, (enc1.β v.1) ^ t.1 * P_poly P.A_set u.1 (Φ ω.2) t) := by
            funext v
            change ∑ l : Fin p, (∑ i' ∈ P.A_set, enc2.α i' l) * recQ (u.1, v.1) (keyAssignFn (u.1, v.1) ω.2) l = _
            rw [hrecQ_eq (u.1, v.1) ω.2]
            exact hQ_eq_P P.A_set u.1 v.1 (Φ ω.2)
          have hdec_u : S.Y2_B P ω u j = P_poly P.A_set u.1 (Φ ω.2) ⟨b + j.1, by omega⟩ := by
            change vDec (P.C_u u.1) (fun v : P.C_u u.1 => S.X2_rv (u.1, v.1) P.A_set ω) ⟨b + j.1, by omega⟩ = _
            rw [hxs, hvDec_spec (P.C_u u.1) hC_card]
          rw [hdec_u]
          have hnot : ¬ (b + j.1 < b) := by omega
          have hsub : (⟨b + j.1 - b, by rw [Nat.add_sub_cancel_left]; exact j.2⟩ : Fin m) = j := by
            apply Fin.ext; exact Nat.add_sub_cancel_left b j.1
          simp only [P_poly, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte, hsub]
        dsimp only [φY]
        rw [hY2_u]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        have hsum_eq : (∑ u' ∈ P.B,
            if hu'J : u' ∈ J_nc s_idx then
              (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2) ⟨u', hu'J⟩ l +
                ∑ i ∈ (((P.A_u u').image (fun v => (u', v))) ∩ Tset).attach,
                  S.W_sub Tset ω ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l
            else
              ∑ i ∈ ((P.A_u u').image (fun v => (u', v))).attach,
                (S.W_sub Tset ω ⟨i.1, by
                  have : (P.A_u u').image (fun v => (u', v)) ⊆ Tset := by
                    simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu'J; exact hu'J
                  exact this i.2⟩ l + N_T Tset (Φ ω.2) ⟨i.1, by
                  have : (P.A_u u').image (fun v => (u', v)) ⊆ Tset := by
                    simp only [J_nc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu'J; exact hu'J
                  exact this i.2⟩ l)) = ∑ u' ∈ P.B, S.Y1_all P ω u' l :=
          Finset.sum_congr rfl fun u' _ => hY1_u u' l
        simp only [C_key, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply]
        rw [hsum_eq, hNA_eq l]
      -- Step 2c: (A_cond, C_key, W_T) is determined by (R_A, (S_A, K_T))!
      let φC : ((Fin T → Fq) × ((Fin L → Fq) × ((∀ _ : Tset, Fin L → Fq) × (∀ i : Tset, S.ZType i.1)))) →
          ((Fin L → Fq) × ((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin T → Fq))) × (Tset → Fin L → Fq)) :=
        fun t =>
          (fun l => t.2.1 l - ∑ i ∈ (P.A_set ∩ Tset).attach, t.2.2.1 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l,
           (fun i => (t.2.2.2 i).1, (fun i => recQ i.1 (t.2.2.2 i), t.1)),
           t.2.2.1)
      have hφC_eq : ∀ ω : S.Ω,
          φC (R_sum P.A_set (Φ ω.2), (S.sumSet P.A_set ω, S.K_T Tset ω)) =
            (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω) := by
        intro ω
        refine Prod.ext (funext fun l => ?_) (Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => hrecQ_eq i.1 ω.2) rfl)) rfl)
        simp only [φC, Scheme.sumSet, Scheme.K_T, Scheme.W_sub, A_cond, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_attach (P.A_set ∩ Tset) (fun i => ω.1 i l),
          Finset.sum_attach (P.A_set \ Tset) (fun i => ω.1 i l)]
        conv_lhs => arg 1; rw [(Finset.sdiff_union_inter P.A_set Tset).symm, Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
        ring
      -- Also (R_A, (S_A, K_T)) is determined by (A_cond, C_key, W_T)!
      let ψC : ((Fin L → Fq) × ((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin T → Fq))) × (Tset → Fin L → Fq)) →
          ((Fin T → Fq) × ((Fin L → Fq) × ((∀ _ : Tset, Fin L → Fq) × (∀ i : Tset, S.ZType i.1)))) :=
        fun t =>
          (t.2.1.2.2,
           (fun l => t.1 l + ∑ i ∈ (P.A_set ∩ Tset).attach, t.2.2 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l,
            (t.2.2, fun i => (t.2.1.1 i, fun j =>
              if hT0 : T = 0 then t.2.1.2.1 i ⟨j.1 + 1, by have hpZ : pZ = p - 1 := by simp [pZ, hT0]
                                                           omega⟩
              else t.2.1.2.1 i ⟨j.1, by have hpZ : pZ = p := by simp [pZ, hT0]
                                        omega⟩))))
      have hψC_eq : ∀ ω : S.Ω,
          ψC (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω) =
            (R_sum P.A_set (Φ ω.2), (S.sumSet P.A_set ω, S.K_T Tset ω)) := by
        intro ω
        refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (Prod.ext rfl rfl))
        simp only [ψC, Scheme.sumSet, Scheme.W_sub, A_cond, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_attach (P.A_set ∩ Tset) (fun i => ω.1 i l),
          Finset.sum_attach (P.A_set \ Tset) (fun i => ω.1 i l)]
        conv_rhs => rw [(Finset.sdiff_union_inter P.A_set Tset).symm, Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
      -- Combine: I(W_{M\T}; (Y1_all, Y2_B) | R_A, (S_A, K_T)) = 0!
      have hI_given_RA : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
          (fun ω => (R_sum P.A_set (Φ ω.2), (S.sumSet P.A_set ω, S.K_T Tset ω))) = 0 := by
        have hI_Y : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
            (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)) = 0 := by
          have h1 := rvIc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset))
            (fun ω => (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω))
            (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))
            (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))
          have h0_self : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
              (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))
              (fun ω => ((A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω),
                (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))) = 0 := by
            rw [rvIc_symm, rvIc_eq_sub]
            have hd : rvHc S.dist (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))
                (fun ω => ((A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω),
                  (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))) = 0 :=
              rvHc_eq_zero_of_det _ _ _ Prod.snd fun _ => rfl
            have hnn := rvHc_nonneg S.dist
              (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))
              (fun ω => (S.W_sub (Finset.univ \ Tset) ω,
                ((A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω),
                  (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))))
            have hred := rvHc_conditioning_reduces S.dist
              (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω))
              (S.W_sub (Finset.univ \ Tset))
              (fun ω => ((A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω),
                (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)))
            linarith
          have hpair0 : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
              (fun ω => ((A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, S.W_sub Tset ω),
                (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)))
              (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)) = 0 := by linarith
          have hdp := rvIc_zero_of_comp_right S.dist _ _ φY _ hpair0
          simpa only [hφY_eq] using hdp
        rw [rvIc_eq_sub] at hI_Y ⊢
        have hc1 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (R_sum P.A_set (Φ ω.2), (S.sumSet P.A_set ω, S.K_T Tset ω))) φC
        have hc2 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)) ψC
        simp only [hφC_eq] at hc1; simp only [hψC_eq] at hc2
        have hc3 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => ((S.Y1_all P ω, S.Y2_B P ω), (R_sum P.A_set (Φ ω.2), (S.sumSet P.A_set ω, S.K_T Tset ω))))
          (fun t => (t.1, φC t.2))
        have hc4 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => ((S.Y1_all P ω, S.Y2_B P ω), (A_cond (S.W_sub (Finset.univ \ Tset) ω), C_key ω.2, S.W_sub Tset ω)))
          (fun t => (t.1, ψC t.2))
        simp only [hφC_eq] at hc3; simp only [hψC_eq] at hc4
        linarith
      have hcr_fin := rvIc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset))
        (fun ω => R_sum P.A_set (Φ ω.2)) (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
        (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω))
      have hpair_zero : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (R_sum P.A_set (Φ ω.2), (S.Y1_all P ω, S.Y2_B P ω)))
          (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) = 0 := by linarith
      have hsdiff_zero := rvIc_zero_of_comp_right S.dist (S.W_sub (Finset.univ \ Tset))
        (fun ω => (R_sum P.A_set (Φ ω.2), (S.Y1_all P ω, S.Y2_B P ω))) Prod.snd
        (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) hpair_zero
      exact rvIc_W_all_of_W_sdiff S Tset (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
        (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) ⟨fun t => t.2.1, fun _ => rfl⟩ hsdiff_zero
    · -- 3. Relay privacy: I(W_{M \ T}; (X1_{cluster u₀}, X2_{cluster u₀}(A)) | K_T) = 0!
      intro P u₀ Tset hTc
      let r_idx : ι_rel := ⟨(P, Tset, u₀), hTc⟩
      let X_vec := ((Finset.univ \ Tset : Finset (User U V)) → Fin L → Fq)
      let A_cond : X_vec →ₗ[Fq] Unit := 0
      let A_obs : X_vec →ₗ[Fq] ((cluster u₀ \ Tset : Finset (User U V)) → Fin L → Fq) :=
        { toFun := fun x i => x ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let B_obs : (Fin Rstar → Fq) →ₗ[Fq] ((cluster u₀ \ Tset : Finset (User U V)) → Fin L → Fq) :=
        (rel_nmask r_idx).comp Φ
      let C_key : (Fin Rstar → Fq) →ₗ[Fq] ((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin V₀ → Fq))) :=
        ((N_T Tset).prod (rel_zextra r_idx)).comp Φ
      have habsorb : ∀ x : X_vec, A_cond x = 0 →
          ∃ z : Fin Rstar → Fq, C_key z = 0 ∧ B_obs z = -A_obs x := by
        intro x _
        -- Pick i_out ∈ P.A_set with i_out ∉ Tset and i_out.1 ≠ u₀ (since |P.A_set \ cluster u₀| ≥ (U₀ - 1)*V₀ > T ≥ |Tset|!):
        have hex_out : ∃ i_out ∈ P.A_set, i_out ∉ Tset ∧ i_out.1 ≠ u₀ := by
          have hcard_out : (U₀ - 1) * V₀ ≤ (P.A_set \ cluster u₀).card := by
            have hA_part : P.A_set \ cluster u₀ = (P.B.erase u₀).biUnion (fun u => (P.A_u u).image (fun w => (u, w))) := by
              ext ⟨u, w⟩
              simp only [AdmissiblePattern.A_set, cluster, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨hu, hw⟩, hnotc⟩
                have hne : u ≠ u₀ := fun h => hnotc ⟨w, h.symm, rfl⟩
                exact ⟨u, ⟨hne, hu⟩, w, hw, rfl, rfl⟩
              · rintro ⟨_, ⟨hne, hu⟩, _, hw, rfl, rfl⟩
                exact ⟨⟨hu, hw⟩, fun ⟨_, h1, _⟩ => hne h1.symm⟩
            rw [hA_part, Finset.card_biUnion (fun u₁ _ u₂ _ hne => by
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
              rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hy2 with ⟨_, _, heq⟩
              exact hne (Prod.mk.inj heq).1.symm)]
            have hBe : U₀ - 1 ≤ (P.B.erase u₀).card := by
              have := Finset.card_erase_le (s := P.B) (a := u₀)
              by_cases huB : u₀ ∈ P.B
              · rw [Finset.card_erase_of_mem huB]; have := P.hB; omega
              · rw [Finset.erase_eq_of_notMem huB]; have := P.hB; omega
            calc (U₀ - 1) * V₀ ≤ (P.B.erase u₀).card * V₀ := Nat.mul_le_mul_right V₀ hBe
              _ = ∑ _u ∈ P.B.erase u₀, V₀ := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ u ∈ P.B.erase u₀, ((P.A_u u).image (fun w => (u, w))).card := Finset.sum_le_sum fun u _ => by
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; exact P.hA u
          have hnot_sub : ¬ (P.A_set \ cluster u₀) ⊆ Tset := fun h => absurd (Finset.card_le_card h) (by omega)
          rw [Finset.not_subset] at hnot_sub
          rcases hnot_sub with ⟨i_out, hi1, hi2⟩
          refine ⟨i_out, (Finset.mem_sdiff.mp hi1).1, hi2, ?_⟩
          intro heq
          apply (Finset.mem_sdiff.mp hi1).2
          exact Finset.mem_image.mpr ⟨i_out.2, Finset.mem_univ _, Prod.ext heq.symm rfl⟩
        have hli := enc2.h_rel Tset hTc u₀ P.A_set hex_out
        let target : Option (Tset ∪ cluster u₀ : Finset (User U V)) → (Fin L → Fq) :=
          Option.elim' 0 (fun i =>
            if h : i.1 ∈ cluster u₀ \ Tset then -(A_obs x ⟨i.1, h⟩) else 0)
        obtain ⟨δE, hδE⟩ := exists_linComb_eq_of_linearIndependent _ hli target
        have hsumE : (fun t => ∑ l : Fin p, (∑ i' ∈ P.A_set, enc2.α i' l) * δE l t) = 0 := hδE none
        have hαA_nz : (fun l : Fin p => ∑ i' ∈ P.A_set, enc2.α i' l) ≠ 0 := hli.ne_zero none
        have hpriv := enc1.hPriv Tset hTc
        obtain ⟨δR, hsumR, hQ0⟩ := exists_noise_cancel_of_zero_sum (evalA_T Tset) (evalB_T Tset) hpriv.2
          (fun l => ∑ i' ∈ P.A_set, enc2.α i' l) hαA_nz δE hsumE
        let v_unc : Fin D → Fq := eUnc.symm (δE, δR)
        have hv_NT : N_T Tset v_unc = 0 := by
          funext i t
          have h1 : (eUnc v_unc).1 = δE := by simp [v_unc]
          have hmem : i.1 ∈ Tset ∪ cluster u₀ := Finset.mem_union_left _ i.2
          have hnot : i.1 ∉ cluster u₀ \ Tset := fun h => (Finset.mem_sdiff.mp h).2 i.2
          have h2 := congr_fun (hδE (some ⟨i.1, hmem⟩)) t
          simpa [N_T, N_i, target, h1, hnot] using h2
        have hv_QT : Q_T Tset v_unc = 0 := by
          funext i l
          have h1 : (eUnc v_unc).1 = δE := by simp [v_unc]
          have h2 : (eUnc v_unc).2 = δR := by simp [v_unc]
          have hql := congr_fun (hQ0 l) i
          simpa [Q_T, Q_i, evalA_T, evalB_T, h1, h2] using hql
        have hv_P : P_poly P.A_set u₀ v_unc = 0 := by
          have hNA0 : N_sum P.A_set v_unc = 0 := by
            funext t
            have h1 : (eUnc v_unc).1 = δE := by simp [v_unc]
            have h2 := congr_fun hsumE t
            simp only [N_sum, LinearMap.sum_apply, Finset.sum_apply, N_i, LinearMap.coe_mk, AddHom.coe_mk, h1]
            rw [Finset.sum_comm]; simpa [Finset.sum_mul] using h2
          have hRA0 : R_sum P.A_set v_unc = 0 := by
            funext j
            have h2 : (eUnc v_unc).2 = δR := by simp [v_unc]
            simpa [R_sum, h2] using congr_fun hsumR j
          funext t; simp only [P_poly, LinearMap.coe_mk, AddHom.coe_mk, hNA0, hRA0, Matrix.mulVec_zero, Pi.zero_apply]
          split_ifs <;> simp
        have hv_nm : rel_nmask r_idx v_unc = -A_obs x := by
          funext i t
          have h1 : (eUnc v_unc).1 = δE := by simp [v_unc]
          have hmem : i.1 ∈ Tset ∪ cluster u₀ := Finset.mem_union_right _ (Finset.mem_sdiff.mp i.2).1
          have h2 := congr_fun (hδE (some ⟨i.1, hmem⟩)) t
          simp only [target, Option.elim'_some, i.2, ↓reduceDIte] at h2
          simpa [rel_nmask, N_i, h1] using h2
        obtain ⟨z, hz1, hz2, hzn⟩ := absorb_preserved_of_rank_eq (rel_nmask r_idx) (N_T Tset) (rel_zextra r_idx) Φ
          (hΦ (Sum.inr r_idx)) v_unc hv_NT (Prod.ext hv_QT hv_P)
        exact ⟨z, Prod.ext hz1 hz2, hzn.trans hv_nm⟩
      have hI_lin_pair := rvIc_linear_additive_mask_zero A_cond A_obs B_obs C_key
        (0 : (Fin Rstar → Fq) →ₗ[Fq] Unit) (fun x hx => by
          obtain ⟨z, hz1, hz2⟩ := habsorb x hx
          exact ⟨-z, by simp [hz1], rfl, by simp [hz2]⟩)
      have hI_lin : rvIc (ProbDist.uniform (α := X_vec × (Fin Rstar → Fq)))
          (fun p => p.1) (fun p => A_obs p.1 + B_obs p.2) (fun p => (A_cond p.1, C_key p.2)) = 0 :=
        rvIc_zero_of_comp_right (ProbDist.uniform (α := X_vec × (Fin Rstar → Fq)))
          (fun p => p.1) (fun p => (A_obs p.1 + B_obs p.2, (0 : (Fin Rstar → Fq) →ₗ[Fq] Unit) p.2))
          Prod.fst (fun p => (A_cond p.1, C_key p.2)) hI_lin_pair
      -- Lift to S.dist exactly as in server privacy!
      let eW : (User U V → Fin L → Fq) ≃ (X_vec × (Tset → Fin L → Fq)) :=
        { toFun := fun W => (fun i => W i.1, fun i => W i.1)
          invFun := fun pair i => if h : i ∈ Tset then pair.2 ⟨i, h⟩
            else pair.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
          left_inv := fun W => by funext i; dsimp only; split_ifs <;> rfl
          right_inv := fun pair => by
            refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
            · simp [(Finset.mem_sdiff.mp i.2).2]
            · simp [i.2] }
      let eΩ : S.Ω ≃ ((X_vec × (Fin Rstar → Fq)) × (Tset → Fin L → Fq)) :=
        { toFun := fun ω => (((eW ω.1).1, ω.2), (eW ω.1).2)
          invFun := fun t => (eW.symm (t.1.1, t.2), t.1.2)
          left_inv := fun ω => by ext1; exact eW.left_inv ω.1; rfl
          right_inv := fun t => by
            refine Prod.ext (Prod.ext ?_ rfl) ?_
            · dsimp only; exact congrArg Prod.fst (eW.right_inv (t.1.1, t.2))
            · dsimp only; exact congrArg Prod.snd (eW.right_inv (t.1.1, t.2)) }
      have hdist_eq : S.dist.map eΩ = ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
          (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)) := by
        apply probDist_ext'; intro t
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Scheme.dist, S]
        rw [Finset.sum_eq_single (eΩ.symm t)]
        · rw [ite_eq_left (eΩ.apply_symm_apply t)]
          have hc : (Fintype.card (User U V → Fin L → Fq) : ℝ) * (Fintype.card (Fin Rstar → Fq) : ℝ) =
              ((Fintype.card X_vec : ℝ) * (Fintype.card (Fin Rstar → Fq) : ℝ)) *
                (Fintype.card (Tset → Fin L → Fq) : ℝ) := by
            have hW := Fintype.card_congr eW
            rw [Fintype.card_prod] at hW
            have hW' : (Fintype.card (User U V → Fin L → Fq) : ℝ) =
                (Fintype.card X_vec : ℝ) * (Fintype.card (Tset → Fin L → Fq) : ℝ) := by exact_mod_cast hW
            rw [hW']; ring
          rw [Fintype.card_prod]; push_cast; rw [one_div, one_div, one_div, one_div, ← mul_inv, ← mul_inv, hc]
        · intro ω _ hne; rw [ite_eq_right (fun h => hne (eΩ.injective (h.trans (eΩ.apply_symm_apply t).symm)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hI_prod : rvIc (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
          (fun t => t.1.1)
          (fun t => A_obs t.1.1 + B_obs t.1.2)
          (fun t => (C_key t.1.2, t.2)) = 0 := by
        have h1a := rvHc_prod_drop_right (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
          (ProbDist.uniform : ProbDist (Tset → Fin L → Fq))
          (fun u => u.1) (fun u => (A_cond u.1, C_key u.2))
        have h1b := rvHc_prod_drop_right (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
          (ProbDist.uniform : ProbDist (Tset → Fin L → Fq))
          (fun u => u.1) (fun u => (A_obs u.1 + B_obs u.2, (A_cond u.1, C_key u.2)))
        rw [rvIc_eq_sub] at hI_lin ⊢
        have he1 := rvHc_cond_equiv (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
          (fun t => t.1.1) (fun t => (C_key t.1.2, t.2))
          { toFun := fun x => (((), x.1), x.2), invFun := fun y => (y.1.2, y.2),
            left_inv := fun _ => rfl, right_inv := fun y => by cases y.1.1; rfl }
        have he2 := rvHc_cond_equiv (ProbDist.prod (ProbDist.uniform : ProbDist (X_vec × (Fin Rstar → Fq)))
            (ProbDist.uniform : ProbDist (Tset → Fin L → Fq)))
          (fun t => t.1.1) (fun t => (A_obs t.1.1 + B_obs t.1.2, (C_key t.1.2, t.2)))
          { toFun := fun x => ((x.1, ((), x.2.1)), x.2.2), invFun := fun y => (y.1.1, (y.1.2.2, y.2)),
            left_inv := fun _ => rfl, right_inv := fun y => by cases y.1.2.1; rfl }
        dsimp only [Equiv.coe_fn_mk] at he1 he2
        linarith
      have hI_S : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2)
          (fun ω => (C_key ω.2, S.W_sub Tset ω)) = 0 := by
        have hmap := rvIc_map S.dist eΩ (fun t => t.1.1) (fun t => A_obs t.1.1 + B_obs t.1.2)
          (fun t => (C_key t.1.2, t.2))
        rw [hdist_eq] at hmap
        exact hmap.symm.trans hI_prod
      -- Also I(W_{M\T}; P_poly P.A_set u₀ (Φ ω.2) | K_T) = 0 (since W ⊥ Z_Σ)!
      have hI_P : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => P_poly P.A_set u₀ (Φ ω.2))
          (S.K_T Tset) = 0 := by
        have hWZ : rvIc S.dist (fun ω => ω.1) (fun ω => ω.2) (fun _ => ()) = 0 := by
          rw [rvIc_eq_sub]
          have h1 := rvHc_prod_drop_right (ProbDist.uniform : ProbDist (User U V → Fin L → Fq))
            (ProbDist.uniform : ProbDist (Fin Rstar → Fq)) id (fun _ => ())
          have h1' : rvHc S.dist (fun ω => ω.1) (fun _ => ()) =
              rvHc (ProbDist.uniform : ProbDist (User U V → Fin L → Fq)) id (fun _ => ()) := by
            unfold rvHc rvH
            have hA := map_prod_fst (ProbDist.uniform : ProbDist (User U V → Fin L → Fq))
              (ProbDist.uniform : ProbDist (Fin Rstar → Fq)) (fun x => (x, ()))
            have hB := map_prod_fst (ProbDist.uniform : ProbDist (User U V → Fin L → Fq))
              (ProbDist.uniform : ProbDist (Fin Rstar → Fq)) (fun _ => ())
            exact congrArg₂ (· - ·) (congrArg shannonEntropy hA) (congrArg shannonEntropy hB)
          have h2 : rvHc S.dist (fun ω => ω.1) (fun ω => (ω.2, ())) = rvHc S.dist (fun ω => ω.1) (fun _ => ()) := by
            have := rvHc_cond_equiv S.dist (fun ω => ω.1) (fun ω => (ω.2, ())) (Equiv.prodComm _ _)
            dsimp only [Equiv.prodComm_apply, Prod.swap] at this; rw [← this, h1']; exact h1
          linarith
        have hdp1 := rvIc_zero_of_comp_left S.dist (fun ω => ω.1)
          (fun W => (fun i : (Finset.univ \ Tset : Finset (User U V)) => W i.1, fun i : Tset => W i.1))
          (fun ω => ω.2) (fun _ => ()) hWZ
        have hdp2 := rvIc_zero_of_comp_right S.dist
          (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.W_sub Tset ω))
          (fun ω => ω.2)
          (fun z => (P_poly P.A_set u₀ (Φ z), fun i : Tset => keyAssignFn i.1 z)) (fun _ => ()) hdp1
        rw [rvIc_symm] at hdp2
        have hcrL := rvIc_chain_rule S.dist (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.Z_sub Tset ω))
          (S.W_sub Tset) (S.W_sub (Finset.univ \ Tset)) (fun _ => ())
        have hI1 : rvIc S.dist (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.Z_sub Tset ω))
            (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.W_sub Tset ω, ())) = 0 := by
          have hsw : rvIc S.dist (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.Z_sub Tset ω))
              (fun ω => (S.W_sub Tset ω, S.W_sub (Finset.univ \ Tset) ω)) (fun _ => ()) = 0 :=
            rvIc_zero_of_comp_right S.dist
              (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.Z_sub Tset ω))
              (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.W_sub Tset ω))
              (fun t => (t.2, t.1)) (fun _ => ()) hdp2
          linarith [rvIc_nonneg S.dist (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.Z_sub Tset ω)) (S.W_sub Tset) (fun _ => ()),
            rvIc_nonneg S.dist (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.Z_sub Tset ω)) (S.W_sub (Finset.univ \ Tset))
              (fun ω => (S.W_sub Tset ω, ()))]
        rw [rvIc_symm] at hI1
        have hcrR := rvIc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset))
          (S.Z_sub Tset) (fun ω => P_poly P.A_set u₀ (Φ ω.2)) (fun ω => (S.W_sub Tset ω, ()))
        have hI2 : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => P_poly P.A_set u₀ (Φ ω.2))
            (fun ω => (S.Z_sub Tset ω, (S.W_sub Tset ω, ()))) = 0 := by
          have hsw2 : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
              (fun ω => (S.Z_sub Tset ω, P_poly P.A_set u₀ (Φ ω.2))) (fun ω => (S.W_sub Tset ω, ())) = 0 :=
            rvIc_zero_of_comp_right S.dist
              (S.W_sub (Finset.univ \ Tset))
              (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.Z_sub Tset ω))
              (fun t => (t.2, t.1)) (fun ω => (S.W_sub Tset ω, ())) hI1
          linarith [rvIc_nonneg S.dist (S.W_sub (Finset.univ \ Tset)) (S.Z_sub Tset) (fun ω => (S.W_sub Tset ω, ())),
            rvIc_nonneg S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => P_poly P.A_set u₀ (Φ ω.2))
              (fun ω => (S.Z_sub Tset ω, (S.W_sub Tset ω, ())))]
        rw [rvIc_eq_sub] at hI2 ⊢
        let eC : ((∀ i : Tset, S.ZType i.1) × ((∀ _ : Tset, Fin L → Fq) × Unit)) ≃
            ((∀ _ : Tset, Fin L → Fq) × (∀ i : Tset, S.ZType i.1)) :=
          { toFun := fun x => (x.2.1, x.1), invFun := fun y => (y.2, (y.1, ())),
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have ha := rvHc_cond_equiv S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (S.Z_sub Tset ω, (S.W_sub Tset ω, ()))) eC
        have hb' := rvHc_cond_equiv S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (P_poly P.A_set u₀ (Φ ω.2), (S.Z_sub Tset ω, (S.W_sub Tset ω, ()))))
          (Equiv.prodCongr (Equiv.refl _) eC)
        change rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset) = _ at ha
        change rvHc S.dist (S.W_sub (Finset.univ \ Tset))
            (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.K_T Tset ω)) = _ at hb'
        linarith
      -- (X1_{cluster u₀}, X2_{cluster u₀}(A)) is deterministic from (A_obs + B_obs, (C_key, W_T))!
      let φX : (((cluster u₀ \ Tset : Finset (User U V)) → Fin L → Fq) ×
          (((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin V₀ → Fq))) × (Tset → Fin L → Fq))) →
          ((Fin V → Fin L → Fq) × (Fin V → Fq)) := fun pair =>
        (fun v =>
          if hT : (u₀, v) ∈ Tset then pair.2.2 ⟨(u₀, v), hT⟩ + pair.2.1.1 ⟨(u₀, v), hT⟩
          else pair.1 ⟨(u₀, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hT⟩⟩,
         fun v => ∑ t : Fin V₀, (enc1.β v) ^ t.1 * pair.2.1.2.2 t)
      have hφX_eq : ∀ ω : S.Ω,
          φX (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, (C_key ω.2, S.W_sub Tset ω)) =
            (fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω) := by
        intro ω
        refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
        · dsimp only [φX]; split_ifs with hT <;> rfl
        · dsimp only [φX]
          change _ = ∑ l : Fin p, (∑ i' ∈ P.A_set, enc2.α i' l) * recQ (u₀, v) (keyAssignFn (u₀, v) ω.2) l
          rw [hrecQ_eq (u₀, v) ω.2]
          exact (hQ_eq_P P.A_set u₀ v (Φ ω.2)).symm
      -- Mutual determinism between (C_key, W_T) and (P_poly, K_T):
      let φC : ((Fin V₀ → Fq) × ((∀ _ : Tset, Fin L → Fq) × (∀ i : Tset, S.ZType i.1))) →
          (((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin V₀ → Fq))) × (Tset → Fin L → Fq)) :=
        fun t => ((fun i => (t.2.2 i).1, (fun i => recQ i.1 (t.2.2 i), t.1)), t.2.1)
      let ψC : (((Tset → Fin L → Fq) × ((Tset → Fin p → Fq) × (Fin V₀ → Fq))) × (Tset → Fin L → Fq)) →
          ((Fin V₀ → Fq) × ((∀ _ : Tset, Fin L → Fq) × (∀ i : Tset, S.ZType i.1))) :=
        fun t => (t.1.2.2, (t.2, fun i => (t.1.1 i, fun j =>
          if hT0 : T = 0 then t.1.2.1 i ⟨j.1 + 1, by have hpZ : pZ = p - 1 := by simp [pZ, hT0]
                                                     omega⟩
          else t.1.2.1 i ⟨j.1, by have hpZ : pZ = p := by simp [pZ, hT0]
                                  omega⟩)))
      have hφC_eq : ∀ ω : S.Ω, φC (P_poly P.A_set u₀ (Φ ω.2), S.K_T Tset ω) = (C_key ω.2, S.W_sub Tset ω) := fun ω =>
        Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => hrecQ_eq i.1 ω.2) rfl)) rfl
      have hψC_eq : ∀ ω : S.Ω, ψC (C_key ω.2, S.W_sub Tset ω) = (P_poly P.A_set u₀ (Φ ω.2), S.K_T Tset ω) := fun _ => rfl
      have hI_given_P : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω))
          (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.K_T Tset ω)) = 0 := by
        have hI_X : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
            (fun ω => (fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω))
            (fun ω => (C_key ω.2, S.W_sub Tset ω)) = 0 := by
          have hcr := rvIc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset))
            (fun ω => A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2)
            (fun ω => (C_key ω.2, S.W_sub Tset ω))
            (fun ω => (C_key ω.2, S.W_sub Tset ω))
          have h0_self : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
              (fun ω => (C_key ω.2, S.W_sub Tset ω))
              (fun ω => (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, (C_key ω.2, S.W_sub Tset ω))) = 0 := by
            rw [rvIc_symm, rvIc_eq_sub]
            have hd : rvHc S.dist (fun ω => (C_key ω.2, S.W_sub Tset ω))
                (fun ω => (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, (C_key ω.2, S.W_sub Tset ω))) = 0 :=
              rvHc_eq_zero_of_det _ _ _ Prod.snd fun _ => rfl
            have hnn := rvHc_nonneg S.dist
              (fun ω => (C_key ω.2, S.W_sub Tset ω))
              (fun ω => (S.W_sub (Finset.univ \ Tset) ω,
                (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, (C_key ω.2, S.W_sub Tset ω))))
            have hred := rvHc_conditioning_reduces S.dist (fun ω => (C_key ω.2, S.W_sub Tset ω))
              (S.W_sub (Finset.univ \ Tset))
              (fun ω => (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, (C_key ω.2, S.W_sub Tset ω)))
            linarith
          have hpair0 : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
              (fun ω => (A_obs (S.W_sub (Finset.univ \ Tset) ω) + B_obs ω.2, (C_key ω.2, S.W_sub Tset ω)))
              (fun ω => (C_key ω.2, S.W_sub Tset ω)) = 0 := by linarith
          have hdp := rvIc_zero_of_comp_right S.dist _ _ φX _ hpair0
          simpa only [hφX_eq] using hdp
        rw [rvIc_eq_sub] at hI_X ⊢
        have hc1 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (P_poly P.A_set u₀ (Φ ω.2), S.K_T Tset ω)) φC
        have hc2 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (C_key ω.2, S.W_sub Tset ω)) ψC
        simp only [hφC_eq] at hc1; simp only [hψC_eq] at hc2
        have hc3 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => ((fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω),
            (P_poly P.A_set u₀ (Φ ω.2), S.K_T Tset ω)))
          (fun t => (t.1, φC t.2))
        have hc4 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => ((fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω),
            (C_key ω.2, S.W_sub Tset ω)))
          (fun t => (t.1, ψC t.2))
        simp only [hφC_eq] at hc3; simp only [hψC_eq] at hc4
        linarith
      have hcr_fin := rvIc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset))
        (fun ω => P_poly P.A_set u₀ (Φ ω.2))
        (fun ω => (fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω))
        (S.K_T Tset)
      have hpair_zero : rvIc S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (P_poly P.A_set u₀ (Φ ω.2), (fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω)))
          (S.K_T Tset) = 0 := by linarith
      have hsdiff_zero := rvIc_zero_of_comp_right S.dist (S.W_sub (Finset.univ \ Tset))
        (fun ω => (P_poly P.A_set u₀ (Φ ω.2), (fun v => S.X1_rv (u₀, v) ω, fun v => S.X2_rv (u₀, v) P.A_set ω)))
        (fun t => (t.2.1, fun v : (Finset.univ.filter fun v : Fin V => (u₀, v) ∈ P.A_set) => t.2.2 v.1))
        (S.K_T Tset) hpair_zero
      exact rvIc_W_all_of_W_sdiff S Tset (fun ω => (S.X1_cluster u₀ ω, S.X2_cluster u₀ P.A_set ω))
        (S.K_T Tset) ⟨fun t => t.1, fun _ => rfl⟩ hsdiff_zero
  -- Compute exact rates of S!
  have hRX1 : S.R_X1 = 1 := by
    unfold Scheme.R_X1; simp only [S]
    rw [S.log2_card_vec]; exact div_self (ne_of_gt S.L_log2_pos)
  have hRY1 : S.R_Y1 = 1 := by
    unfold Scheme.R_Y1; simp only [S]
    rw [S.log2_card_vec]; exact div_self (ne_of_gt S.L_log2_pos)
  have hxR : S.xRate = 1 / (L : ℝ) := by
    unfold Scheme.xRate; simp only [S]
    rw [div_mul_eq_div_div, div_right_comm, div_self (ne_of_gt S.log2_card_Fq_pos)]
  have hyR : S.yRate = (m : ℝ) / (L : ℝ) := by
    unfold Scheme.yRate; simp only [S]
    have hcard : log2 (Fintype.card (Fin m → Fq) : ℝ) = (m : ℝ) * log2 (Fintype.card Fq : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]
    rw [hcard, mul_div_mul_right _ _ (ne_of_gt S.log2_card_Fq_pos)]
  have hRZ_le : S.R_Z ≤ 1 + (pZ : ℝ) / (L : ℝ) := by
    have hne : (Finset.univ : Finset (User U V)).Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    unfold Scheme.R_Z; rw [dite_eq_left hne]
    rw [div_le_iff₀ S.L_log2_pos, Finset.sup'_le_iff]
    intro i _
    have hub := rvH_le_log2_card S.dist (S.Z_rv i)
    have hcard : log2 (Fintype.card ((Fin L → Fq) × (Fin pZ → Fq)) : ℝ) =
        ((L : ℝ) + (pZ : ℝ)) * log2 (Fintype.card Fq : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      unfold log2; push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have halg : (1 + (pZ : ℝ) / (L : ℝ)) * ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) =
        ((L : ℝ) + (pZ : ℝ)) * log2 (Fintype.card Fq : ℝ) := by
      field_simp [ne_of_gt hL_posR]
    linarith
  have hRS_eq : S.R_Sigma = (Rstar : ℝ) / (L : ℝ) := by
    unfold Scheme.R_Sigma rvH Scheme.ZSigma_rv
    have hmap : S.dist.map (fun ω => ω.2) = ProbDist.uniform (α := Fin Rstar → Fq) := by
      have h1 := map_prod_snd (ProbDist.uniform (α := User U V → Fin L → Fq))
        (ProbDist.uniform (α := Fin Rstar → Fq)) id
      simpa only [S, Scheme.dist, id_eq] using h1.trans (probDist_map_id _)
    rw [hmap, shannonEntropy_uniform_card]
    have hcard : log2 (Fintype.card (Fin Rstar → Fq) : ℝ) = (Rstar : ℝ) * log2 (Fintype.card Fq : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]
    rw [hcard, mul_div_mul_right _ _ (ne_of_gt S.log2_card_Fq_pos)]
  have hRZ_eq_T1 : 1 ≤ T → S.R_Z = 1 + (p : ℝ) / (L : ℝ) ∧
      ∀ i : User U V, rvH S.dist (S.Z_rv i) = S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    intro hT1
    have hTne : T ≠ 0 := by omega
    have hpZ_eq : pZ = p := by simp [pZ, hTne]
    have hne : (Finset.univ : Finset (User U V)).Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    have hH_eq : ∀ i : User U V,
        rvH S.dist (S.Z_rv i) = ((L : ℝ) + (p : ℝ)) * log2 (Fintype.card Fq : ℝ) := by
      intro i
      -- Step 1: evalB_i i is nonzero (from enc1.hPriv {i}), so ∃ R₁ with evalB_i i R₁ = 1!
      have hB_rk := (enc1.hPriv {i} (by simp; omega)).1
      have hsum_one : (∑ u : Fin U, min (({i} : Finset (User U V)).filter (fun j => j.1 = u)).card V₀) = 1 := by
        rw [Finset.sum_eq_single i.1]
        · have hf : ({i} : Finset (User U V)).filter (fun j => j.1 = i.1) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; rfl
          rw [hf, Finset.card_singleton, Nat.min_eq_left hV0]
        · intro u _ hne'
          have hf : ({i} : Finset (User U V)).filter (fun j => j.1 = u) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro rfl; exact Ne.symm hne'
          rw [hf, Finset.card_empty, Nat.min_eq_left (Nat.zero_le _)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_one] at hB_rk
      have hexR0 : ∃ R₀ : Fin T → Fq, evalB_i i R₀ ≠ 0 := by
        by_contra h0; push Not at h0
        have hbot : LinearMap.range (evalB_T {i}) = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨R, rfl⟩; funext ⟨j, hj⟩
          have hji : j = i := Finset.mem_singleton.mp hj
          subst hji; exact h0 R
        change Module.finrank Fq (LinearMap.range (evalB_T {i})) = 1 at hB_rk
        rw [hbot, finrank_bot] at hB_rk; omega
      obtain ⟨R₀, hR₀⟩ := hexR0
      let R₁ : Fin T → Fq := (evalB_i i R₀)⁻¹ • R₀
      have hR₁ : evalB_i i R₁ = 1 := by simp [R₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hR₀]
      -- Step 2: (N_i i).prod (Q_i i) is surjective onto (Fin L → Fq) × (Fin p → Fq)!
      have hsurj_unc : Function.Surjective ((N_i i).prod (Q_i i)) := by
        rintro ⟨n_tgt, q_tgt⟩
        let E_vec : Fin p → Fin L → Fq := fun l =>
          if l = ⟨0, hp_pos⟩ then (enc2.α i ⟨0, hp_pos⟩)⁻¹ • n_tgt else 0
        let R_vec : Fin p → Fin T → Fq := fun l => (q_tgt l - evalA_i i (E_vec l)) • R₁
        refine ⟨eUnc.symm (E_vec, R_vec), Prod.ext ?_ ?_⟩
        · funext t
          change ∑ l : Fin p, enc2.α i l * (eUnc (eUnc.symm (E_vec, R_vec))).1 l t = n_tgt t
          rw [LinearEquiv.apply_symm_apply]
          rw [Finset.sum_eq_single (⟨0, hp_pos⟩ : Fin p)]
          · simp only [E_vec, ↓reduceIte, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ (enc2.h_nz i hp_pos), one_mul]
          · intro l _ hne'; simp only [E_vec, hne', ↓reduceIte, Pi.zero_apply, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · funext l
          change evalA_i i ((eUnc (eUnc.symm (E_vec, R_vec))).1 l) +
            evalB_i i ((eUnc (eUnc.symm (E_vec, R_vec))).2 l) = q_tgt l
          rw [LinearEquiv.apply_symm_apply]
          simp only [R_vec, map_smul, smul_eq_mul, hR₁, mul_one, add_sub_cancel]
      -- Step 3: Φ preserves range of f_chk (Sum.inl s_i) for Tset = {i}, hence ((N_i i).prod (Q_i i)).comp Φ is surjective!
      let P_all : AdmissiblePattern U U₀ V V₀ :=
        { A_u := fun _ => Finset.univ, hA := fun _ => by rw [Finset.card_univ, Fintype.card_fin]; omega
          B := Finset.univ, hB := by rw [Finset.card_univ, Fintype.card_fin]; omega
          C_u := fun _ => Finset.univ, hC_sub := fun _ _ => Finset.Subset.refl _
          hC_card := fun _ _ => by rw [Finset.card_univ, Fintype.card_fin]; omega
          D := Finset.univ, hD_sub := Finset.Subset.refl _
          hD_card := by rw [Finset.card_univ, Fintype.card_fin]; omega }
      let s_i : ι_srv := ⟨(P_all, {i}), by simp; omega⟩
      have hrg_eq : LinearMap.range ((f_chk (Sum.inl s_i)).comp Φ) = LinearMap.range (f_chk (Sum.inl s_i)) :=
        Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range Φ (f_chk (Sum.inl s_i))) (hΦ (Sum.inl s_i))
      have hsurj_comp : Function.Surjective (((N_i i).prod (Q_i i)).comp Φ) := by
        intro y
        obtain ⟨v, hv⟩ := hsurj_unc y
        have hmem : f_chk (Sum.inl s_i) v ∈ LinearMap.range ((f_chk (Sum.inl s_i)).comp Φ) := by
          rw [hrg_eq]; exact ⟨v, rfl⟩
        obtain ⟨z, hz⟩ := hmem
        refine ⟨z, ?_⟩
        have hN := congrFun (congrArg (fun x => x.2.1) hz) ⟨i, Finset.mem_singleton_self i⟩
        have hQ := congrFun (congrArg (fun x => x.2.2.1) hz) ⟨i, Finset.mem_singleton_self i⟩
        exact (Prod.ext hN hQ).trans hv
      -- Step 4: keyAssign i is surjective linear map (Fin Rstar → Fq) →ₗ[Fq] ((Fin L → Fq) × (Fin pZ → Fq))!
      let eZ : ((Fin L → Fq) × (Fin p → Fq)) ≃ₗ[Fq] ((Fin L → Fq) × (Fin pZ → Fq)) :=
        LinearEquiv.prodCongr (LinearEquiv.refl Fq _) (LinearEquiv.funCongrLeft Fq Fq (finCongr hpZ_eq))
      let ψ_i : (Fin Rstar → Fq) →ₗ[Fq] ((Fin L → Fq) × (Fin pZ → Fq)) :=
        eZ.toLinearMap.comp (((N_i i).prod (Q_i i)).comp Φ)
      have hψ_eq : (fun z => S.keyAssign i z) = ψ_i := by
        funext z; refine Prod.ext rfl (funext fun l => ?_)
        simp only [S, keyAssignFn, ψ_i, eZ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.funCongrLeft_apply,
          LinearMap.prod_apply, hTne, ↓reduceDIte]
        rfl
      have hmap : S.dist.map (S.Z_rv i) = ProbDist.uniform (α := (Fin L → Fq) × (Fin pZ → Fq)) := by
        have hZ : S.Z_rv i = fun ω => ψ_i ω.2 := funext fun ω => congrFun hψ_eq ω.2
        have h1 : S.dist.map (S.Z_rv i) = (ProbDist.uniform (α := Fin Rstar → Fq)).map ψ_i := by
          rw [hZ]
          simpa only [S, Scheme.dist] using
            map_prod_snd (ProbDist.uniform (α := User U V → Fin L → Fq))
              (ProbDist.uniform (α := Fin Rstar → Fq)) ψ_i
        rw [h1]
        exact uniform_map_linear_surj ψ_i (eZ.surjective.comp hsurj_comp)
      unfold rvH; rw [hmap, shannonEntropy_uniform_card]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hpZ_eq]
      have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      unfold log2; push_cast
      rw [Real.log_mul (ne_of_gt (pow_pos hq_pos L)) (ne_of_gt (pow_pos hq_pos p)),
        Real.log_pow, Real.log_pow]; ring
    have hRZ_val : S.R_Z = 1 + (p : ℝ) / (L : ℝ) := by
      unfold Scheme.R_Z; rw [dite_eq_left hne]
      have hsup : Finset.univ.sup' hne (fun i : User U V => rvH S.dist (S.Z_rv i)) =
          ((L : ℝ) + (p : ℝ)) * log2 (Fintype.card Fq : ℝ) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro i _; exact le_of_eq (hH_eq i)
        · obtain ⟨i₀, hi₀⟩ := hne
          exact le_trans (le_of_eq (hH_eq i₀).symm) (Finset.le_sup' (fun i => rvH S.dist (S.Z_rv i)) hi₀)
      rw [hsup]
      change ((L : ℝ) + (p : ℝ)) * log2 (Fintype.card Fq : ℝ) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) =
        1 + (p : ℝ) / (L : ℝ)
      rw [mul_div_mul_right _ _ (ne_of_gt S.log2_card_Fq_pos)]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)
      field_simp [hLne]
    refine ⟨hRZ_val, fun i => ?_⟩
    rw [hH_eq i, hRZ_val]
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)
    change ((L : ℝ) + (p : ℝ)) * log2 (Fintype.card Fq : ℝ) =
      (1 + (p : ℝ) / (L : ℝ)) * ((L : ℝ) * log2 (Fintype.card Fq : ℝ))
    field_simp [hLne]
  exact ⟨S, hval, ⟨RingEquiv.refl Fq⟩, rfl, hRX1, hRY1, hxR, hyR, hRZ_le,
    by dsimp only [Rstar] at hRS_eq; push_cast at hRS_eq ⊢; exact hRS_eq, hRZ_eq_T1⟩

/-- **Theorem 1, Part 2 (`thm:comm-achiev`, Eqs. 8–9 — Achievability of both vertices and full communication boundary)**:
    For every admissible `(U, U₀, V, V₀, T)`:
    1. Both extreme-point tuples `q(b)` (`b ∈ {0, r}`) with
       `(R_{X_1}, R_{Y_1}, x, y, R_Z, R_Σ) = (1, 1, 1/L_b, m_b/L_b, 1 + (p - 1_{T=0})/L_b, R*(b)/L_b)`
       lie in `R_star U U₀ V V₀ T` (and in fact are realized by finite-blocklength valid schemes over
       a common sufficiently large prime field `ZMod q`).
    2. Consequently, EVERY `(R_{X_1}, R_{Y_1}, x, y)` satisfying the five communication cuts (Eq. 10)
       is achievable in `R_star U U₀ V V₀ T` (i.e., `∃ R_Z R_Σ, ![R_{X_1}, R_{Y_1}, x, y, R_Z, R_Σ] ∈ R_star`). -/
theorem thm_comm_achiev_part2 {U U₀ V V₀ T : ℕ} (hadm : Admissible U U₀ V V₀ T) :
    (∀ b, b = 0 ∨ b = rParam V₀ T →
      (![1, 1, 1 / (LVertex U₀ V₀ T b : ℝ), (mVertex V₀ b : ℝ) / (LVertex U₀ V₀ T b : ℝ),
        1 + ((pParam U V T - if T = 0 then 1 else 0 : ℕ) : ℝ) / (LVertex U₀ V₀ T b : ℝ),
        (max ((T + U) * LVertex U₀ V₀ T b + T * pParam U V T)
          ((T + V) * LVertex U₀ V₀ T b + T * pParam U V T + min V₀ (LVertex U₀ V₀ T b)) : ℝ) /
            (LVertex U₀ V₀ T b : ℝ)] : Fin 6 → ℝ) ∈ R_star U U₀ V V₀ T) ∧
    (∀ RX1 RY1 x y : ℝ,
      1 ≤ RX1 → 1 ≤ RY1 →
      1 ≤ (kParam U₀ V₀ T : ℝ) * x →
      1 ≤ (hParam U₀ V₀ T : ℝ) * y →
      1 ≤ ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y + ((V₀ - rParam V₀ T : ℕ) : ℝ) * x →
      ∃ RZ RS : ℝ, (![RX1, RY1, x, y, RZ, RS] : Fin 6 → ℝ) ∈ R_star U U₀ V V₀ T) := by
  obtain ⟨Q₀, hQ₀⟩ := exists_vertex_scheme hadm (Or.inl rfl)
  obtain ⟨Qr, hQr⟩ := exists_vertex_scheme hadm (Or.inr rfl)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max Q₀ Qr)
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  obtain ⟨S₀, hval₀, ⟨eFq₀⟩, _, hRX₀, hRY₀, hx₀, hy₀, hRZ₀, hRS₀, _⟩ :=
    hQ₀ (ZMod q) (by rw [hcard]; exact le_trans (le_max_left _ _) hq_ge)
  obtain ⟨Sr, hvalr, ⟨eFqr⟩, _, hRXr, hRYr, hxr, hyr, hRZr, hRSr, _⟩ :=
    hQr (ZMod q) (by rw [hcard]; exact le_trans (le_max_right _ _) hq_ge)
  have hmem_vtx : ∀ b, b = 0 ∨ b = rParam V₀ T →
      (![1, 1, 1 / (LVertex U₀ V₀ T b : ℝ), (mVertex V₀ b : ℝ) / (LVertex U₀ V₀ T b : ℝ),
        1 + ((pParam U V T - if T = 0 then 1 else 0 : ℕ) : ℝ) / (LVertex U₀ V₀ T b : ℝ),
        (max ((T + U) * LVertex U₀ V₀ T b + T * pParam U V T)
          ((T + V) * LVertex U₀ V₀ T b + T * pParam U V T + min V₀ (LVertex U₀ V₀ T b)) : ℝ) /
            (LVertex U₀ V₀ T b : ℝ)] : Fin 6 → ℝ) ∈ R_star U U₀ V V₀ T := by
    intro b hb
    rcases hb with rfl | rfl
    · refine subset_closure ⟨S₀.rateTuple, ⟨S₀, hval₀, rfl⟩, fun j => ?_⟩
      fin_cases j
      · simp [Scheme.rateTuple, hRX₀]
      · simp [Scheme.rateTuple, hRY₀]
      · simp [Scheme.rateTuple, hx₀]
      · simp [Scheme.rateTuple, hy₀]
      · simp [Scheme.rateTuple]; exact hRZ₀
      · simp [Scheme.rateTuple]; push_cast at hRS₀ ⊢; exact le_of_eq hRS₀
    · refine subset_closure ⟨Sr.rateTuple, ⟨Sr, hvalr, rfl⟩, fun j => ?_⟩
      fin_cases j
      · simp [Scheme.rateTuple, hRXr]
      · simp [Scheme.rateTuple, hRYr]
      · simp [Scheme.rateTuple, hxr]
      · simp [Scheme.rateTuple, hyr]
      · simp [Scheme.rateTuple]; exact hRZr
      · simp [Scheme.rateTuple]; push_cast at hRSr ⊢; exact le_of_eq hRSr
  refine ⟨hmem_vtx, fun RX1 RY1 x y hRX hRY hcut3 hcut4 hcut5 => ?_⟩
  -- By comm_polyhedron_extreme_points, (x, y) dominates a convex combination of (x_0, y_0) and (x_r, y_r)!
  obtain ⟨lam, hlam0, hlam1, hx_dom, hy_dom⟩ :=
    (comm_polyhedron_extreme_points hadm).2.2.1 x y hcut3 hcut4 hcut5
  let eFq : S₀.Fq ≃+* Sr.Fq := eFq₀.trans eFqr.symm
  have hts := time_sharing_R_star S₀ Sr eFq hval₀ hvalr lam hlam0 hlam1
  let RZ := (1 - lam) * S₀.R_Z + lam * Sr.R_Z
  let RS := (1 - lam) * S₀.R_Sigma + lam * Sr.R_Sigma
  have hup : ∀ {p q : Fin 6 → ℝ}, p ∈ R_star U U₀ V V₀ T → (∀ j, p j ≤ q j) → q ∈ R_star U U₀ V V₀ T := by
    intro p q hp hle
    rw [R_star, Metric.mem_closure_iff] at hp ⊢
    intro ε hε
    obtain ⟨p', ⟨r', hr', hr'p'⟩, hdist⟩ := hp ε hε
    refine ⟨fun j => p' j + (q j - p j), ⟨r', hr', fun j => by linarith [hr'p' j, hle j]⟩, ?_⟩
    rw [dist_pi_lt_iff hε] at hdist ⊢
    intro j; have := hdist j
    rw [Real.dist_eq] at this ⊢
    simpa [show q j - (p' j + (q j - p j)) = p j - p' j by ring] using this
  refine ⟨RZ, RS, hup hts fun j => ?_⟩
  fin_cases j
  · simp [Scheme.rateTuple, hRX₀, hRXr]; linarith
  · simp [Scheme.rateTuple, hRY₀, hRYr]; linarith
  · simp only [Scheme.rateTuple, hx₀, hxr, Matrix.cons_val_two, Matrix.head_cons]
    exact hx_dom
  · simp only [Scheme.rateTuple, hy₀, hyr, Matrix.cons_val_three, Matrix.head_cons]
    exact hy_dom
  · simp [Scheme.rateTuple, RZ]
  · simp [Scheme.rateTuple, RS]

/-- **Theorem 2, Part 3 (Exact realized excess key rate at `T = 1`, vertex `b = 0`, Eq. 14)**:
    For every admissible `(U, U₀, V, V₀, 1)`, there exists a realized rate tuple
    `p ∈ R_real U U₀ V V₀ 1` attaining `p 0 = 1`, `p 2 = 1 / (U₀ V₀ - 1)`,
    `p 3 = V₀ / (U₀ V₀ - 1)`, and exact excess key rate
    `p 5 - p 4 = max U (V + V₀ / (U₀ V₀ - 1))`. -/
theorem thm_cluster_mi_part3_achiev_b0 {U U₀ V V₀ : ℕ} (hadm : Admissible U U₀ V V₀ 1) :
    ∃ p ∈ R_real U U₀ V V₀ 1,
      p 0 = 1 ∧
      p 2 = 1 / ((U₀ * V₀ - 1 : ℕ) : ℝ) ∧
      p 3 = (V₀ : ℝ) / ((U₀ * V₀ - 1 : ℕ) : ℝ) ∧
      p 5 - p 4 = max (U : ℝ) ((V : ℝ) + (V₀ : ℝ) / ((U₀ * V₀ - 1 : ℕ) : ℝ)) := by
  have ⟨hU0, _, hV0, _, hT⟩ := hadm
  obtain ⟨Q₀, hQ₀⟩ := exists_vertex_scheme hadm (Or.inl rfl)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes Q₀
  haveI : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨S, hval, _, _, hRX1, _, hxR, hyR, _, hRS, hRZ_eq⟩ :=
    hQ₀ (ZMod q) (by rw [ZMod.card]; exact hq_ge)
  have hRZ := (hRZ_eq (le_refl 1)).1
  have hL0 : LVertex U₀ V₀ 1 0 = U₀ * V₀ - 1 := by
    have ⟨_, _, _, _, _, hL, _, _, _⟩ := admissible_facts hadm
    exact hL
  have hm0 : mVertex V₀ 0 = V₀ := by unfold mVertex; omega
  have hV0_le_k : V₀ ≤ U₀ * V₀ - 1 := by
    have h1 : 2 * V₀ ≤ U₀ * V₀ := Nat.mul_le_mul_right V₀ hU0
    omega
  have hk_pos : (0 : ℝ) < ((U₀ * V₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨S.rateTuple, ⟨S, hval, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp [Scheme.rateTuple, hRX1]
  · simp only [Scheme.rateTuple, hxR, hL0, Matrix.cons_val_two, Matrix.head_cons]
  · simp only [Scheme.rateTuple, hyR, hL0, hm0, Matrix.cons_val_three, Matrix.head_cons]
  · simp only [Scheme.rateTuple, Matrix.cons_val]
    rw [hRS, hRZ, hL0, Nat.min_eq_left hV0_le_k]
    set k : ℝ := ((U₀ * V₀ - 1 : ℕ) : ℝ)
    set pR : ℝ := (pParam U V 1 : ℝ)
    have hkne : k ≠ 0 := ne_of_gt hk_pos
    push_cast
    simp only [Nat.cast_one, one_mul]
    by_cases hcmp : (1 + (U : ℝ)) * k + pR ≥ (1 + (V : ℝ)) * k + pR + (V₀ : ℝ)
    · rw [max_eq_left hcmp, max_eq_left]
      · field_simp [hkne]; ring
      · rw [← mul_le_mul_iff_left₀ hk_pos]; field_simp [hkne]; linarith
    · push_neg at hcmp
      rw [max_eq_right (le_of_lt hcmp), max_eq_right]
      · field_simp [hkne]; ring
      · rw [← mul_le_mul_iff_left₀ hk_pos]; field_simp [hkne]; linarith

/-- **Theorem 2, Part 3 (Pareto-segment realized excess key rate for `T = 1, U ≥ V + 1`)**:
    For every admissible `(U, U₀, V, V₀, 1)` with `V + 1 ≤ U` and every `(x, y)` on the
    Pareto segment (`1 ≤ k * x`, `1 ≤ h * y`, `(h - 1) * y + (V₀ - r) * x = 1`),
    there exists `p ∈ R_real_cl U U₀ V V₀ 1` with `p 0 = 1`, `p 2 = x`, `p 3 = y`,
    and exact excess key rate `p 5 - p 4 = U`. -/
theorem thm_cluster_mi_part3_achiev_pareto {U U₀ V V₀ : ℕ} (hadm : Admissible U U₀ V V₀ 1)
    (hUV : V + 1 ≤ U) (x y : ℝ)
    (hcut3 : 1 ≤ (kParam U₀ V₀ 1 : ℝ) * x)
    (hcut4 : 1 ≤ (hParam U₀ V₀ 1 : ℝ) * y)
    (hpareto : ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) * y + ((V₀ - rParam V₀ 1 : ℕ) : ℝ) * x = 1) :
    ∃ p ∈ R_real_cl U U₀ V V₀ 1, p 0 = 1 ∧ p 2 = x ∧ p 3 = y ∧ p 5 - p 4 = (U : ℝ) := by
  have ⟨hU0, _, hV0, _, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, hLr, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  obtain ⟨Q₀, hQ₀⟩ := exists_vertex_scheme hadm (Or.inl rfl)
  obtain ⟨Qr, hQr⟩ := exists_vertex_scheme hadm (Or.inr rfl)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max Q₀ Qr)
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  obtain ⟨S₀, hval₀, ⟨eFq₀⟩, _, hRX₀, _, hx₀, hy₀, _, hRS₀, hRZ₀_eq⟩ :=
    hQ₀ (ZMod q) (by rw [hcard]; exact le_trans (le_max_left _ _) hq_ge)
  obtain ⟨Sr, hvalr, ⟨eFqr⟩, _, hRXr, _, hxr, hyr, _, hRSr, hRZr_eq⟩ :=
    hQr (ZMod q) (by rw [hcard]; exact le_trans (le_max_right _ _) hq_ge)
  have hRZ₀ := (hRZ₀_eq (le_refl 1)).1
  have hRZr := (hRZr_eq (le_refl 1)).1
  have hU₀_unif := (hRZ₀_eq (le_refl 1)).2
  have hUr_unif := (hRZr_eq (le_refl 1)).2
  -- For both vertices b ∈ {0, r}, since V + 1 ≤ U, R_Σ(b) - R_Z(b) = U!
  have hexcess : ∀ (S : Scheme U U₀ V V₀ 1) (b : ℕ), b = 0 ∨ b = rParam V₀ 1 →
      S.R_Z = 1 + (pParam U V 1 : ℝ) / (LVertex U₀ V₀ 1 b : ℝ) →
      S.R_Sigma = (max ((1 + U) * LVertex U₀ V₀ 1 b + 1 * pParam U V 1)
        ((1 + V) * LVertex U₀ V₀ 1 b + 1 * pParam U V 1 + min V₀ (LVertex U₀ V₀ 1 b)) : ℝ) /
          (LVertex U₀ V₀ 1 b : ℝ) →
      S.R_Sigma - S.R_Z = (U : ℝ) := by
    intro S b hb hRZ hRS
    have hLb_pos : 0 < LVertex U₀ V₀ 1 b := by rcases hb with rfl | rfl <;> omega
    have hLb_posR : (0 : ℝ) < (LVertex U₀ V₀ 1 b : ℝ) := Nat.cast_pos.mpr hLb_pos
    have hLb_ne : (LVertex U₀ V₀ 1 b : ℝ) ≠ 0 := ne_of_gt hLb_posR
    have hge : (1 + V) * LVertex U₀ V₀ 1 b + 1 * pParam U V 1 + min V₀ (LVertex U₀ V₀ 1 b) ≤
        (1 + U) * LVertex U₀ V₀ 1 b + 1 * pParam U V 1 := by
      have hmin : min V₀ (LVertex U₀ V₀ 1 b) ≤ LVertex U₀ V₀ 1 b := Nat.min_le_right _ _
      have hstep : (1 + V + 1) * LVertex U₀ V₀ 1 b ≤ (1 + U) * LVertex U₀ V₀ 1 b :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    have hgeR : (1 + (V : ℝ)) * (LVertex U₀ V₀ 1 b : ℝ) + 1 * (pParam U V 1 : ℝ) +
        ((min V₀ (LVertex U₀ V₀ 1 b) : ℕ) : ℝ) ≤
        (1 + (U : ℝ)) * (LVertex U₀ V₀ 1 b : ℝ) + 1 * (pParam U V 1 : ℝ) := by exact_mod_cast hge
    rw [hRS, hRZ, max_eq_left hgeR]
    field_simp [hLb_ne]; ring
  have hex₀ : S₀.R_Sigma - S₀.R_Z = (U : ℝ) := hexcess S₀ 0 (Or.inl rfl) hRZ₀ hRS₀
  have hexr : Sr.R_Sigma - Sr.R_Z = (U : ℝ) := hexcess Sr (rParam V₀ 1) (Or.inr rfl) hRZr hRSr
  -- Express (x, y) as an exact convex combination (1 - lam) • (x_0, y_0) + lam • (x_r, y_r):
  obtain ⟨lam, hlam0, hlam1, hx_le, hy_le⟩ :=
    (comm_polyhedron_extreme_points hadm).2.2.1 x y hcut3 hcut4 (le_of_eq hpareto.symm)
  -- Since (x_0, y_0) and (x_r, y_r) both lie on the Pareto line (h-1)*y + (V0-r)*x = 1 with positive coeffs,
  -- hx_le and hy_le must BOTH be equalities!
  have hline_vtx : ∀ b, b = 0 ∨ b = rParam V₀ 1 →
      ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) * ((mVertex V₀ b : ℝ) / (LVertex U₀ V₀ 1 b : ℝ)) +
      ((V₀ - rParam V₀ 1 : ℕ) : ℝ) * (1 / (LVertex U₀ V₀ 1 b : ℝ)) = 1 := by
    intro b hb
    rcases hb with rfl | rfl
    · have hm0 : mVertex V₀ 0 = V₀ := by unfold mVertex; omega
      have hL0_pos : (0 : ℝ) < (LVertex U₀ V₀ 1 0 : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hm0, hL0]; unfold kParam
      have h1 : (hParam U₀ V₀ 1 - 1) * V₀ + (V₀ - rParam V₀ 1) = U₀ * V₀ - 1 := by
        have hstep : (U₀ - aParam V₀ 1 - 1) * V₀ + V₀ = (U₀ - aParam V₀ 1) * V₀ := by
          have : U₀ - aParam V₀ 1 = (U₀ - aParam V₀ 1 - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, one_mul]
        have haV : aParam V₀ 1 * V₀ + rParam V₀ 1 = 1 := hdiv
        have hmul : (U₀ - aParam V₀ 1) * V₀ + aParam V₀ 1 * V₀ = U₀ * V₀ := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        unfold hParam; omega
      have h1R : ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) * (V₀ : ℝ) + ((V₀ - rParam V₀ 1 : ℕ) : ℝ) =
          ((U₀ * V₀ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [hL0] at hL0_pos; unfold kParam at hL0_pos
      field_simp [ne_of_gt hL0_pos]; linarith
    · have hmr : mVertex V₀ (rParam V₀ 1) = V₀ - rParam V₀ 1 := rfl
      have hLr_posR : (0 : ℝ) < (LVertex U₀ V₀ 1 (rParam V₀ 1) : ℝ) := Nat.cast_pos.mpr hLr_pos
      rw [hmr, hLr]
      have h1 : (hParam U₀ V₀ 1 - 1) * (V₀ - rParam V₀ 1) + (V₀ - rParam V₀ 1) =
          hParam U₀ V₀ 1 * (V₀ - rParam V₀ 1) := by
        have : hParam U₀ V₀ 1 = (hParam U₀ V₀ 1 - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.add_mul, one_mul]
      have h1R : ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) * ((V₀ - rParam V₀ 1 : ℕ) : ℝ) +
          ((V₀ - rParam V₀ 1 : ℕ) : ℝ) =
          (hParam U₀ V₀ 1 : ℝ) * ((V₀ - rParam V₀ 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h1ne : (hParam U₀ V₀ 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2ne : ((V₀ - rParam V₀ 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub1 : ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) + 1 = (hParam U₀ V₀ 1 : ℝ) := by
        exact_mod_cast (show hParam U₀ V₀ 1 - 1 + 1 = hParam U₀ V₀ 1 by omega)
      push_cast; field_simp [h1ne, h2ne]; linarith
  have hline_comb :
      ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) * ((1 - lam) * S₀.yRate + lam * Sr.yRate) +
      ((V₀ - rParam V₀ 1 : ℕ) : ℝ) * ((1 - lam) * S₀.xRate + lam * Sr.xRate) = 1 := by
    rw [hx₀, hxr, hy₀, hyr]
    have h0 := hline_vtx 0 (Or.inl rfl)
    have hr' := hline_vtx (rParam V₀ 1) (Or.inr rfl)
    calc ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) *
          ((1 - lam) * ((mVertex V₀ 0 : ℝ) / (LVertex U₀ V₀ 1 0 : ℝ)) +
            lam * ((mVertex V₀ (rParam V₀ 1) : ℝ) / (LVertex U₀ V₀ 1 (rParam V₀ 1) : ℝ))) +
        ((V₀ - rParam V₀ 1 : ℕ) : ℝ) *
          ((1 - lam) * (1 / (LVertex U₀ V₀ 1 0 : ℝ)) +
            lam * (1 / (LVertex U₀ V₀ 1 (rParam V₀ 1) : ℝ)))
        = (1 - lam) * (((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) * ((mVertex V₀ 0 : ℝ) / (LVertex U₀ V₀ 1 0 : ℝ)) +
            ((V₀ - rParam V₀ 1 : ℕ) : ℝ) * (1 / (LVertex U₀ V₀ 1 0 : ℝ))) +
          lam * (((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) * ((mVertex V₀ (rParam V₀ 1) : ℝ) / (LVertex U₀ V₀ 1 (rParam V₀ 1) : ℝ)) +
            ((V₀ - rParam V₀ 1 : ℕ) : ℝ) * (1 / (LVertex U₀ V₀ 1 (rParam V₀ 1) : ℝ))) := by ring
      _ = (1 - lam) * 1 + lam * 1 := by rw [h0, hr']
      _ = 1 := by ring
  have hc1_pos : (0 : ℝ) < ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc2_pos : (0 : ℝ) < ((V₀ - rParam V₀ 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← hx₀, ← hxr] at hx_le
  rw [← hy₀, ← hyr] at hy_le
  have hx_eq : (1 - lam) * S₀.xRate + lam * Sr.xRate = x := by
    by_contra hne
    have hlt : (1 - lam) * S₀.xRate + lam * Sr.xRate < x := lt_of_le_of_ne hx_le hne
    have hm1 := mul_le_mul_of_nonneg_left hy_le (le_of_lt hc1_pos)
    have hm2 := mul_lt_mul_of_pos_left hlt hc2_pos
    linarith
  have hy_eq : (1 - lam) * S₀.yRate + lam * Sr.yRate = y := by
    by_contra hne
    have hlt : (1 - lam) * S₀.yRate + lam * Sr.yRate < y := lt_of_le_of_ne hy_le hne
    have hm1 := mul_lt_mul_of_pos_left hlt hc1_pos
    have hm2 := mul_le_mul_of_nonneg_left hx_le (le_of_lt hc2_pos)
    linarith
  let eFq : S₀.Fq ≃+* Sr.Fq := eFq₀.trans eFqr.symm
  have hne_U : (Finset.univ : Finset (User U V)).Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have hts := time_sharing_R_real_cl_uniform S₀ Sr eFq hval₀ hvalr hU₀_unif hUr_unif hne_U lam hlam0 hlam1
  refine ⟨fun j => (1 - lam) * S₀.rateTuple j + lam * Sr.rateTuple j, hts, ?_, ?_, ?_, ?_⟩
  · simp [Scheme.rateTuple, hRX₀, hRXr]
  · simp only [Scheme.rateTuple, Matrix.cons_val_two, Matrix.head_cons]; exact hx_eq
  · simp only [Scheme.rateTuple, Matrix.cons_val_three, Matrix.head_cons]; exact hy_eq
  · simp only [Scheme.rateTuple, Matrix.cons_val]
    calc ((1 - lam) * S₀.R_Sigma + lam * Sr.R_Sigma) - ((1 - lam) * S₀.R_Z + lam * Sr.R_Z)
        = (1 - lam) * (S₀.R_Sigma - S₀.R_Z) + lam * (Sr.R_Sigma - Sr.R_Z) := by ring
      _ = (1 - lam) * (U : ℝ) + lam * (U : ℝ) := by rw [hex₀, hexr]
      _ = (U : ℝ) := by ring

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
