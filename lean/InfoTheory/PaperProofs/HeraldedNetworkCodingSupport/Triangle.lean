import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Heralded GHZ distribution on the EPR triangle at rate 2

The Ruzsa–Szemerédi construction: given a 3AP-free set `A ⊆ [0, n)`, the triangles
`τ = (x, a)` with `x < n`, `a ∈ A` and wire values `(u, v, w) = (x, x + a, x + 2a)` on the edges
`(0,1), (1,2), (2,0)` form an induced matching in the support of the triangle tensor over
`Fin (3n)`.  Each vertex projects onto the two coordinates it sees; 3AP-freeness forces any
triple of wire values compatible with three triangles to come from a single triangle, so the
contraction is exactly the GHZ demand tensor.  Behrend's bound on the Roth number then gives
rate `log (n |A|) / log (3n) → 2`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.Triangle

open InfoTheory.PaperProofs.HeraldedNetworkCoding

/-- Decoding of a message into a triangle `(x, a)`. -/
noncomputable def dec (n : ℕ) (A : Finset ℕ) (m : Fin (n * A.card)) : ℕ × ℕ :=
  ((finProdFinEquiv.symm m).1.val, ((A.equivFin.symm (finProdFinEquiv.symm m).2 : A) : ℕ))

theorem dec_inj (n : ℕ) (A : Finset ℕ) : Function.Injective (dec n A) := by
  intro m m' h
  simp only [dec, Prod.mk.injEq] at h
  apply finProdFinEquiv.symm.injective
  refine Prod.ext (Fin.ext h.1) ?_
  exact A.equivFin.symm.injective (Subtype.ext h.2)

theorem dec_fst_lt (n : ℕ) (A : Finset ℕ) (m : Fin (n * A.card)) : (dec n A m).1 < n :=
  (finProdFinEquiv.symm m).1.isLt

theorem dec_snd_mem (n : ℕ) (A : Finset ℕ) (m : Fin (n * A.card)) : (dec n A m).2 ∈ A :=
  (A.equivFin.symm (finProdFinEquiv.symm m).2).2

/-- The unique message seen at `v`. -/
def i0 (v : Fin Tri.nv) : Tri.Seen v := (Subtype.mk 0 (Finset.mem_univ v) :
  {i : Fin 1 // v ∈ Tri.sees i})

theorem seen_eq (v : Fin Tri.nv) (i : Tri.Seen v) : i = i0 v :=
  Subtype.ext (Subsingleton.elim _ _)

/-- Wire value of triangle `p = (x, a)` on edge `e`: `x + e · a`. -/
def wval (p : ℕ × ℕ) (e : Fin 3) : ℕ := p.1 + e.val * p.2

/-- The local 0/1 map at vertex `v`. -/
noncomputable def M (n : ℕ) (A : Finset ℕ) (v : Fin Tri.nv) (o : Tri.Out (n * A.card) v)
    (w : Tri.Inc v → Fin (3 * n)) (_ : Fin 1) : ℝ := by
  classical
  exact if ∀ e : Tri.Inc v, (w e : ℕ) = wval (dec n A (o (i0 v))) e.1 then 1 else 0

theorem consistent_iff (q : ℕ) (x : ∀ v, Tri.Out q v) :
    Tri.Consistent q x ↔ ∃ m, ∀ v, x v (i0 v) = m := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m 0, fun v => hm v (i0 v)⟩
  · rintro ⟨m, hm⟩
    refine ⟨fun _ => m, fun v i => ?_⟩
    rw [seen_eq v i]; exact hm v

theorem wval_lt (n : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a < n) (m : Fin (n * A.card)) (e : Fin 3) :
    wval (dec n A m) e < 3 * n := by
  have h1 := dec_fst_lt n A m
  have h2 := hA _ (dec_snd_mem n A m)
  have he : e.val ≤ 2 := by omega
  have : e.val * (dec n A m).2 ≤ 2 * (dec n A m).2 := Nat.mul_le_mul_right _ he
  unfold wval; omega

noncomputable def triHeralded (n : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a < n)
    (h3 : ThreeAPFree (A : Set ℕ)) :
    Tri.Heralded (n * A.card) (3 * n) 1 where
  M := M n A
  nonneg := by intro v x t s; unfold M; split_ifs <;> norm_num
  eq := by
    classical
    intro x
    -- the condition on the wires
    set C : (Fin Tri.b → Fin (3 * n)) → Prop := fun t =>
      ∀ v (e : Tri.Inc v), (t e.1 : ℕ) = wval (dec n A (x v (i0 v))) e.1 with hCdef
    have hprod : ∀ t : Fin Tri.b → Fin (3 * n),
        ∏ v, M n A v (x v) (Tri.localIn t v) 0 = if C t then 1 else 0 := by
      intro t
      by_cases h : C t
      · rw [ite_cond_eq_true _ _ (eq_true h)]
        refine Finset.prod_eq_one fun v _ => ?_
        unfold M
        exact ite_cond_eq_true _ _ (eq_true (h v))
      · rw [ite_cond_eq_false _ _ (eq_false h)]
        simp only [hCdef, not_forall] at h
        obtain ⟨v, e, he⟩ := h
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        unfold M
        exact ite_cond_eq_false _ _ (eq_false (fun hh => he (hh e)))
    simp only [Fin.sum_univ_one, hprod]
    unfold Net.demand
    by_cases hc : Tri.Consistent (n * A.card) x
    · simp only [hc, ↓reduceIte]
      obtain ⟨m, hm⟩ := (consistent_iff _ x).1 hc
      let ts : Fin Tri.b → Fin (3 * n) := fun e => ⟨wval (dec n A m) e, wval_lt n A hA m e⟩
      have hiff : ∀ t, C t ↔ t = ts := by
        intro t
        constructor
        · intro hC
          funext e
          have := hC (Tri.src e) (Subtype.mk e (Or.inl rfl))
          rw [hm] at this
          exact Fin.ext this
        · rintro rfl v e
          rw [hm]
      simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [hc, ↓reduceIte]
      have hnot : ∀ t, ¬ C t := by
        intro t hC
        apply hc
        rw [consistent_iff]
        refine ⟨x 0 (i0 0), ?_⟩
        have e00 := hC 0 (Subtype.mk ⟨0, by decide⟩ (by decide))
        have e02 := hC 0 (Subtype.mk ⟨2, by decide⟩ (by decide))
        have e10 := hC 1 (Subtype.mk ⟨0, by decide⟩ (by decide))
        have e11 := hC 1 (Subtype.mk ⟨1, by decide⟩ (by decide))
        have e21 := hC 2 (Subtype.mk ⟨1, by decide⟩ (by decide))
        have e22 := hC 2 (Subtype.mk ⟨2, by decide⟩ (by decide))
        simp only [wval] at e00 e02 e10 e11 e21 e22
        set p0 := dec n A (x 0 (i0 0)) with hp0
        set p1 := dec n A (x 1 (i0 1)) with hp1
        set p2 := dec n A (x 2 (i0 2)) with hp2
        have hX01 : p0.1 = p1.1 := by omega
        have hap : p2.2 + p1.2 = p0.2 + p0.2 := by
          simp only [one_mul] at e11 e21
          omega
        have ha20 : p2.2 = p0.2 := h3 (dec_snd_mem n A _) (dec_snd_mem n A _) (dec_snd_mem n A _) hap
        have ha10 : p1.2 = p0.2 := by omega
        have hX20 : p2.1 = p0.1 := by
          simp only [one_mul] at e11 e21
          omega
        intro v
        fin_cases v
        · rfl
        · exact dec_inj n A (Prod.ext hX01.symm ha10)
        · exact dec_inj n A (Prod.ext hX20 ha20)
      simp only [hnot, ite_false, Finset.sum_const_zero]

theorem tri_construction (n : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a < n)
    (h3 : ThreeAPFree (A : Set ℕ)) :
    Nonempty (Tri.Heralded (n * A.card) (3 * n) 1) :=
  ⟨triHeralded n A hA h3⟩

theorem tri_construction_01 (n : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a < n)
    (h3 : ThreeAPFree (A : Set ℕ)) :
    ∃ H : Tri.Heralded (n * A.card) (3 * n) 1, Tri.ZeroOneHeralded H :=
  ⟨triHeralded n A hA h3, fun v x t s => by
    change M n A v x t s = 0 ∨ M n A v x t s = 1
    unfold M; split_ifs <;> simp⟩

/-- Behrend's bound in the form needed for the rate. -/
theorem rate_ineq (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ c : ℕ, (n : ℝ) * Real.exp (-4 * √(Real.log n)) ≤ c →
      (2 - ε) * Real.log (3 * n) ≤ Real.log ((n : ℝ) * c) := by
  set S : ℝ := max 1 (8 / ε)
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS8 : 8 / ε ≤ S := le_max_right _ _
  refine ⟨⌈Real.exp (S ^ 2)⌉₊, ?_, ?_⟩
  · have : (2 : ℝ) ≤ ⌈Real.exp (S ^ 2)⌉₊ := by
      refine le_trans ?_ (Nat.le_ceil _)
      have h1 : (1 : ℝ) ≤ S ^ 2 := by nlinarith
      have := Real.add_one_le_exp (S ^ 2)
      linarith
    exact_mod_cast this
  intro c hc
  set n := ⌈Real.exp (S ^ 2)⌉₊
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
  set L := Real.log n
  have hL : S ^ 2 ≤ L := by
    rw [Real.le_log_iff_exp_le hnpos]; exact Nat.le_ceil _
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  set s := √L
  have hsS : S ≤ s := (Real.le_sqrt (by linarith) hL0).2 hL
  have hsL : s ^ 2 = L := Real.sq_sqrt hL0
  have hlow : 0 < (n : ℝ) * Real.exp (-4 * s) := by positivity
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le hlow hc
  have hlogc : L - 4 * s ≤ Real.log c := by
    have := Real.log_le_log hlow hc
    rw [Real.log_mul hnpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  rw [Real.log_mul hnpos.ne' hcpos.ne', Real.log_mul (by norm_num) hnpos.ne']
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hlog3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hεs : 8 ≤ ε * s := by
    have := (div_le_iff₀' hε).1 (le_trans hS8 hsS)
    linarith
  have hs1 : 1 ≤ s := le_trans hS1 hsS
  -- (2-ε)(log 3 + s²) ≤ 2 s² - 4 s
  have key : 2 * Real.log 3 + 4 * s ≤ ε * s ^ 2 := by nlinarith
  nlinarith

theorem tri_achievable : Tri.HeraldedAchievable 2 := by
  intro ε hε
  obtain ⟨n, hn2, hrate⟩ := rate_ineq ε hε
  obtain ⟨A, hAsub, hAcard, hA3⟩ := rothNumberNat_spec n
  have hA : ∀ a ∈ A, a < n := fun a ha => Finset.mem_range.1 (hAsub ha)
  refine ⟨n * A.card, 3 * n, 1, by omega, le_rfl, tri_construction n A hA hA3, ?_, ?_⟩
  · have hc : (n : ℝ) * Real.exp (-4 * √(Real.log n)) ≤ (A.card : ℕ) := by
      rw [hAcard]; exact Behrend.roth_lower_bound
    have := hrate _ hc
    unfold log2
    push_cast
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  · have hD : (1 : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by
      have : 1 ≤ 3 * n := by omega
      exact_mod_cast this
    have : 0 ≤ log2 ((3 * n : ℕ) : ℝ) :=
      div_nonneg (Real.log_nonneg hD) (Real.log_nonneg one_le_two)
    simp only [Nat.cast_one, log2, Real.log_one, zero_div]
    exact mul_nonneg hε.le this

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Triangle
