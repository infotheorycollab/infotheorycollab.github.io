import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.Base
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lemmas 1 and 3: Exponential-Polynomial Zero Counts, Laplace Zero Counts, and Eventual-Sign Propagation

Formalizes:
- Lemma 1 Part 1 (`expPoly_zero_count_le`, `expPoly_linIndep`):
  An exponential polynomial $Q(t) = \sum_{i=1}^k P_i(t) e^{-r_i t} \not\equiv 0$ with distinct
  real exponents and $\deg P_i \le d_i$ has at most $\sum_i (d_i + 1) - 1$ zeros on $(0,\infty)$
  counting multiplicity, and the functions $t^j e^{-r_i t}$ are linearly independent on $(0,\infty)$.
- Lemma 1 Part 2 (`laplace_zero_count_le`):
  The Laplace transform of a nonzero continuous function $V$ with at most $k$ sign changes on
  $(0,\infty)$ has at most $k$ zeros on $(0,\infty)$ counting multiplicity.
- Lemma 3 (`saturated_eventual_sign`):
  Saturated eventual-sign propagation for exponential polynomials with $d_1 = \dots = d_{m-1} = 1$
  and $d_m \in \{0, 1\}$.
-/

open Filter MeasureTheory Set Polynomial
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Zeros with multiplicity on `(0, ∞)` and Rolle's theorem -/

/-- `h` vanishes to order at least `m` at `z`: all derivatives of order `< m` vanish at `z`. -/
def VanishesToOrder (h : ℝ → ℝ) (z : ℝ) (m : ℕ) : Prop :=
  ∀ k < m, iteratedDeriv k h z = 0

/-- `h` has at most `N` positive zeros counted with multiplicity. -/
def HasAtMostPosZerosWithMult (h : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ (s : ℕ) (z : Fin s → ℝ) (m : Fin s → ℕ),
    StrictMono z → (∀ i, 0 < z i) → (∀ i, 1 ≤ m i) →
    (∀ i, VanishesToOrder h (z i) (m i)) →
    ∑ i, m i ≤ N

lemma vanishesToOrder_mono {h : ℝ → ℝ} {z : ℝ} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (hvan : VanishesToOrder h z m₂) : VanishesToOrder h z m₁ :=
  fun k hk => hvan k (lt_of_lt_of_le hk hle)

lemma hasAtMostPosZerosWithMult_mono {h : ℝ → ℝ} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂)
    (hz : HasAtMostPosZerosWithMult h N₁) : HasAtMostPosZerosWithMult h N₂ :=
  fun s z m hsm hpos hm hv => (hz s z m hsm hpos hm hv).trans hle

lemma vanishesToOrder_deriv {h : ℝ → ℝ} {z : ℝ} {m : ℕ}
    (hvan : VanishesToOrder h z m) : VanishesToOrder (deriv h) z (m - 1) := by
  intro k hk
  rw [← iteratedDeriv_succ']
  exact hvan (k + 1) (by omega)

lemma vanishesToOrder_congr_nhds {f g : ℝ → ℝ} {z : ℝ} {m : ℕ}
    (hfg : f =ᶠ[𝓝 z] g) (hf : VanishesToOrder f z m) : VanishesToOrder g z m := by
  intro k hk
  rw [← hfg.iteratedDeriv_eq k]
  exact hf k hk

/-- Multiplying by a function smooth at `z` preserves vanishing to order `m`. -/
lemma vanishesToOrder_mul_left {g h : ℝ → ℝ} {z : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g z) (hh : ContDiffAt ℝ (⊤ : ℕ∞) h z)
    (hvan : VanishesToOrder h z m) : VanishesToOrder (fun x => g x * h x) z m := by
  intro k hk
  have hmul : iteratedDeriv k (fun x => g x * h x) z =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i g z * iteratedDeriv (k - i) h z := by
    have := iteratedDeriv_mul (x := z) (n := k) (f := g) (g := h)
      (hg.of_le (by exact_mod_cast le_top))
      (hh.of_le (by exact_mod_cast le_top))
    simpa [Pi.mul_def, mul_assoc] using this
  rw [hmul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : k - i < m := by
    have := Finset.mem_range.mp hi
    omega
  rw [hvan (k - i) hik, mul_zero]

/-- Multiplying by a smooth nonvanishing function on `(0, ∞)` preserves `HasAtMostPosZerosWithMult`. -/
lemma hasAtMostPosZerosWithMult_of_mul_ne_zero {g h : ℝ → ℝ} {N : ℕ}
    (hg : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hh : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hgh : HasAtMostPosZerosWithMult (fun x => g x * h x) N) :
    HasAtMostPosZerosWithMult h N := by
  intro s z m hsm hpos hm hv
  exact hgh s z m hsm hpos hm (fun i => vanishesToOrder_mul_left (hg (z i) (hpos i)) (hh (z i) (hpos i)) (hv i))

lemma hasAtMostPosZerosWithMult_mul_of_ne_zero {g h : ℝ → ℝ} {N : ℕ}
    (hg : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hh : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hg0 : ∀ x > 0, g x ≠ 0)
    (hhN : HasAtMostPosZerosWithMult h N) :
    HasAtMostPosZerosWithMult (fun x => g x * h x) N := by
  intro s z m hsm hpos hm hv
  refine hhN s z m hsm hpos hm fun i => ?_
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹) (z i) := (hg (z i) (hpos i)).inv (hg0 (z i) (hpos i))
  have hgh : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => g x * h x) (z i) := (hg (z i) (hpos i)).mul (hh (z i) (hpos i))
  have hv' := vanishesToOrder_mul_left hinv hgh (hv i)
  refine vanishesToOrder_congr_nhds ?_ hv'
  filter_upwards [eventually_gt_nhds (hpos i)] with x hx
  field_simp [hg0 x hx]

/-- Filtering a strictly increasing family with nonnegative weights drops zero weights. -/
lemma exists_strictMono_pos_of_nonneg {k : ℕ} (u : Fin k → ℝ) (c : Fin k → ℕ)
    (hsm : StrictMono u) :
    ∃ (s' : ℕ) (u' : Fin s' → ℝ) (c' : Fin s' → ℕ),
      StrictMono u' ∧ (∀ j, 1 ≤ c' j) ∧
      (∀ j, ∃ i, u' j = u i ∧ c' j = c i) ∧
      ∑ j, c' j = ∑ i, c i := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun i => 0 < c i)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  refine ⟨S.card, fun j => u (e j).1, fun j => c (e j).1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact hsm (e.strictMono hab)
  · intro j
    exact Nat.succ_le_of_lt (Finset.mem_filter.mp (e j).2).2
  · intro j
    exact ⟨(e j).1, rfl, rfl⟩
  · calc ∑ j : Fin S.card, c (e j).1
        = ∑ x : S, c x.1 := Equiv.sum_comp e.toEquiv (fun x : S => c x.1)
      _ = ∑ i ∈ S, c i := Finset.sum_coe_sort S c
      _ = ∑ i : Fin k, c i := by
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          have hnot : ¬ (0 < c i) := fun hpos => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
          omega

/-- Rolle's theorem with multiplicities on `(0, ∞)`. -/
theorem rolle_pos_zeros_with_mult {h : ℝ → ℝ} {N : ℕ}
    (hd : ∀ x > 0, DifferentiableAt ℝ h x)
    (hN : HasAtMostPosZerosWithMult (deriv h) N) :
    HasAtMostPosZerosWithMult h (N + 1) := by
  intro s z m hsm hpos hm hv
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  -- Between consecutive roots z i < z (i+1), Rolle gives a root w i ∈ (z i, z (i+1)) of deriv h
  have hrolle : ∀ i : Fin (s - 1), ∃ w ∈ Ioo (z ⟨i.1, by omega⟩) (z ⟨i.1 + 1, by omega⟩),
      deriv h w = 0 := by
    intro i
    have hlt : z ⟨i.1, by omega⟩ < z ⟨i.1 + 1, by omega⟩ := hsm (by simp [Fin.lt_def])
    have hcont : ContinuousOn h (Icc (z ⟨i.1, by omega⟩) (z ⟨i.1 + 1, by omega⟩)) :=
      fun x hx => (hd x (lt_of_lt_of_le (hpos _) hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ h (Ioo (z ⟨i.1, by omega⟩) (z ⟨i.1 + 1, by omega⟩)) :=
      fun x hx => (hd x (lt_trans (hpos _) hx.1)).differentiableWithinAt
    have hz1 : h (z ⟨i.1, by omega⟩) = 0 := by
      simpa [iteratedDeriv_zero] using hv ⟨i.1, by omega⟩ 0 (by have := hm ⟨i.1, by omega⟩; omega)
    have hz2 : h (z ⟨i.1 + 1, by omega⟩) = 0 := by
      simpa [iteratedDeriv_zero] using hv ⟨i.1 + 1, by omega⟩ 0 (by have := hm ⟨i.1 + 1, by omega⟩; omega)
    exact exists_deriv_eq_zero hlt hcont (hz1.trans hz2.symm)
  choose w hw_mem hw_zero using hrolle
  -- Interleave z and w into a strictly increasing sequence u of length 2*s - 1
  let u : Fin (2 * s - 1) → ℝ := fun j =>
    if hj : j.1 % 2 = 0 then z ⟨j.1 / 2, by omega⟩ else w ⟨j.1 / 2, by omega⟩
  let c : Fin (2 * s - 1) → ℕ := fun j =>
    if hj : j.1 % 2 = 0 then m ⟨j.1 / 2, by omega⟩ - 1 else 1
  have hu_pos : ∀ j : Fin (2 * s - 1), 0 < u j := by
    intro j
    dsimp [u]
    split_ifs with hj
    · exact hpos _
    · exact lt_trans (hpos _) (hw_mem _).1
  have hu_sm : StrictMono u := by
    have hstep : ∀ (a : ℕ) (ha : a + 1 < 2 * s - 1), u ⟨a, by omega⟩ < u ⟨a + 1, ha⟩ := by
      intro a ha
      dsimp [u]
      by_cases hpar : a % 2 = 0
      · have hpar1 : ¬ (a + 1) % 2 = 0 := by omega
        simp only [hpar, hpar1, ↓reduceDIte]
        have hdiv : (a + 1) / 2 = a / 2 := by omega
        simpa [hdiv] using (hw_mem ⟨a / 2, by omega⟩).1
      · have hpar1 : (a + 1) % 2 = 0 := by omega
        simp only [hpar, hpar1, ↓reduceDIte]
        have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
        simpa [hdiv] using (hw_mem ⟨a / 2, by omega⟩).2
    have hnat : ∀ j (hj : j < 2 * s - 1) i (hi : i < j), u ⟨i, by omega⟩ < u ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ j ih =>
        intro hj i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact lt_trans (ih (by omega) i hlt) (hstep j hj)
        · exact hstep i hj
    intro a b hab
    exact hnat b.1 b.isLt a.1 hab
  have hvan_u : ∀ j : Fin (2 * s - 1), VanishesToOrder (deriv h) (u j) (c j) := by
    intro j
    dsimp [u, c]
    split_ifs with hj
    · exact vanishesToOrder_deriv (hv _)
    · intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      simpa [iteratedDeriv_zero] using hw_zero _
  obtain ⟨s', u', c', hu'sm, hc'pos, hu'mem, hsum_eq⟩ := exists_strictMono_pos_of_nonneg u c hu_sm
  have hbound : ∑ j : Fin s', c' j ≤ N := by
    refine hN s' u' c' hu'sm ?_ hc'pos ?_
    · intro j; obtain ⟨i, hi, _⟩ := hu'mem j; rw [hi]; exact hu_pos i
    · intro j; obtain ⟨i, hi1, hi2⟩ := hu'mem j; rw [hi1, hi2]; exact hvan_u i
  -- Compute ∑ c = (∑ m) - 1
  have hsum_c : ∑ j : Fin (2 * s - 1), c j + 1 = ∑ i : Fin s, m i := by
    have hsplit : ∑ j : Fin (2 * s - 1), c j =
        (∑ i : Fin s, (m i - 1)) + (s - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * s - 1) => j.1 % 2 = 0)]
      congr 1
      · refine Finset.sum_bij (fun j _ => (⟨j.1 / 2, by omega⟩ : Fin s)) (by simp) ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv : j₁.1 / 2 = j₂.1 / 2 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro i _
          have hi := i.2
          refine ⟨⟨2 * i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          exact Fin.ext (by dsimp; omega)
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2
          simp [c, h1]
      · have hcard : (Finset.univ.filter fun j : Fin (2 * s - 1) => ¬ j.1 % 2 = 0).card = s - 1 := by
          have : (Finset.univ.filter fun j : Fin (2 * s - 1) => ¬ j.1 % 2 = 0) =
              Finset.image (fun i : Fin (s - 1) => (⟨2 * i.1 + 1, by have := i.2; omega⟩ : Fin (2 * s - 1))) Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hodd
              have hj := j.2
              refine ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨i, rfl⟩; dsimp; omega
          rw [this, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
        calc ∑ x ∈ Finset.univ.filter (fun j : Fin (2 * s - 1) => ¬ j.1 % 2 = 0), c x
            = ∑ _x ∈ Finset.univ.filter (fun j : Fin (2 * s - 1) => ¬ j.1 % 2 = 0), 1 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have h1 := (Finset.mem_filter.mp hj).2
                simp [c, h1]
          _ = s - 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
    have hsum_sub : (∑ i : Fin s, (m i - 1)) + s = ∑ i : Fin s, m i := by
      calc (∑ i : Fin s, (m i - 1)) + s
          = (∑ i : Fin s, (m i - 1)) + ∑ _i : Fin s, 1 := by simp
        _ = ∑ i : Fin s, (m i - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin s, m i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hm i)
    omega
  omega

/-- The shifted differential operator `(D + b) h = h' + b * h`. -/
noncomputable def shiftDeriv (b : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv h t + b * h t

lemma shiftDeriv_eq_exp_mul_deriv (b : ℝ) {h : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ h t) :
    shiftDeriv b h t = Real.exp (-b * t) * deriv (fun s => Real.exp (b * s) * h s) t := by
  have hexp : HasDerivAt (fun s => Real.exp (b * s)) (b * Real.exp (b * t)) t := by
    have := (hasDerivAt_id t).const_mul b
    simpa [mul_comm] using this.exp
  have hprod := hexp.mul hd.hasDerivAt
  have hderiv : deriv (fun s => Real.exp (b * s) * h s) t =
      b * Real.exp (b * t) * h t + Real.exp (b * t) * deriv h t := hprod.deriv
  rw [hderiv]
  unfold shiftDeriv
  have hmul : Real.exp (-b * t) * Real.exp (b * t) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  calc deriv h t + b * h t
      = (Real.exp (-b * t) * Real.exp (b * t)) * (deriv h t + b * h t) := by rw [hmul, one_mul]
    _ = Real.exp (-b * t) * (b * Real.exp (b * t) * h t + Real.exp (b * t) * deriv h t) := by ring

lemma contDiffAt_top_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (deriv f) x :=
  hf.derivWithin (by simp)

lemma contDiff_poly_eval (P : Polynomial ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => P.eval t) := by
  induction P using Polynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    have : (fun t => (p + q).eval t) = fun t => p.eval t + q.eval t := by ext t; simp
    rw [this]; exact hp.add hq
  | monomial n a _ =>
    have : (fun t => (Polynomial.C a * Polynomial.X ^ (n + 1)).eval t) =
        fun t => a * t ^ (n + 1) := by ext t; simp
    rw [this]; exact contDiff_const.mul (contDiff_id.pow _)

/-- Applying `(D + b)` loses at most one positive zero counting multiplicity. -/
theorem shiftDeriv_pos_zeros_with_mult (b : ℝ) {h : ℝ → ℝ} {N : ℕ}
    (hh : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hN : HasAtMostPosZerosWithMult (shiftDeriv b h) N) :
    HasAtMostPosZerosWithMult h (N + 1) := by
  have hexp_pos : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Real.exp (b * t)) x := fun x _ =>
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hexp_neg : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Real.exp (-b * t)) x := fun x _ =>
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hd_eh : ∀ x > 0, DifferentiableAt ℝ (fun t => Real.exp (b * t) * h t) x := fun x hx =>
    ((hexp_pos x hx).mul (hh x hx)).differentiableAt (by simp)
  have hderiv_N : HasAtMostPosZerosWithMult (deriv (fun t => Real.exp (b * t) * h t)) N := by
    have hsmooth_d : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) (deriv (fun t => Real.exp (b * t) * h t)) x :=
      fun x hx => contDiffAt_top_deriv ((hexp_pos x hx).mul (hh x hx))
    refine hasAtMostPosZerosWithMult_of_mul_ne_zero hexp_neg hsmooth_d ?_
    intro s z m hsm hpos hm hv
    refine hN s z m hsm hpos hm fun i => ?_
    refine vanishesToOrder_congr_nhds ?_ (hv i)
    filter_upwards [eventually_gt_nhds (hpos i)] with x hx
    exact (shiftDeriv_eq_exp_mul_deriv b ((hh x hx).differentiableAt (by simp))).symm
  have heh_N1 : HasAtMostPosZerosWithMult (fun t => Real.exp (b * t) * h t) (N + 1) :=
    rolle_pos_zeros_with_mult hd_eh hderiv_N
  exact hasAtMostPosZerosWithMult_of_mul_ne_zero hexp_pos hh heh_N1

/-! ### Exponential Polynomials and Lemma 1 Part 1 -/

/-- Exponential polynomial `Q(t) = ∑ i, P_i(t) e^{-r_i t}`. -/
noncomputable def expPoly {k : ℕ} (P : Fin k → Polynomial ℝ) (r : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (P i).eval t * Real.exp (-r i * t)

lemma contDiff_expPoly {k : ℕ} (P : Fin k → Polynomial ℝ) (r : Fin k → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (expPoly P r) := by
  unfold expPoly
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_poly_eval (P i)).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Action of `(D + b)` on a single block `P(t) e^{-r t}`. -/
noncomputable def shiftPolyBlock (b r : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative P + Polynomial.C (b - r) * P

lemma shiftDeriv_expPoly {k : ℕ} (b : ℝ) (P : Fin k → Polynomial ℝ) (r : Fin k → ℝ) :
    shiftDeriv b (expPoly P r) = expPoly (fun i => shiftPolyBlock b (r i) (P i)) r := by
  ext t
  unfold shiftDeriv expPoly shiftPolyBlock
  have hderiv : HasDerivAt (fun s => ∑ i, (P i).eval s * Real.exp (-r i * s))
      (∑ i, ((Polynomial.derivative (P i)).eval t * Real.exp (-r i * t) +
        (P i).eval t * (-r i * Real.exp (-r i * t)))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hP : HasDerivAt (fun s => (P i).eval s) ((Polynomial.derivative (P i)).eval t) t :=
      (P i).hasDerivAt t
    have hE : HasDerivAt (fun s => Real.exp (-r i * s)) (-r i * Real.exp (-r i * t)) t := by
      have := (hasDerivAt_id t).const_mul (-r i)
      simpa [mul_comm] using this.exp
    exact hP.mul hE
  rw [hderiv.deriv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

lemma natDegree_shiftPolyBlock_same (r : ℝ) (P : Polynomial ℝ) :
    shiftPolyBlock r r P = Polynomial.derivative P := by
  simp [shiftPolyBlock]

lemma shiftPolyBlock_ne_zero_of_ne {b r : ℝ} (hbr : b ≠ r) {P : Polynomial ℝ} (hP : P ≠ 0) :
    shiftPolyBlock b r P ≠ 0 ∧ (shiftPolyBlock b r P).natDegree = P.natDegree ∧
      (shiftPolyBlock b r P).leadingCoeff = (b - r) * P.leadingCoeff := by
  unfold shiftPolyBlock
  have hsub : b - r ≠ 0 := sub_ne_zero.mpr hbr
  have hCP : Polynomial.C (b - r) * P ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hsub) hP
  have hdeg_CP : (Polynomial.C (b - r) * P).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul hsub]
  have hlc_CP : (Polynomial.C (b - r) * P).leadingCoeff = (b - r) * P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  by_cases hdeg0 : P.natDegree = 0
  · have hder0 : Polynomial.derivative P = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    rw [hder0, zero_add]
    exact ⟨hCP, hdeg_CP, hlc_CP⟩
  · have hlt : (Polynomial.derivative P).natDegree < (Polynomial.C (b - r) * P).natDegree := by
      rw [hdeg_CP]
      exact Polynomial.natDegree_derivative_lt hdeg0
    have hdeg_add : (Polynomial.derivative P + Polynomial.C (b - r) * P).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hdeg_CP]
    have hlc_add : (Polynomial.derivative P + Polynomial.C (b - r) * P).leadingCoeff =
        (b - r) * P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt), hlc_CP]
    have hne : Polynomial.derivative P + Polynomial.C (b - r) * P ≠ 0 := by
      intro h0
      have := congrArg Polynomial.leadingCoeff h0
      rw [hlc_add, Polynomial.leadingCoeff_zero] at this
      exact mul_ne_zero hsub (Polynomial.leadingCoeff_ne_zero.mpr hP) this
    exact ⟨hne, hdeg_add, hlc_add⟩

lemma natDegree_shiftPolyBlock_le (b r : ℝ) (P : Polynomial ℝ) :
    (shiftPolyBlock b r P).natDegree ≤ P.natDegree := by
  unfold shiftPolyBlock
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)) (Polynomial.natDegree_C_mul_le _ _))

/-- A nonzero polynomial of degree `≤ d` has at most `d` positive zeros counting multiplicity. -/
lemma poly_pos_zeros_with_mult (P : Polynomial ℝ) (hP : P ≠ 0) :
    HasAtMostPosZerosWithMult (fun t => P.eval t) P.natDegree := by
  suffices hgen : ∀ d (Q : Polynomial ℝ), Q ≠ 0 → Q.natDegree ≤ d →
      HasAtMostPosZerosWithMult (fun t => Q.eval t) d from hgen P.natDegree P hP le_rfl
  intro d
  induction d with
  | zero =>
    intro Q hQ hd s z m _ _ hm hv
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exfalso
      have h0 : Q.eval (z ⟨0, hs⟩) = 0 := by
        simpa [iteratedDeriv_zero] using hv ⟨0, hs⟩ 0 (by have := hm ⟨0, hs⟩; omega)
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)] at h0 hQ
      simp only [Polynomial.eval_C] at h0
      exact hQ (by simp [h0])
  | succ d ih =>
    intro Q hQ hd
    by_cases hdeg0 : Q.natDegree = 0
    · exact hasAtMostPosZerosWithMult_mono (Nat.zero_le _) (ih Q hQ (by omega) |> fun _ => by
        intro s z m _ _ hm hv
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp
        · exfalso
          have h0 : Q.eval (z ⟨0, hs⟩) = 0 := by
            simpa [iteratedDeriv_zero] using hv ⟨0, hs⟩ 0 (by have := hm ⟨0, hs⟩; omega)
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at h0 hQ
          simp only [Polynomial.eval_C] at h0
          exact hQ (by simp [h0]))
    · have hder_ne : Polynomial.derivative Q ≠ 0 := by
        intro h0
        have := Polynomial.derivative_eq_zero.mp h0
        exact hdeg0 this
      have hder_deg : (Polynomial.derivative Q).natDegree ≤ d := by
        have := Polynomial.natDegree_derivative_lt hdeg0
        omega
      have hder_eq : deriv (fun t => Q.eval t) = fun t => (Polynomial.derivative Q).eval t := by
        ext t; exact (Q.hasDerivAt t).deriv
      have hder_N : HasAtMostPosZerosWithMult (deriv (fun t => Q.eval t)) d := by
        rw [hder_eq]
        exact ih (Polynomial.derivative Q) hder_ne hder_deg
      exact rolle_pos_zeros_with_mult (fun x _ => (Q.hasDerivAt x).differentiableAt) hder_N

/-- **Lemma 1 (Part 1):** An exponential polynomial `Q(t) = ∑ i, P_i(t) e^{-r_i t}` with distinct
real exponents and at least one nonzero `P_i` has at most `∑ i, (d_i + 1) - 1` positive zeros
counting multiplicity (where `deg P_i ≤ d_i`). -/
theorem expPoly_zero_count_le {k : ℕ} (P : Fin k → Polynomial ℝ) (r : Fin k → ℝ) (d : Fin k → ℕ)
    (hr : Function.Injective r) (hdeg : ∀ i, (P i).natDegree ≤ d i)
    (hne : ∃ i, P i ≠ 0) :
    HasAtMostPosZerosWithMult (expPoly P r) ((∑ i, (d i + 1)) - 1) := by
  classical
  -- Induct on the total budget M = ∑ i with P i ≠ 0, (d i + 1)
  suffices hmain : ∀ M : ℕ, ∀ (P : Fin k → Polynomial ℝ) (d : Fin k → ℕ),
      (∀ i, (P i).natDegree ≤ d i) → (∃ i, P i ≠ 0) →
      (∑ i ∈ Finset.univ.filter (fun i => P i ≠ 0), (d i + 1)) ≤ M →
      HasAtMostPosZerosWithMult (expPoly P r) (M - 1) by
    refine hmain (∑ i, (d i + 1)) P d hdeg hne ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  intro M
  induction M with
  | zero =>
    intro P d _ ⟨i₀, hi₀⟩ hM
    exfalso
    have hmem : i₀ ∈ Finset.univ.filter (fun i => P i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    have hpos : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => P i ≠ 0), (d i + 1) := by
      calc 1 ≤ d i₀ + 1 := by omega
        _ ≤ _ := Finset.single_le_sum (f := fun i => d i + 1) (fun _ _ => Nat.zero_le _) hmem
    omega
  | succ M ih =>
    intro P d hdeg ⟨j, hj⟩ hM
    let S := Finset.univ.filter (fun i => P i ≠ 0)
    by_cases hother : ∃ i ∈ S, i ≠ j
    · obtain ⟨i₀, hi₀S, hi₀j⟩ := hother
      have hi₀ : P i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
      -- Apply (D + r i₀)
      let P' : Fin k → Polynomial ℝ := fun i => shiftPolyBlock (r i₀) (r i) (P i)
      let d' : Fin k → ℕ := fun i => if i = i₀ then d i - 1 else d i
      have hdeg' : ∀ i, (P' i).natDegree ≤ d' i := by
        intro i
        dsimp [P', d']
        split_ifs with hi
        · subst hi
          rw [natDegree_shiftPolyBlock_same]
          by_cases hd0 : (P i).natDegree = 0
          · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]; simp
          · have := Polynomial.natDegree_derivative_lt hd0
            have := hdeg i; omega
        · exact (natDegree_shiftPolyBlock_le _ _ _).trans (hdeg i)
      have hj' : P' j ≠ 0 := by
        have hrij : r i₀ ≠ r j := fun h => hi₀j (hr h)
        exact (shiftPolyBlock_ne_zero_of_ne hrij hj).1
      -- Show the active budget drops by at least 1
      have hM' : ∑ i ∈ Finset.univ.filter (fun i => P' i ≠ 0), (d' i + 1) ≤ M := by
        let S' := Finset.univ.filter (fun i => P' i ≠ 0)
        have hsub : S' ⊆ S := by
          intro i hi
          have hi' : P' i ≠ 0 := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro h0; apply hi'; simp [P', shiftPolyBlock, h0]
        by_cases hi₀' : i₀ ∈ S'
        · -- i₀ still active, so P i₀ has degree ≥ 1, hence d i₀ ≥ 1 and d' i₀ + 1 = d i₀
          have hd_pos : 1 ≤ d i₀ := by
            have hder_ne : Polynomial.derivative (P i₀) ≠ 0 := by
              simpa [P', natDegree_shiftPolyBlock_same] using (Finset.mem_filter.mp hi₀').2
            have : (P i₀).natDegree ≠ 0 := fun h0 =>
              hder_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
            have := hdeg i₀; omega
          have hsum_drop : (∑ i ∈ S', (d' i + 1)) + 1 ≤ ∑ i ∈ S, (d i + 1) := by
            calc (∑ i ∈ S', (d' i + 1)) + 1
                ≤ (∑ i ∈ S, (d' i + 1)) + 1 :=
                    Nat.add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)) 1
              _ = (∑ i ∈ S.erase i₀, (d' i + 1)) + (d' i₀ + 1) + 1 := by
                    rw [← Finset.sum_erase_add S _ hi₀S]
              _ = (∑ i ∈ S.erase i₀, (d i + 1)) + (d i₀ + 1) := by
                    have heq : ∑ i ∈ S.erase i₀, (d' i + 1) = ∑ i ∈ S.erase i₀, (d i + 1) := by
                      refine Finset.sum_congr rfl fun i hi => ?_
                      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                      simp [d', hne]
                    rw [heq]; dsimp [d']; simp only [↓reduceIte]; omega
              _ = ∑ i ∈ S, (d i + 1) := Finset.sum_erase_add S _ hi₀S
          change ∑ i ∈ S', (d' i + 1) ≤ M
          change ∑ i ∈ S, (d i + 1) ≤ M + 1 at hM
          omega
        · -- i₀ was killed, so S' ⊆ S.erase i₀
          have hsub' : S' ⊆ S.erase i₀ := by
            intro i hi
            refine Finset.mem_erase.mpr ⟨?_, hsub hi⟩
            intro h; subst h; exact hi₀' hi
          have hsum_drop : (∑ i ∈ S', (d' i + 1)) + 1 ≤ ∑ i ∈ S, (d i + 1) := by
            calc (∑ i ∈ S', (d' i + 1)) + 1
                ≤ (∑ i ∈ S.erase i₀, (d' i + 1)) + 1 :=
                    Nat.add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => Nat.zero_le _)) 1
              _ ≤ (∑ i ∈ S.erase i₀, (d i + 1)) + (d i₀ + 1) := by
                    have heq : ∑ i ∈ S.erase i₀, (d' i + 1) = ∑ i ∈ S.erase i₀, (d i + 1) := by
                      refine Finset.sum_congr rfl fun i hi => ?_
                      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                      simp [d', hne]
                    rw [heq]; omega
              _ = ∑ i ∈ S, (d i + 1) := Finset.sum_erase_add S _ hi₀S
          change ∑ i ∈ S', (d' i + 1) ≤ M
          change ∑ i ∈ S, (d i + 1) ≤ M + 1 at hM
          omega
      have hrec := ih P' d' hdeg' ⟨j, hj'⟩ hM'
      have hM_pos : 1 ≤ M := by
        have hmem : j ∈ Finset.univ.filter (fun i => P' i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
        have : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => P' i ≠ 0), (d' i + 1) := by
          calc 1 ≤ d' j + 1 := by omega
            _ ≤ _ := Finset.single_le_sum (f := fun i => d' i + 1) (fun _ _ => Nat.zero_le _) hmem
        omega
      have hshift : HasAtMostPosZerosWithMult (shiftDeriv (r i₀) (expPoly P r)) (M - 1) := by
        rwa [shiftDeriv_expPoly]
      have hres := shiftDeriv_pos_zeros_with_mult (r i₀)
        (fun x _ => (contDiff_expPoly P r).contDiffAt) hshift
      exact hasAtMostPosZerosWithMult_mono (by omega) hres
    · -- Only block j is nonzero!
      push_neg at hother
      have hsingle : expPoly P r = fun t => Real.exp (-r j * t) * (P j).eval t := by
        ext t
        unfold expPoly
        rw [Finset.sum_eq_single j]
        · ring
        · intro i _ hij
          have h0 : P i = 0 := by
            by_contra hne0
            exact hij (hother i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩))
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsingle]
      have hdeg_j : (P j).natDegree ≤ M := by
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have h1 : d j + 1 ≤ ∑ i ∈ S, (d i + 1) :=
          Finset.single_le_sum (f := fun i => d i + 1) (fun _ _ => Nat.zero_le _) hjS
        have := hdeg j
        change ∑ i ∈ S, (d i + 1) ≤ M + 1 at hM
        omega
      have hpoly := hasAtMostPosZerosWithMult_mono hdeg_j (poly_pos_zeros_with_mult (P j) hj)
      exact hasAtMostPosZerosWithMult_mul_of_ne_zero
        (fun x _ => (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt)
        (fun x _ => (contDiff_poly_eval (P j)).contDiffAt)
        (fun x _ => (Real.exp_pos _).ne')
        hpoly

/-- **Lemma 1 (Part 1, linear independence):** If `expPoly P r t = 0` for all `t > 0`
with distinct exponents `r`, then every polynomial `P i = 0`. -/
theorem expPoly_linIndep {k : ℕ} (P : Fin k → Polynomial ℝ) (r : Fin k → ℝ)
    (hr : Function.Injective r) (hzero : ∀ t > 0, expPoly P r t = 0) :
    ∀ i, P i = 0 := by
  by_contra hall
  push_neg at hall
  let d : Fin k → ℕ := fun i => (P i).natDegree
  have hbound := expPoly_zero_count_le P r d hr (fun _ => le_rfl) hall
  let N := (∑ i, (d i + 1)) - 1
  have hN1 : N + 1 ≤ N := by
    have hle := hbound (N + 1) (fun i => (i.1 : ℝ) + 1) (fun _ => 1)
      (fun a b hab => by simp only [add_lt_add_iff_right]; exact_mod_cast hab)
      (fun i => by positivity) (fun _ => le_rfl)
      (fun i m hm => by
        obtain rfl : m = 0 := by omega
        simpa [iteratedDeriv_zero] using hzero ((i.1 : ℝ) + 1) (by positivity))
    simpa [N] using hle
  omega

/-! ### Sign Changes and Lemma 1 Part 2 (Laplace Transform Zero Count) -/

/-- `V` has at most `k` sign changes on `(0, ∞)`: there are `s ≤ k` strictly increasing positive
points `t_0 < ... < t_{s-1}` and a sign `σ ∈ {-1, 1}` such that on the `ℓ`-th open interval
between `0, t_0, ..., t_{s-1}, ∞`, `(-1)^ℓ * σ * V(x) ≥ 0`. -/
def HasAtMostSignChanges (V : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ (s : ℕ) (t : Fin s → ℝ) (σ : ℝ),
    s ≤ k ∧ StrictMono t ∧ (∀ i, 0 < t i) ∧ (σ = 1 ∨ σ = -1) ∧
    ∀ (x : ℝ), 0 < x → (∀ i, x ≠ t i) →
      0 ≤ ((-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin s => t i < x)).card * σ) * V x

private lemma card_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
  have h : Finset.univ.filter (fun i : Fin n => i.1 < k) =
      Finset.image (fun j : Fin k => (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin n)) Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
  have hinj : Function.Injective (fun j : Fin k => (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin n)) :=
    fun _ _ hab => Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
  rw [h, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma card_fin_le (n k : ℕ) (hk : k < n) :
    (Finset.univ.filter fun i : Fin n => i.1 ≤ k).card = k + 1 := by
  have : (Finset.univ.filter fun i : Fin n => i.1 ≤ k) =
      Finset.univ.filter (fun i : Fin n => i.1 < k + 1) := by
    ext i; simp [Nat.lt_succ_iff]
  rw [this, card_fin_lt n (k + 1) hk]

/-- Helper: a continuous function on `(0, ∞)` with at most `k` positive zeros has at most `k`
sign changes on `(0, ∞)`. -/
theorem hasAtMostSignChanges_of_hasAtMostPosZeros {V : ℝ → ℝ} {k : ℕ}
    (hcont : ContinuousOn V (Ioi (0 : ℝ)))
    (hz : HasAtMostPosZerosWithMult V k) :
    HasAtMostSignChanges V k := by
  classical
  -- First, the set Z = {x > 0 | V x = 0} is finite with card ≤ k
  have hZ_fin : Set.Finite {x : ℝ | 0 < x ∧ V x = 0} := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    let e : Fin (k + 1) ≃o S := S.orderIsoOfFin hScard
    have hle : ∑ _i : Fin (k + 1), (1 : ℕ) ≤ k := by
      refine hz (k + 1) (fun i => (e i).1) (fun _ => 1)
        (fun a b hab => e.strictMono hab)
        (fun i => (hSsub (e i).2).1)
        (fun _ => le_rfl)
        (fun i m hm => by
          have : m = 0 := by omega
          subst this
          simpa [iteratedDeriv_zero] using (hSsub (e i).2).2)
    simp at hle
  let Z : Finset ℝ := hZ_fin.toFinset
  have hZ_card : Z.card ≤ k := by
    let e : Fin Z.card ≃o Z := Z.orderIsoOfFin rfl
    have hle : ∑ _i : Fin Z.card, (1 : ℕ) ≤ k := by
      refine hz Z.card (fun i => (e i).1) (fun _ => 1)
        (fun a b hab => e.strictMono hab)
        (fun i => (hZ_fin.mem_toFinset.mp (e i).2).1)
        (fun _ => le_rfl)
        (fun i m hm => by
          have : m = 0 := by omega
          subst this
          simpa [iteratedDeriv_zero] using (hZ_fin.mem_toFinset.mp (e i).2).2)
    simpa using hle
  -- Sort Z as z_0 < z_1 < ... < z_{r-1}
  let r := Z.card
  let ez : Fin r ≃o Z := Z.orderIsoOfFin rfl
  let z : Fin r → ℝ := fun i => (ez i).1
  have hz_sm : StrictMono z := fun a b hab => ez.strictMono hab
  have hz_pos : ∀ i, 0 < z i := fun i => (hZ_fin.mem_toFinset.mp (ez i).2).1
  have hV_ne : ∀ x > 0, (∀ i, x ≠ z i) → V x ≠ 0 := by
    intro x hx hne h0
    have hmem : x ∈ Z := hZ_fin.mem_toFinset.mpr ⟨hx, h0⟩
    exact hne (ez.symm ⟨x, hmem⟩) (by simp [z])
  -- On each open interval I_ℓ (ℓ = 0, ..., r), V has constant strict sign sgn_ℓ ∈ {-1, 1}
  -- Pick a representative point p_ℓ in each interval I_ℓ
  let p : Fin (r + 1) → ℝ := fun ℓ =>
    if h0 : ℓ.1 = 0 then
      if hr : r = 0 then 1 else z ⟨0, Nat.pos_of_ne_zero hr⟩ / 2
    else if hr : ℓ.1 = r then
      z ⟨r - 1, by omega⟩ + 1
    else
      (z ⟨ℓ.1 - 1, by omega⟩ + z ⟨ℓ.1, by omega⟩) / 2
  have hp_pos : ∀ ℓ, 0 < p ℓ := by
    intro ℓ; dsimp [p]
    split_ifs with h0 hr
    · positivity
    · exact half_pos (hz_pos _)
    · linarith [hz_pos ⟨r - 1, by omega⟩]
    · linarith [hz_pos ⟨ℓ.1 - 1, by omega⟩, hz_pos ⟨ℓ.1, by omega⟩]
  have hp_card : ∀ ℓ : Fin (r + 1), (Finset.univ.filter fun i : Fin r => z i < p ℓ).card = ℓ.1 := by
    intro ℓ
    have hiff : ∀ i : Fin r, z i < p ℓ ↔ i.1 < ℓ.1 := by
      intro i
      dsimp [p]
      split_ifs with h0 hr
      · exact absurd i.2 (by omega)
      · constructor
        · intro hlt
          have h0le : z ⟨0, Nat.pos_of_ne_zero hr⟩ ≤ z i := hz_sm.monotone (Nat.zero_le _)
          linarith [hz_pos ⟨0, Nat.pos_of_ne_zero hr⟩]
        · intro hi; omega
      · constructor
        · intro _; omega
        · intro _
          have hle : z i ≤ z ⟨r - 1, by omega⟩ := hz_sm.monotone (by simp [Fin.le_def]; omega)
          linarith
      · have hlt_adj : z ⟨ℓ.1 - 1, by omega⟩ < z ⟨ℓ.1, by omega⟩ :=
          hz_sm (Fin.mk_lt_mk.mpr (by omega))
        constructor
        · intro hlt
          by_contra hge; push Not at hge
          have : z ⟨ℓ.1, by omega⟩ ≤ z i := hz_sm.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith
        · intro hi
          have : z i ≤ z ⟨ℓ.1 - 1, by omega⟩ := hz_sm.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith
    have : (Finset.univ.filter fun i : Fin r => z i < p ℓ) =
        Finset.univ.filter (fun i : Fin r => i.1 < ℓ.1) := by
      ext i; simp [hiff]
    rw [this]
    exact card_fin_lt r ℓ.1 (Nat.lt_succ_iff.mp ℓ.2)
  have hp_ne : ∀ ℓ i, p ℓ ≠ z i := by
    intro ℓ i
    intro heq
    dsimp [p] at heq
    split_ifs at heq with h0 hr
    · exact absurd i.2 (by omega)
    · have := hz_sm.monotone (show (⟨0, Nat.pos_of_ne_zero hr⟩ : Fin r) ≤ i from Nat.zero_le _)
      linarith [hz_pos ⟨0, Nat.pos_of_ne_zero hr⟩]
    · have := hz_sm.monotone (show i ≤ ⟨r - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)); linarith
    · have hlt_adj : z ⟨ℓ.1 - 1, by omega⟩ < z ⟨ℓ.1, by omega⟩ :=
        hz_sm (Fin.mk_lt_mk.mpr (by omega))
      by_cases hi : i.1 < ℓ.1
      · have := hz_sm.monotone (show i ≤ ⟨ℓ.1 - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)); linarith
      · have := hz_sm.monotone (show (⟨ℓ.1, by omega⟩ : Fin r) ≤ i from Fin.mk_le_mk.mpr (by omega)); linarith
  -- Sign on each interval
  let sgn : Fin (r + 1) → ℝ := fun ℓ => if 0 < V (p ℓ) then 1 else -1
  have hsgn_pos : ∀ ℓ, 0 < sgn ℓ * V (p ℓ) := by
    intro ℓ
    have hne := hV_ne (p ℓ) (hp_pos ℓ) (hp_ne ℓ)
    dsimp [sgn]
    split_ifs with h
    · linarith
    · push Not at h
      have hlt : V (p ℓ) < 0 := lt_of_le_of_ne h hne
      linarith
  -- Any x > 0 not in Z has the same sign as p ℓ where ℓ = #{i | z i < x}
  have hsame_sign : ∀ x > 0, (∀ i, x ≠ z i) →
      let ℓ : Fin (r + 1) := ⟨(Finset.univ.filter fun i : Fin r => z i < x).card, by
        exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin r))⟩
      0 < sgn ℓ * V x := by
    intro x hx hne ℓ
    -- Between min x (p ℓ) and max x (p ℓ), there is no z i, so V has no zero there
    have hno_z : ∀ y ∈ Icc (min x (p ℓ)) (max x (p ℓ)), V y ≠ 0 := by
      intro y hy
      refine hV_ne y (lt_of_lt_of_le (lt_min hx (hp_pos ℓ)) hy.1) ?_
      intro i hyi
      subst hyi
      have hcard_x : ∀ j : Fin r, z j < x ↔ j.1 < ℓ.1 := by
        intro j
        have hlt_set : (Finset.univ.filter fun i : Fin r => z i < x) =
            Finset.univ.filter (fun i : Fin r => i.1 < ℓ.1) := by
          -- Since z is strictly increasing, {i | z i < x} is an initial segment of Fin r
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ha
            have hsub : Finset.univ.filter (fun b : Fin r => b.1 ≤ a.1) ⊆
                Finset.univ.filter (fun b : Fin r => z b < x) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact lt_of_le_of_lt (hz_sm.monotone (show b ≤ a from hb)) ha
            have hcard_le : (Finset.univ.filter fun b : Fin r => b.1 ≤ a.1).card ≤ ℓ.1 :=
              Finset.card_le_card hsub
            have hcard_eq : (Finset.univ.filter fun b : Fin r => b.1 ≤ a.1).card = a.1 + 1 :=
              card_fin_le r a.1 a.2
            omega
          · intro ha
            by_contra hnot
            have hsub : Finset.univ.filter (fun b : Fin r => z b < x) ⊆
                Finset.univ.filter (fun b : Fin r => b.1 < a.1) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              by_contra hge; push Not at hge
              exact hnot (lt_of_le_of_lt (hz_sm.monotone (show a ≤ b from hge)) hb)
            have hcard_le : ℓ.1 ≤ (Finset.univ.filter fun b : Fin r => b.1 < a.1).card :=
              Finset.card_le_card hsub
            have hcard_eq : (Finset.univ.filter fun b : Fin r => b.1 < a.1).card = a.1 :=
              card_fin_lt r a.1 a.2.le
            omega
        simpa using Finset.ext_iff.mp hlt_set j
      have hcard_p : ∀ j : Fin r, z j < p ℓ ↔ j.1 < ℓ.1 := by
        intro j
        have hlt_set : (Finset.univ.filter fun i : Fin r => z i < p ℓ) =
            Finset.univ.filter (fun i : Fin r => i.1 < ℓ.1) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ha
            have hsub : Finset.univ.filter (fun b : Fin r => b.1 ≤ a.1) ⊆
                Finset.univ.filter (fun b : Fin r => z b < p ℓ) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact lt_of_le_of_lt (hz_sm.monotone (show b ≤ a from hb)) ha
            have hcard_le : (Finset.univ.filter fun b : Fin r => b.1 ≤ a.1).card ≤ ℓ.1 := by
              rw [← hp_card ℓ]; exact Finset.card_le_card hsub
            have hcard_eq : (Finset.univ.filter fun b : Fin r => b.1 ≤ a.1).card = a.1 + 1 :=
              card_fin_le r a.1 a.2
            omega
          · intro ha
            by_contra hnot
            have hsub : Finset.univ.filter (fun b : Fin r => z b < p ℓ) ⊆
                Finset.univ.filter (fun b : Fin r => b.1 < a.1) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              by_contra hge; push Not at hge
              exact hnot (lt_of_le_of_lt (hz_sm.monotone (show a ≤ b from hge)) hb)
            have hcard_le : ℓ.1 ≤ (Finset.univ.filter fun b : Fin r => b.1 < a.1).card := by
              rw [← hp_card ℓ]; exact Finset.card_le_card hsub
            have hcard_eq : (Finset.univ.filter fun b : Fin r => b.1 < a.1).card = a.1 :=
              card_fin_lt r a.1 a.2.le
            omega
        simpa using Finset.ext_iff.mp hlt_set j
      by_cases hi : i.1 < ℓ.1
      · have h1 := (hcard_x i).mpr hi
        have h2 := (hcard_p i).mpr hi
        have : z i < min x (p ℓ) := lt_min h1 h2
        linarith [hy.1]
      · have h1 : ¬ z i < x := fun h => hi ((hcard_x i).mp h)
        have h2 : ¬ z i < p ℓ := fun h => hi ((hcard_p i).mp h)
        have h1' : x < z i := lt_of_le_of_ne (not_lt.mp h1) (hne i)
        have h2' : p ℓ < z i := lt_of_le_of_ne (not_lt.mp h2) (hp_ne ℓ i)
        have : max x (p ℓ) < z i := max_lt h1' h2'
        linarith [hy.2]
    -- By IVT, sgn ℓ * V x cannot be ≤ 0
    by_contra hle; push_neg at hle
    have hpos_p := hsgn_pos ℓ
    have hcont_Icc : ContinuousOn (fun y => sgn ℓ * V y) (Icc (min x (p ℓ)) (max x (p ℓ))) :=
      continuousOn_const.mul (hcont.mono fun y hy => lt_of_lt_of_le (lt_min hx (hp_pos ℓ)) hy.1)
    have h0_mem : (0 : ℝ) ∈ Icc (sgn ℓ * V x) (sgn ℓ * V (p ℓ)) := ⟨hle, hpos_p.le⟩
    have h0_img : (0 : ℝ) ∈ (fun y => sgn ℓ * V y) '' Icc (min x (p ℓ)) (max x (p ℓ)) := by
      rcases le_total x (p ℓ) with hxp | hpx
      · rw [min_eq_left hxp, max_eq_right hxp] at hcont_Icc ⊢
        exact intermediate_value_Icc hxp hcont_Icc h0_mem
      · rw [min_eq_right hpx, max_eq_left hpx] at hcont_Icc ⊢
        exact intermediate_value_Icc' hpx hcont_Icc h0_mem
    obtain ⟨y, hy, hy0⟩ := h0_img
    have hsgn_ne : sgn ℓ ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    exact hno_z y hy ((mul_eq_zero.mp hy0).resolve_left hsgn_ne)
  -- Now keep only the indices i : Fin r where sgn flips: sgn i.castSucc ≠ sgn i.succ
  let F : Finset (Fin r) := Finset.univ.filter fun i : Fin r => sgn i.castSucc ≠ sgn i.succ
  let ef : Fin F.card ≃o F := F.orderIsoOfFin rfl
  refine ⟨F.card, fun j => z (ef j).1, sgn 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simpa [r] using hZ_card)
  · intro a b hab; exact hz_sm (ef.strictMono hab)
  · intro j; exact hz_pos _
  · dsimp [sgn]; split_ifs <;> simp
  · intro x hx hne_f
    by_cases hxZ : ∃ i, x = z i
    · obtain ⟨i, rfl⟩ := hxZ
      have hV0 : V (z i) = 0 := (hZ_fin.mem_toFinset.mp (ez i).2).2
      simp [hV0]
    · push_neg at hxZ
      let ℓ : Fin (r + 1) := ⟨(Finset.univ.filter fun i : Fin r => z i < x).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin r))⟩
      have hpos_x := hsame_sign x hx hxZ
      -- Show (-1)^(number of flips < ℓ) * sgn 0 = sgn ℓ
      have hflips_eq : (Finset.univ.filter fun j : Fin F.card => z (ef j).1 < x).card =
          (Finset.univ.filter fun i : Fin r => i.1 < ℓ.1 ∧ sgn i.castSucc ≠ sgn i.succ).card := by
        have hlt_x : ∀ i : Fin r, z i < x ↔ i.1 < ℓ.1 := by
          intro i
          constructor
          · intro ha
            have hsub : Finset.univ.filter (fun b : Fin r => b.1 ≤ i.1) ⊆
                Finset.univ.filter (fun b : Fin r => z b < x) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact lt_of_le_of_lt (hz_sm.monotone (show b ≤ i from hb)) ha
            have hcard_le : (Finset.univ.filter fun b : Fin r => b.1 ≤ i.1).card ≤ ℓ.1 :=
              Finset.card_le_card hsub
            have hcard_eq : (Finset.univ.filter fun b : Fin r => b.1 ≤ i.1).card = i.1 + 1 :=
              card_fin_le r i.1 i.2
            omega
          · intro ha
            by_contra hnot
            have hsub : Finset.univ.filter (fun b : Fin r => z b < x) ⊆
                Finset.univ.filter (fun b : Fin r => b.1 < i.1) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              by_contra hge; push Not at hge
              exact hnot (lt_of_le_of_lt (hz_sm.monotone (show i ≤ b from hge)) hb)
            have hcard_le : ℓ.1 ≤ (Finset.univ.filter fun b : Fin r => b.1 < i.1).card :=
              Finset.card_le_card hsub
            have hcard_eq : (Finset.univ.filter fun b : Fin r => b.1 < i.1).card = i.1 :=
              card_fin_lt r i.1 i.2.le
            omega
        refine Finset.card_bij (fun j _ => (ef j).1) ?_ ?_ ?_
        · intro j hj
          have hmemF := (ef j).2
          have hlt := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_x _).mp hlt, (Finset.mem_filter.mp hmemF).2⟩
        · intro j₁ _ j₂ _ h
          exact ef.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨_, hlt, hflip⟩ := Finset.mem_filter.mp hi
          have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip⟩
          refine ⟨ef.symm ⟨i, hiF⟩, ?_, by simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa using (hlt_x i).mpr hlt
      have hsgn_ind : ∀ (n : ℕ) (hn : n ≤ r),
          (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin r => i.1 < n ∧ sgn i.castSucc ≠ sgn i.succ).card *
            sgn 0 = sgn ⟨n, Nat.lt_succ_of_le hn⟩ := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          have hset : (Finset.univ.filter fun i : Fin r => i.1 < n + 1 ∧ sgn i.castSucc ≠ sgn i.succ) =
              if sgn ⟨n, by omega⟩ ≠ sgn ⟨n + 1, Nat.lt_succ_of_le hn⟩ then
                insert ⟨n, by omega⟩ (Finset.univ.filter fun i : Fin r => i.1 < n ∧ sgn i.castSucc ≠ sgn i.succ)
              else
                Finset.univ.filter fun i : Fin r => i.1 < n ∧ sgn i.castSucc ≠ sgn i.succ := by
            split_ifs with hflip
            · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hf⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
                · exact Or.inr ⟨h, hf⟩
                · exact Or.inl (Fin.ext h)
              · rintro (rfl | ⟨h, hf⟩)
                · exact ⟨Nat.lt_succ_self _, hflip⟩
                · exact ⟨by omega, hf⟩
            · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hf⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
                · exact ⟨h, hf⟩
                · exfalso; apply hflip; convert hf using 2 <;> exact Fin.ext (by simp; omega)
              · rintro ⟨h, hf⟩; exact ⟨by omega, hf⟩
          rw [hset]
          have hnotmem : (⟨n, by omega⟩ : Fin r) ∉
              Finset.univ.filter (fun i : Fin r => i.1 < n ∧ sgn i.castSucc ≠ sgn i.succ) := by
            simp
          split_ifs with hflip
          · rw [Finset.card_insert_of_notMem hnotmem, pow_succ', mul_assoc, ih (by omega)]
            dsimp [sgn] at hflip ⊢
            split_ifs at hflip ⊢ <;> first | exact absurd rfl hflip | norm_num
          · push Not at hflip
            rw [ih (by omega), hflip]
      rw [hflips_eq, hsgn_ind ℓ.1 (by omega)]
      exact hpos_x.le

/-- Differentiating the Laplace transform `ℒ[V](z) = ∫₀^∞ e^{-zt} V(t) dt` under the integral sign. -/
lemma iteratedDeriv_laplace {V : ℝ → ℝ}
    (hV_int : ∀ z > 0, IntegrableOn (fun t => Real.exp (-z * t) * V t) (Ioi (0 : ℝ)))
    (n : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv n (fun w => ∫ t in Ioi (0 : ℝ), Real.exp (-w * t) * V t) z =
      (-1 : ℝ) ^ n * ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-z * t) * V t := by
  -- Helper: for any k and w > 0, t^k e^{-wt} V(t) is integrable on (0, ∞)
  have hpow_int : ∀ (k : ℕ) {w : ℝ}, 0 < w →
      IntegrableOn (fun t => t ^ k * Real.exp (-w * t) * V t) (Ioi (0 : ℝ)) := by
    intro k w hw
    have hhalf := hV_int (w / 2) (half_pos hw)
    have hmeas : AEStronglyMeasurable (fun t => t ^ k * Real.exp (-w * t) * V t)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have h1 : AEStronglyMeasurable (fun t => t ^ k * Real.exp (-(w / 2) * t))
          (volume.restrict (Ioi (0 : ℝ))) := by fun_prop
      have heq : (fun t => t ^ k * Real.exp (-w * t) * V t) =
          fun t => (t ^ k * Real.exp (-(w / 2) * t)) * (Real.exp (-(w / 2) * t) * V t) := by
        ext t
        have hexp : Real.exp (-w * t) = Real.exp (-(w / 2) * t) * Real.exp (-(w / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [heq]
      exact h1.mul hhalf.aestronglyMeasurable
    -- t^k e^{-(w/2)t} is bounded on [0, ∞)
    have hbdd : ∃ C > 0, ∀ t > 0, t ^ k * Real.exp (-(w / 2) * t) ≤ C := by
      have htend : Tendsto (fun t => t ^ k * Real.exp (-(w / 2) * t)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have hcomp := h.comp (tendsto_id.const_mul_atTop (half_pos hw))
        have hscale := hcomp.const_mul ((w / 2) ^ k)⁻¹
        rw [mul_zero] at hscale
        refine hscale.congr fun t => ?_
        dsimp
        have hw0 : (w / 2) ^ k ≠ 0 := pow_ne_zero k (half_pos hw).ne'
        rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul, neg_mul]
      obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
      let M' := max M 1
      have hcont : ContinuousOn (fun t => t ^ k * Real.exp (-(w / 2) * t)) (Icc 0 M') := by fun_prop
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      refine ⟨max (max C₀ 1) 1, by positivity, fun t ht => ?_⟩
      by_cases htM : t ≤ M'
      · have h1 := hC₀ t ⟨ht.le, htM⟩
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le k) (Real.exp_nonneg _))] at h1
        exact h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
      · push_neg at htM
        have h1 := hM t (le_trans (le_max_left M 1) htM.le)
        exact h1.le.trans (le_max_right _ _)
    obtain ⟨C, hC, hC_le⟩ := hbdd
    refine (hhalf.norm.const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hsplit : t ^ k * Real.exp (-w * t) * V t =
        (t ^ k * Real.exp (-(w / 2) * t)) * (Real.exp (-(w / 2) * t) * V t) := by
      have hexp : Real.exp (-w * t) = Real.exp (-(w / 2) * t) * Real.exp (-(w / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hsplit, norm_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht'.le k) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC_le t ht') (norm_nonneg _)
  -- One-step differentiation under the integral sign
  have hderiv_step : ∀ (k : ℕ) {w : ℝ}, 0 < w →
      HasDerivAt (fun u => ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-u * t) * V t)
        (-(∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-w * t) * V t)) w := by
    intro k w hw
    have hdom := (hpow_int (k + 1) (half_pos hw)).norm
    have hmeas : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable
        (fun t => t ^ k * Real.exp (-u * t) * V t) (volume.restrict (Ioi (0 : ℝ))) := by
      filter_upwards [eventually_gt_nhds hw] with u hu
      exact (hpow_int k hu).aestronglyMeasurable
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ u ∈ Metric.ball w (w / 2),
        ‖-(t ^ (k + 1) * Real.exp (-u * t) * V t)‖ ≤ ‖t ^ (k + 1) * Real.exp (-(w / 2) * t) * V t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
      have ht' : 0 < t := ht
      have hu_ge : w / 2 ≤ u := by
        have := (Metric.mem_ball.mp hu)
        rw [Real.dist_eq, abs_lt] at this; linarith
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
      gcongr
    have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ u ∈ Metric.ball w (w / 2),
        HasDerivAt (fun u => t ^ k * Real.exp (-u * t) * V t)
          (-(t ^ (k + 1) * Real.exp (-u * t) * V t)) u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
      have h1 : HasDerivAt (fun u => Real.exp (-u * t)) (-t * Real.exp (-u * t)) u := by
        have := ((hasDerivAt_id u).neg.mul_const t).exp
        simpa [mul_comm] using this
      have h2 := (h1.const_mul (t ^ k)).mul_const (V t)
      convert h2 using 1
      ring
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w (half_pos hw))
      hmeas (hpow_int k hw) (hpow_int (k + 1) hw).neg.aestronglyMeasurable hbound hdom hdiff
    simpa [integral_neg] using hres.2
  -- Induction on n
  induction n generalizing z with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfeq : iteratedDeriv n (fun w => ∫ t in Ioi (0 : ℝ), Real.exp (-w * t) * V t) =ᶠ[𝓝 z]
        fun w => (-1 : ℝ) ^ n * ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-w * t) * V t := by
      filter_upwards [eventually_gt_nhds hz] with w hw
      exact ih hw
    rw [hfeq.deriv_eq]
    have hd := (hderiv_step n hz).const_mul ((-1 : ℝ) ^ n)
    rw [hd.deriv, pow_succ]
    ring

/-- **Lemma 1 (Part 2):** If `V` is continuous and not identically zero on `(0, ∞)`, has at most
`k` sign changes on `(0, ∞)`, and `e^{-zt} V(t)` is integrable on `(0, ∞)` for all `z > 0`, then
its Laplace transform `ℒ[V](z) = ∫₀^∞ e^{-zt} V(t) dt` has at most `k` positive zeros counting
multiplicity. -/
theorem laplace_zero_count_le {V : ℝ → ℝ} {k : ℕ}
    (hcont : ContinuousOn V (Ioi (0 : ℝ)))
    (hne : ∃ t₀ > 0, V t₀ ≠ 0)
    (hV_int : ∀ z > 0, IntegrableOn (fun t => Real.exp (-z * t) * V t) (Ioi (0 : ℝ)))
    (hsign : HasAtMostSignChanges V k) :
    HasAtMostPosZerosWithMult (fun z => ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * V t) k := by
  classical
  obtain ⟨s, t, σ, hsk, ht_sm, ht_pos, hσ, hV_sign⟩ := hsign
  intro ℓ z m hz_sm hz_pos hm_pos hvan
  by_contra hgt
  push_neg at hgt
  -- Total multiplicity ∑ m ≥ k + 1 ≥ s + 1
  -- Build an index set of size s + 1 of pairs (i : Fin ℓ, j : ℕ) with j < m i,
  -- keeping consecutive powers 0 .. d_i at each root z_i.
  have hsum_ge : s + 1 ≤ ∑ i : Fin ℓ, m i := by omega
  -- Construct d : Fin ℓ → ℕ with d i ≤ m i and ∑ d i = s + 1
  have hex_d : ∃ d : Fin ℓ → ℕ, (∀ i, d i ≤ m i) ∧ ∑ i, d i = s + 1 := by
    have hgen : ∀ (n : ℕ) (f : Fin n → ℕ) (target : ℕ), target ≤ ∑ i, f i →
        ∃ d : Fin n → ℕ, (∀ i, d i ≤ f i) ∧ ∑ i, d i = target := by
      intro n
      induction n with
      | zero =>
        intro f target ht
        simp at ht; subst ht
        exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
      | succ n ih =>
        intro f target ht
        rw [Fin.sum_univ_castSucc] at ht
        let d_last := min target (f (Fin.last n))
        have hrem : target - d_last ≤ ∑ i : Fin n, f i.castSucc := by omega
        obtain ⟨d₀, hd₀_le, hd₀_sum⟩ := ih (fun i => f i.castSucc) (target - d_last) hrem
        refine ⟨Fin.snoc d₀ d_last, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [d_last]
          · intro j; simpa using hd₀_le j
        · rw [Fin.sum_univ_castSucc]
          simp [hd₀_sum, d_last]
    exact hgen ℓ m (s + 1) hsum_ge
  obtain ⟨d, hd_le, hd_sum⟩ := hex_d
  -- Basis pairs B = Σ i : Fin ℓ, Fin (d i) has cardinality s + 1
  let B := Σ i : Fin ℓ, Fin (d i)
  have hB_card : Fintype.card B = s + 1 := by
    simp [B, Fintype.card_sigma, hd_sum]
  -- Linear map Φ : (B → ℝ) →ₗ[ℝ] (Fin s → ℝ) evaluating W_c at t_0, ..., t_{s-1}
  let Φ : (B → ℝ) →ₗ[ℝ] (Fin s → ℝ) :=
    { toFun := fun c q => ∑ b : B, c b * ((t q) ^ b.2.1 * Real.exp (-z b.1 * t q))
      map_add' := fun c₁ c₂ => by ext q; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext q; simp [Finset.mul_sum, mul_assoc] }
  -- Since finrank (B → ℝ) = s + 1 > s = finrank (Fin s → ℝ), ker Φ is nontrivial
  have hker : ∃ c : B → ℝ, c ≠ 0 ∧ Φ c = 0 := by
    by_contra htriv
    push_neg at htriv
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hc0
      exact htriv c hc0 (LinearMap.mem_ker.mp hc)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Module.finrank_pi, hB_card] at hle
  obtain ⟨c, hc_ne, hc_ker⟩ := hker
  -- Form the exponential polynomial W(x) = expPoly P z x where P i = ∑ j : Fin (d i), C (c ⟨i, j⟩) * X^j
  let P : Fin ℓ → Polynomial ℝ := fun i =>
    ∑ j : Fin (d i), Polynomial.C (c ⟨i, j⟩) * Polynomial.X ^ j.1
  have hW_eq : ∀ x, expPoly P z x = ∑ b : B, c b * (x ^ b.2.1 * Real.exp (-z b.1 * x)) := by
    intro x
    unfold expPoly
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev : (P i).eval x = ∑ j : Fin (d i), c ⟨i, j⟩ * x ^ j.1 := by
      change (Polynomial.evalRingHom x) (P i) = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
    rw [hev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hP_ne : ∃ i, P i ≠ 0 := by
    have ⟨b, hb⟩ : ∃ b : B, c b ≠ 0 := Function.ne_iff.mp hc_ne
    refine ⟨b.1, ?_⟩
    intro h0
    have hcoeff : (P b.1).coeff b.2.1 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hsum_c : (P b.1).coeff b.2.1 =
        ∑ j : Fin (d b.1), (Polynomial.C (c ⟨b.1, j⟩) * Polynomial.X ^ j.1).coeff b.2.1 := by
      change (Polynomial.lcoeff ℝ b.2.1) (P b.1) = _
      simp only [P, map_sum, Polynomial.lcoeff_apply]
    rw [hsum_c] at hcoeff
    have hterm : ∑ j : Fin (d b.1), (Polynomial.C (c ⟨b.1, j⟩) * Polynomial.X ^ j.1).coeff b.2.1 =
        c b := by
      rw [Finset.sum_eq_single b.2]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hjb
        have : j.1 ≠ b.2.1 := fun h => hjb (Fin.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hterm] at hcoeff
    exact hb hcoeff
  -- Count active blocks S_act = {i | d i > 0}; for i ∈ S_act, natDegree (P i) ≤ d i - 1
  -- So expPoly P z has at most (∑_{i ∈ S_act} d i) - 1 = s positive zeros counting multiplicity!
  have hW_zeros : HasAtMostPosZerosWithMult (expPoly P z) s := by
    let Sact := Finset.univ.filter (fun i : Fin ℓ => 0 < d i)
    let eact : Fin Sact.card ≃ Sact := Fintype.equivFinOfCardEq (Fintype.card_coe Sact) |>.symm
    let P' : Fin Sact.card → Polynomial ℝ := fun a => P (eact a).1
    let r' : Fin Sact.card → ℝ := fun a => z (eact a).1
    let d' : Fin Sact.card → ℕ := fun a => d (eact a).1 - 1
    have hr'_inj : Function.Injective r' := fun a b h =>
      eact.injective (Subtype.ext (hz_sm.injective h))
    have hdeg' : ∀ a, (P' a).natDegree ≤ d' a := by
      intro a
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by
        rw [Polynomial.natDegree_X_pow]; have := j.2; dsimp [d']; omega)
    have hne' : ∃ a, P' a ≠ 0 := by
      obtain ⟨i, hi⟩ := hP_ne
      have hdi : 0 < d i := by
        by_contra h0; push_neg at h0
        have hdi0 : d i = 0 := by omega
        apply hi; simp [P, hdi0]
      have hiS : i ∈ Sact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
      exact ⟨eact.symm ⟨i, hiS⟩, by simpa [P'] using hi⟩
    have hsum_d' : ∑ a : Fin Sact.card, (d' a + 1) = s + 1 := by
      calc ∑ a : Fin Sact.card, (d' a + 1)
          = ∑ a : Fin Sact.card, d (eact a).1 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have : 0 < d (eact a).1 := (Finset.mem_filter.mp (eact a).2).2
              dsimp [d']; omega
        _ = ∑ x : Sact, d x.1 := Equiv.sum_comp eact (fun x : Sact => d x.1)
        _ = ∑ i ∈ Sact, d i := Finset.sum_coe_sort Sact d
        _ = ∑ i : Fin ℓ, d i := by
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              have : ¬ (0 < d i) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              omega
        _ = s + 1 := hd_sum
    have hEq : expPoly P z = expPoly P' r' := by
      ext x; unfold expPoly
      calc ∑ i : Fin ℓ, (P i).eval x * Real.exp (-z i * x)
          = ∑ i ∈ Sact, (P i).eval x * Real.exp (-z i * x) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              have hdi0 : d i = 0 := by
                have : ¬ (0 < d i) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                omega
              simp [P, hdi0]
        _ = ∑ a : Sact, (P a.1).eval x * Real.exp (-z a.1 * x) := (Finset.sum_coe_sort Sact _).symm
        _ = ∑ a : Fin Sact.card, (P' a).eval x * Real.exp (-r' a * x) :=
              (Equiv.sum_comp eact (fun a : Sact => (P a.1).eval x * Real.exp (-z a.1 * x))).symm
    rw [hEq]
    have hb := expPoly_zero_count_le P' r' d' hr'_inj hdeg' hne'
    simpa [hsum_d'] using hb
  -- W vanishes at every t_q (q : Fin s)
  have hW_t : ∀ q : Fin s, expPoly P z (t q) = 0 := by
    intro q
    rw [hW_eq]
    exact congrFun hc_ker q
  -- Therefore W has NO other positive zeros and every t_q is a simple zero (deriv W (t q) ≠ 0)
  have hW_no_other : ∀ x > 0, (∀ q, x ≠ t q) → expPoly P z x ≠ 0 := by
    intro x hx hne_t hx0
    -- Insert x into t to get s + 1 distinct positive zeros of W, contradicting hW_zeros
    let Sx : Finset ℝ := insert x (Finset.image t Finset.univ)
    have hcard_Sx : Sx.card = s + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ ht_sm.injective, Finset.card_fin]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun q h => hne_t q h.symm
    let ex : Fin (s + 1) ≃o Sx := Sx.orderIsoOfFin hcard_Sx
    have hle : ∑ _i : Fin (s + 1), (1 : ℕ) ≤ s := by
      refine hW_zeros (s + 1) (fun i => (ex i).1) (fun _ => 1)
        (fun a b hab => ex.strictMono hab)
        (fun i => by
          rcases Finset.mem_insert.mp (ex i).2 with h | h
          · rw [h]; exact hx
          · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h; rw [← hq]; exact ht_pos q)
        (fun _ => le_rfl)
        (fun i j hj => by
          obtain rfl : j = 0 := by omega
          rw [iteratedDeriv_zero]
          rcases Finset.mem_insert.mp (ex i).2 with h | h
          · rw [h]; exact hx0
          · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h; rw [← hq]; exact hW_t q)
    simp at hle
  have hW_simple : ∀ q : Fin s, deriv (expPoly P z) (t q) ≠ 0 := by
    intro q hd0
    let mult : Fin s → ℕ := fun i => if i = q then 2 else 1
    have hle : ∑ i : Fin s, mult i ≤ s := by
      refine hW_zeros s t mult ht_sm ht_pos (fun i => by dsimp [mult]; split_ifs <;> omega) ?_
      intro i j hj
      dsimp [mult] at hj
      split_ifs at hj with hi
      · subst hi
        interval_cases j
        · simpa [iteratedDeriv_zero] using hW_t i
        · simpa [iteratedDeriv_one] using hd0
      · obtain rfl : j = 0 := by omega
        simpa [iteratedDeriv_zero] using hW_t i
    have hsum_mult : ∑ i : Fin s, mult i = s + 1 := by
      rw [← Finset.sum_erase_add Finset.univ mult (Finset.mem_univ q)]
      have hrest : ∑ i ∈ Finset.univ.erase q, mult i = s - 1 := by
        calc ∑ i ∈ Finset.univ.erase q, mult i
            = ∑ _i ∈ Finset.univ.erase q, 1 := Finset.sum_congr rfl fun i hi => by
                simp [mult, (Finset.mem_erase.mp hi).1]
          _ = (Finset.univ.erase q).card := by simp
          _ = s - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_fin]
      rw [hrest]; simp [mult]; have := q.2; omega
    omega
  -- Hence W changes sign at every t_q and nowhere else: there exists τ ∈ {-1, 1} such that
  -- τ * (-1)^#{q | t q < x} * W(x) > 0 for all x > 0 not in {t_q}.
  have hW_sign : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ x > 0, (∀ q, x ≠ t q) →
        0 < ((-1 : ℝ) ^ (Finset.univ.filter (fun q : Fin s => t q < x)).card * τ) * expPoly P z x := by
    -- Pick a point x₀ in (0, t_0) (or 1 if s = 0)
    let x₀ : ℝ := if hs : s = 0 then 1 else t ⟨0, Nat.pos_of_ne_zero hs⟩ / 2
    have hx₀_pos : 0 < x₀ := by
      dsimp [x₀]
      split_ifs with hs
      · positivity
      · exact half_pos (ht_pos _)
    have hx₀_ne : ∀ q, x₀ ≠ t q := by
      intro q; dsimp [x₀]; split_ifs with hs
      · subst hs; exact Fin.elim0 q
      · have := ht_sm.monotone (show (⟨0, Nat.pos_of_ne_zero hs⟩ : Fin s) ≤ q from Nat.zero_le _)
        linarith [ht_pos ⟨0, Nat.pos_of_ne_zero hs⟩]
    let τ : ℝ := if 0 < expPoly P z x₀ then 1 else -1
    have hτ : τ = 1 ∨ τ = -1 := by dsimp [τ]; split_ifs <;> simp
    have hτ_pos : 0 < τ * expPoly P z x₀ := by
      have hne0 := hW_no_other x₀ hx₀_pos hx₀_ne
      dsimp [τ]; split_ifs with h
      · linarith
      · push_neg at h; linarith [lt_of_le_of_ne h hne0]
    refine ⟨τ, hτ, ?_⟩
    -- Prove by induction on the interval index ℓ = #{q | t q < x}
    have hind : ∀ (ℓ : ℕ), ℓ ≤ s → ∀ x > 0, (∀ q, x ≠ t q) →
        (Finset.univ.filter fun q : Fin s => t q < x).card = ℓ →
        0 < ((-1 : ℝ) ^ ℓ * τ) * expPoly P z x := by
      intro ℓ
      induction ℓ with
      | zero =>
        intro _ x hx hne hcard
        simp only [pow_zero, one_mul]
        -- No t q lies between min x x₀ and max x x₀
        by_contra hle; push_neg at hle
        have hcontW : ContinuousOn (fun y => τ * expPoly P z y) (Icc (min x x₀) (max x x₀)) :=
          (continuous_const.mul (contDiff_expPoly P z).continuous).continuousOn
        have h0_img : (0 : ℝ) ∈ (fun y => τ * expPoly P z y) '' Icc (min x x₀) (max x x₀) := by
          rcases le_total x x₀ with hxx₀ | hx₀x
          · rw [min_eq_left hxx₀, max_eq_right hxx₀] at hcontW ⊢
            exact intermediate_value_Icc hxx₀ hcontW ⟨hle, hτ_pos.le⟩
          · rw [min_eq_right hx₀x, max_eq_left hx₀x] at hcontW ⊢
            exact intermediate_value_Icc' hx₀x hcontW ⟨hle, hτ_pos.le⟩
        obtain ⟨y, hy, hy0⟩ := h0_img
        have hτ_ne : τ ≠ 0 := by rcases hτ with h | h <;> rw [h] <;> norm_num
        have hy_pos : 0 < y := lt_of_lt_of_le (lt_min hx hx₀_pos) hy.1
        have hW0 : expPoly P z y = 0 := (mul_eq_zero.mp hy0).resolve_left hτ_ne
        -- So y must be some t q; impossible since x < t q and x₀ < t q
        have hne_y : ∀ q, y ≠ t q := by
          intro q hyq
          have hxq : x < t q := by
            have hnot : ¬ t q < x := by
              intro hlt
              have : 0 < (Finset.univ.filter fun q : Fin s => t q < x).card :=
                Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
              omega
            exact lt_of_le_of_ne (not_lt.mp hnot) (hne q)
          have hx₀q : x₀ < t q := by
            dsimp [x₀]; split_ifs with hs
            · subst hs; exact Fin.elim0 q
            · have := ht_sm.monotone (show (⟨0, Nat.pos_of_ne_zero hs⟩ : Fin s) ≤ q from Nat.zero_le _)
              linarith [ht_pos ⟨0, Nat.pos_of_ne_zero hs⟩]
          have : max x x₀ < t q := max_lt hxq hx₀q
          linarith [hy.2]
        exact hW_no_other y hy_pos hne_y hW0
      | succ ℓ ih =>
        intro hℓs x hx hne hcard
        let q₀ : Fin s := ⟨ℓ, by omega⟩
        -- Since W(t q₀) = 0 and deriv W (t q₀) ≠ 0, W changes sign across t q₀!
        -- Pick ε > 0 small enough that t q₀ - ε is in interval ℓ and t q₀ + ε is in interval ℓ + 1
        have hleft_gap : ∃ a < t q₀, 0 < a ∧ (∀ q : Fin s, t q < t q₀ → t q < a) := by
          by_cases hℓ0 : ℓ = 0
          · exact ⟨t q₀ / 2, half_lt_self (ht_pos q₀), half_pos (ht_pos q₀), fun q hq => by
              exfalso; have hq' := Fin.lt_def.mp (ht_sm.lt_iff_lt.mp hq); dsimp [q₀] at hq'; omega⟩
          · let qprev : Fin s := ⟨ℓ - 1, by omega⟩
            have hlt : t qprev < t q₀ := ht_sm (by simp [Fin.lt_def, qprev, q₀]; omega)
            refine ⟨(t qprev + t q₀) / 2, by linarith, by linarith [ht_pos qprev, ht_pos q₀], ?_⟩
            intro q hq
            have hle : q ≤ qprev := by
              have := ht_sm.lt_iff_lt.mp hq
              simp only [Fin.le_def, Fin.lt_def, qprev, q₀] at this ⊢; omega
            linarith [ht_sm.monotone hle]
        have hright_gap : ∃ b > t q₀, ∀ q : Fin s, t q₀ < t q → b < t q := by
          by_cases hℓlast : ℓ + 1 = s
          · exact ⟨t q₀ + 1, by linarith, fun q hq => by
              exfalso; have hq' := Fin.lt_def.mp (ht_sm.lt_iff_lt.mp hq); dsimp [q₀] at hq'
              have := q.2; omega⟩
          · let qnext : Fin s := ⟨ℓ + 1, by omega⟩
            have hlt : t q₀ < t qnext := ht_sm (by simp [Fin.lt_def, qnext, q₀])
            refine ⟨(t q₀ + t qnext) / 2, by linarith, ?_⟩
            intro q hq
            have hle : qnext ≤ q := by
              have := ht_sm.lt_iff_lt.mp hq
              simp only [Fin.le_def, Fin.lt_def, qnext, q₀] at this ⊢; omega
            linarith [ht_sm.monotone hle]
        obtain ⟨a, ha_lt, ha_pos, ha_gt⟩ := hleft_gap
        obtain ⟨b, hb_gt, hb_lt⟩ := hright_gap
        -- Near t q₀, W(y) / (y - t q₀) → deriv W (t q₀) ≠ 0, so for small δ > 0,
        -- W(t q₀ - δ) and W(t q₀ + δ) have opposite signs!
        have hhd : HasDerivAt (expPoly P z) (deriv (expPoly P z) (t q₀)) (t q₀) :=
          ((contDiff_expPoly P z).differentiable (by simp) (t q₀)).hasDerivAt
        have hslope : Tendsto (fun y => (expPoly P z y) / (y - t q₀)) (𝓝[≠] (t q₀))
            (𝓝 (deriv (expPoly P z) (t q₀))) := by
          have := hasDerivAt_iff_tendsto_slope.mp hhd
          refine this.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y _
          simp [slope_def_field, hW_t q₀]
        have hd_ne := hW_simple q₀
        -- Pick δ > 0 small enough
        have hev_sign : ∀ᶠ y in 𝓝[≠] (t q₀),
            0 < deriv (expPoly P z) (t q₀) * (expPoly P z y / (y - t q₀)) := by
          have hpos_lim : 0 < deriv (expPoly P z) (t q₀) * deriv (expPoly P z) (t q₀) :=
            mul_self_pos.mpr hd_ne
          exact (hslope.const_mul (deriv (expPoly P z) (t q₀))).eventually (lt_mem_nhds hpos_lim)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_sign
        obtain ⟨ε, hε, hε_prop⟩ := hev_sign
        let δ := min (min (ε / 2) ((t q₀ - a) / 2)) ((b - t q₀) / 2)
        have hδ_pos : 0 < δ := by positivity
        let yL := t q₀ - δ
        let yR := t q₀ + δ
        have hyL_pos : 0 < yL := by
          have : δ ≤ (t q₀ - a) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        have hyR_pos : 0 < yR := by linarith [ht_pos q₀]
        have hyL_card : (Finset.univ.filter fun q : Fin s => t q < yL).card = ℓ := by
          have hiff : ∀ q : Fin s, t q < yL ↔ q.1 < ℓ := by
            intro q
            have hδa : a < yL := by
              have : δ ≤ (t q₀ - a) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
              linarith
            constructor
            · intro hlt
              have : t q < t q₀ := by linarith
              exact ht_sm.lt_iff_lt.mp this
            · intro hq
              have : t q < t q₀ := ht_sm (show q < q₀ from hq)
              exact lt_trans (ha_gt q this) hδa
          have : (Finset.univ.filter fun q : Fin s => t q < yL) =
              Finset.univ.filter (fun q : Fin s => q.1 < ℓ) := by ext q; simp [hiff]
          rw [this]
          exact card_fin_lt s ℓ (by omega)
        have hyL_ne : ∀ q, yL ≠ t q := by
          intro q heq
          have hδa : a < yL := by
            have : δ ≤ (t q₀ - a) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
            linarith
          have hlt : t q < t q₀ := by linarith
          linarith [ha_gt q hlt]
        have hyL_sign := ih (by omega) yL hyL_pos hyL_ne hyL_card
        -- Opposite signs of W(yL) and W(yR)
        have hL_ball : dist yL (t q₀) < ε := by
          rw [Real.dist_eq]; simp only [yL, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
          have : δ ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        have hR_ball : dist yR (t q₀) < ε := by
          rw [Real.dist_eq]; simp only [yR, add_sub_cancel_left, abs_of_pos hδ_pos]
          have : δ ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        have hL_sl := hε_prop hL_ball (show yL ≠ t q₀ by dsimp [yL]; linarith)
        have hR_sl := hε_prop hR_ball (show yR ≠ t q₀ by dsimp [yR]; linarith)
        have hL_d : deriv (expPoly P z) (t q₀) * expPoly P z yL < 0 := by
          have : yL - t q₀ = -δ := by ring
          rw [this, div_neg, mul_neg] at hL_sl
          have h1 : 0 < -(deriv (expPoly P z) (t q₀) * expPoly P z yL) / δ := by
            have heq : -(deriv (expPoly P z) (t q₀) * (expPoly P z yL / δ)) =
                -(deriv (expPoly P z) (t q₀) * expPoly P z yL) / δ := by ring
            linarith
          have := (div_pos_iff_of_pos_right hδ_pos).mp h1
          linarith
        have hR_d : 0 < deriv (expPoly P z) (t q₀) * expPoly P z yR := by
          have : yR - t q₀ = δ := by ring
          rw [this] at hR_sl
          have h1 : 0 < deriv (expPoly P z) (t q₀) * expPoly P z yR / δ := by
            simpa [mul_div_assoc] using hR_sl
          exact (div_pos_iff_of_pos_right hδ_pos).mp h1
        have hLR_neg : expPoly P z yL * expPoly P z yR < 0 := by
          have hprod : (deriv (expPoly P z) (t q₀) * expPoly P z yL) *
              (deriv (expPoly P z) (t q₀) * expPoly P z yR) < 0 :=
            mul_neg_of_neg_of_pos hL_d hR_d
          have heq : (deriv (expPoly P z) (t q₀) * expPoly P z yL) *
              (deriv (expPoly P z) (t q₀) * expPoly P z yR) =
              (deriv (expPoly P z) (t q₀)) ^ 2 * (expPoly P z yL * expPoly P z yR) := by ring
          rw [heq] at hprod
          exact (mul_neg_iff.mp hprod).resolve_right (fun h => not_lt_of_ge (sq_nonneg _) h.1) |>.2
        have hyR_sign : 0 < ((-1 : ℝ) ^ (ℓ + 1) * τ) * expPoly P z yR := by
          have hprod : (((-1 : ℝ) ^ ℓ * τ) * expPoly P z yL) *
              (((-1 : ℝ) ^ (ℓ + 1) * τ) * expPoly P z yR) > 0 := by
            have hτ2 : τ ^ 2 = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
            have hpow : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (ℓ + 1) = -1 := by
              rw [← pow_add, show ℓ + (ℓ + 1) = 2 * ℓ + 1 by omega, pow_succ, pow_mul]
              norm_num
            calc (((-1 : ℝ) ^ ℓ * τ) * expPoly P z yL) * (((-1 : ℝ) ^ (ℓ + 1) * τ) * expPoly P z yR)
                = ((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (ℓ + 1)) * τ ^ 2 * (expPoly P z yL * expPoly P z yR) := by ring
              _ = -(expPoly P z yL * expPoly P z yR) := by rw [hpow, hτ2]; ring
              _ > 0 := neg_pos.mpr hLR_neg
          exact (mul_pos_iff.mp hprod).resolve_right (fun h => not_lt_of_gt hyL_sign h.1) |>.2
        -- Finally, x and yR are in the same interval ℓ + 1, so by IVT they have the same sign!
        have hlt_x : ∀ q : Fin s, t q < x ↔ q.1 < ℓ + 1 := by
          intro q
          constructor
          · intro ha
            have hsub : Finset.univ.filter (fun b : Fin s => b.1 ≤ q.1) ⊆
                Finset.univ.filter (fun b : Fin s => t b < x) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact lt_of_le_of_lt (ht_sm.monotone (show b ≤ q from hb)) ha
            have hle_c : (Finset.univ.filter fun b : Fin s => b.1 ≤ q.1).card ≤ ℓ + 1 := by
              rw [← hcard]; exact Finset.card_le_card hsub
            have heq_c : (Finset.univ.filter fun b : Fin s => b.1 ≤ q.1).card = q.1 + 1 :=
              card_fin_le s q.1 q.2
            omega
          · intro ha
            by_contra hnot
            have hsub : Finset.univ.filter (fun b : Fin s => t b < x) ⊆
                Finset.univ.filter (fun b : Fin s => b.1 < q.1) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              by_contra hge; push Not at hge
              exact hnot (lt_of_le_of_lt (ht_sm.monotone (show q ≤ b from hge)) hb)
            have hle_c : ℓ + 1 ≤ (Finset.univ.filter fun b : Fin s => b.1 < q.1).card := by
              rw [← hcard]; exact Finset.card_le_card hsub
            have heq_c : (Finset.univ.filter fun b : Fin s => b.1 < q.1).card = q.1 :=
              card_fin_lt s q.1 q.2.le
            omega
        have hlt_yR : ∀ q : Fin s, t q < yR ↔ q.1 < ℓ + 1 := by
          intro q
          have hδb : yR < b := by
            have : δ ≤ (b - t q₀) / 2 := min_le_right _ _
            linarith
          constructor
          · intro hlt
            by_contra hge; push_neg at hge
            have hgt : t q₀ < t q := ht_sm (show q₀ < q from by simp [Fin.lt_def, q₀]; omega)
            linarith [hb_lt q hgt]
          · intro hq
            have hle : t q ≤ t q₀ := ht_sm.monotone (show q ≤ q₀ from by simp [Fin.le_def, q₀]; omega)
            linarith
        by_contra hle_x; push_neg at hle_x
        let sgn1 := (-1 : ℝ) ^ (ℓ + 1) * τ
        have hcontW : ContinuousOn (fun y => sgn1 * expPoly P z y) (Icc (min x yR) (max x yR)) :=
          (continuous_const.mul (contDiff_expPoly P z).continuous).continuousOn
        have h0_img : (0 : ℝ) ∈ (fun y => sgn1 * expPoly P z y) '' Icc (min x yR) (max x yR) := by
          rcases le_total x yR with hxy | hyx
          · rw [min_eq_left hxy, max_eq_right hxy] at hcontW ⊢
            exact intermediate_value_Icc hxy hcontW ⟨hle_x, hyR_sign.le⟩
          · rw [min_eq_right hyx, max_eq_left hyx] at hcontW ⊢
            exact intermediate_value_Icc' hyx hcontW ⟨hle_x, hyR_sign.le⟩
        obtain ⟨y, hy, hy0⟩ := h0_img
        have hsgn1_ne : sgn1 ≠ 0 := by
          dsimp [sgn1]; refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
          rcases hτ with h | h <;> rw [h] <;> norm_num
        have hW0 : expPoly P z y = 0 := (mul_eq_zero.mp hy0).resolve_left hsgn1_ne
        have hy_pos : 0 < y := lt_of_lt_of_le (lt_min hx hyR_pos) hy.1
        have hne_y : ∀ q, y ≠ t q := by
          intro q hyq
          by_cases hq : q.1 < ℓ + 1
          · have : t q < min x yR := lt_min ((hlt_x q).mpr hq) ((hlt_yR q).mpr hq)
            linarith [hy.1]
          · have h1 : x < t q := lt_of_le_of_ne (not_lt.mp (fun h => hq ((hlt_x q).mp h))) (hne q)
            have h2 : yR < t q := by
              have hgt : t q₀ < t q := ht_sm (show q₀ < q from by simp [Fin.lt_def, q₀]; omega)
              have hδb : yR < b := by have : δ ≤ (b - t q₀) / 2 := min_le_right _ _; linarith
              exact lt_trans hδb (hb_lt q hgt)
            have : max x yR < t q := max_lt h1 h2
            linarith [hy.2]
        exact hW_no_other y hy_pos hne_y hW0
    intro x hx hne
    exact hind _ (Finset.card_filter_le _ _ |>.trans (by simp)) x hx hne rfl
  obtain ⟨τ, hτ, hW_sgn⟩ := hW_sign
  -- Now (σ * τ) * W(x) * V(x) ≥ 0 for all x > 0 (off the finite set {t_q})
  -- and strictly positive on an open interval around t₀!
  have hprod_nonneg : ∀ x > 0, (∀ q, x ≠ t q) → 0 ≤ (σ * τ) * (expPoly P z x * V x) := by
    intro x hx hne_t
    have h1 := hV_sign x hx hne_t
    have h2 := (hW_sgn x hx hne_t).le
    have hmul := mul_nonneg h1 h2
    have hpow2 : ((-1 : ℝ) ^ (Finset.univ.filter fun q : Fin s => t q < x).card) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have heq : (((-1 : ℝ) ^ (Finset.univ.filter fun q : Fin s => t q < x).card * σ) * V x) *
        (((-1 : ℝ) ^ (Finset.univ.filter fun q : Fin s => t q < x).card * τ) * expPoly P z x) =
        (((-1 : ℝ) ^ (Finset.univ.filter fun q : Fin s => t q < x).card) ^ 2) *
          ((σ * τ) * (expPoly P z x * V x)) := by ring
    rw [heq, hpow2, one_mul] at hmul
    exact hmul
  -- On the other hand, orthogonality gives ∫₀^∞ W(x) V(x) dx = 0!
  have hbasis_int : ∀ b : B, IntegrableOn (fun x => c b * (x ^ b.2.1 * Real.exp (-z b.1 * x)) * V x)
      (Ioi (0 : ℝ)) := by
    intro b
    have hpow_int : IntegrableOn (fun x => x ^ b.2.1 * Real.exp (-z b.1 * x) * V x) (Ioi (0 : ℝ)) := by
      -- Same domination as in iteratedDeriv_laplace
      have hhalf := hV_int (z b.1 / 2) (half_pos (hz_pos b.1))
      have hmeas : AEStronglyMeasurable (fun x => x ^ b.2.1 * Real.exp (-z b.1 * x) * V x)
          (volume.restrict (Ioi (0 : ℝ))) := by
        have h1 : AEStronglyMeasurable (fun x => x ^ b.2.1 * Real.exp (-(z b.1 / 2) * x))
            (volume.restrict (Ioi (0 : ℝ))) := by fun_prop
        have heq : (fun x => x ^ b.2.1 * Real.exp (-z b.1 * x) * V x) =
            fun x => (x ^ b.2.1 * Real.exp (-(z b.1 / 2) * x)) * (Real.exp (-(z b.1 / 2) * x) * V x) := by
          ext x
          have hexp : Real.exp (-z b.1 * x) = Real.exp (-(z b.1 / 2) * x) * Real.exp (-(z b.1 / 2) * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        rw [heq]; exact h1.mul hhalf.aestronglyMeasurable
      have hbdd : ∃ C > 0, ∀ x > 0, x ^ b.2.1 * Real.exp (-(z b.1 / 2) * x) ≤ C := by
        have htend : Tendsto (fun x => x ^ b.2.1 * Real.exp (-(z b.1 / 2) * x)) atTop (𝓝 0) := by
          have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero b.2.1).comp
            (tendsto_id.const_mul_atTop (half_pos (hz_pos b.1)))
          have hscale := h.const_mul ((z b.1 / 2) ^ b.2.1)⁻¹
          rw [mul_zero] at hscale
          refine hscale.congr fun x => ?_
          dsimp
          have hw0 : (z b.1 / 2) ^ b.2.1 ≠ 0 := pow_ne_zero _ (half_pos (hz_pos b.1)).ne'
          rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]; congr 2; ring
        obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
        obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (show ContinuousOn (fun x => x ^ b.2.1 * Real.exp (-(z b.1 / 2) * x)) (Icc 0 (max M 1)) by fun_prop)
        refine ⟨max (max C₀ 1) 1, by positivity, fun x hx => ?_⟩
        by_cases hxM : x ≤ max M 1
        · have h1 := hC₀ x ⟨hx.le, hxM⟩
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (Real.exp_nonneg _))] at h1
          exact h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
        · push Not at hxM
          exact (hM x (le_trans (le_max_left M 1) hxM.le)).le.trans (le_max_right _ _)
      obtain ⟨C, hC, hC_le⟩ := hbdd
      refine (hhalf.norm.const_mul C).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have hsplit : x ^ b.2.1 * Real.exp (-z b.1 * x) * V x =
          (x ^ b.2.1 * Real.exp (-(z b.1 / 2) * x)) * (Real.exp (-(z b.1 / 2) * x) * V x) := by
        have hexp : Real.exp (-z b.1 * x) = Real.exp (-(z b.1 / 2) * x) * Real.exp (-(z b.1 / 2) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hsplit, norm_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx'.le _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hC_le x hx') (norm_nonneg _)
    have hmul_eq : (fun x => c b * (x ^ b.2.1 * Real.exp (-z b.1 * x)) * V x) =
        fun x => c b * (x ^ b.2.1 * Real.exp (-z b.1 * x) * V x) := by ext x; ring
    rw [hmul_eq]; exact hpow_int.const_mul (c b)
  have hWV_int : IntegrableOn (fun x => expPoly P z x * V x) (Ioi (0 : ℝ)) := by
    have heq : (fun x => expPoly P z x * V x) =
        fun x => ∑ b : B, c b * (x ^ b.2.1 * Real.exp (-z b.1 * x)) * V x := by
      ext x; rw [hW_eq, Finset.sum_mul]
    rw [heq]; exact integrable_finsetSum _ (fun b _ => hbasis_int b)
  have hWV_zero : ∫ x in Ioi (0 : ℝ), expPoly P z x * V x = 0 := by
    have heq : (fun x => expPoly P z x * V x) =
        fun x => ∑ b : B, c b * (x ^ b.2.1 * Real.exp (-z b.1 * x)) * V x := by
      ext x; rw [hW_eq, Finset.sum_mul]
    rw [heq, integral_finsetSum _ (fun b _ => hbasis_int b)]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hmul : (fun x => c b * (x ^ b.2.1 * Real.exp (-z b.1 * x)) * V x) =
        fun x => c b * (x ^ b.2.1 * Real.exp (-z b.1 * x) * V x) := by ext x; ring
    rw [hmul, integral_const_mul]
    have hvan_b : iteratedDeriv b.2.1 (fun w => ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * V x) (z b.1) = 0 :=
      hvan b.1 b.2.1 (lt_of_lt_of_le b.2.2 (hd_le b.1))
    rw [iteratedDeriv_laplace hV_int b.2.1 (hz_pos b.1)] at hvan_b
    have hpow_ne : (-1 : ℝ) ^ b.2.1 ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [(mul_eq_zero.mp hvan_b).resolve_left hpow_ne, mul_zero]
  -- Yet (σ * τ) * W(x) * V(x) > 0 on a nonempty open interval in (0, ∞)!
  obtain ⟨t₀, ht₀_pos, ht₀_ne⟩ := hne
  have hcont_WV : ContinuousOn (fun x => (σ * τ) * (expPoly P z x * V x)) (Ioi (0 : ℝ)) :=
    continuousOn_const.mul ((contDiff_expPoly P z).continuous.continuousOn.mul hcont)
  -- Since V(t₀) ≠ 0 and V is continuous, V ≠ 0 on an open neighborhood of t₀, which contains
  -- a point x₁ ∉ {t_q} where W(x₁) ≠ 0 as well.
  have hV_nhds : ∀ᶠ x in 𝓝 t₀, 0 < x ∧ V x ≠ 0 := by
    have h1 := eventually_gt_nhds ht₀_pos
    have h2 := (hcont.continuousAt (Ioi_mem_nhds ht₀_pos)).eventually_ne ht₀_ne
    exact h1.and h2
  rw [Metric.eventually_nhds_iff] at hV_nhds
  obtain ⟨ε, hε, hε_prop⟩ := hV_nhds
  -- The infinite open ball (t₀ - ε, t₀ + ε) cannot be contained in the finite set {t_q}
  have hex_x₁ : ∃ x₁ ∈ Metric.ball t₀ ε, ∀ q, x₁ ≠ t q := by
    have hinf : (Metric.ball t₀ ε).Infinite := by
      rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)
    have hfin : (Set.range t).Finite := Set.finite_range t
    obtain ⟨x₁, hx₁, hx₁_not⟩ := (hinf.diff hfin).nonempty
    exact ⟨x₁, hx₁, fun q h => hx₁_not ⟨q, h.symm⟩⟩
  obtain ⟨x₁, hx₁_ball, hx₁_ne⟩ := hex_x₁
  obtain ⟨hx₁_pos, hx₁_Vne⟩ := hε_prop hx₁_ball
  have hx₁_Wne := hW_no_other x₁ hx₁_pos hx₁_ne
  have hx₁_pos_val : 0 < (σ * τ) * (expPoly P z x₁ * V x₁) := by
    have hge := hprod_nonneg x₁ hx₁_pos hx₁_ne
    have hne0 : (σ * τ) * (expPoly P z x₁ * V x₁) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero hx₁_Wne hx₁_Vne)
      · rcases hσ with h | h <;> rw [h] <;> norm_num
      · rcases hτ with h | h <;> rw [h] <;> norm_num
    exact lt_of_le_of_ne hge hne0.symm
  -- So there is a small closed interval [a, b] ⊆ (0, ∞) on which (σ * τ) * W * V ≥ c₀ > 0
  have hev_pos : ∀ᶠ x in 𝓝 x₁, 0 < x ∧ (σ * τ) * (expPoly P z x * V x) >
      ((σ * τ) * (expPoly P z x₁ * V x₁)) / 2 := by
    exact (eventually_gt_nhds hx₁_pos).and
      ((hcont_WV.continuousAt (Ioi_mem_nhds hx₁_pos)).eventually
        (lt_mem_nhds (half_lt_self hx₁_pos_val)))
  rw [Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ, hδ_prop⟩ := hev_pos
  let c₀ := ((σ * τ) * (expPoly P z x₁ * V x₁)) / 2
  have hc₀_pos : 0 < c₀ := half_pos hx₁_pos_val
  have hsub_Ioi : Icc (x₁ - δ / 2) (x₁ + δ / 2) ⊆ Ioi (0 : ℝ) := fun x hx =>
    (hδ_prop (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).1
  have hge_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun x => (σ * τ) * (expPoly P z x * V x)) := by
    have hfin_zero : volume (Set.range t) = 0 := (Set.finite_range t).measure_zero volume
    have hnot_range : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), x ∉ Set.range t := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [compl_mem_ae_iff.mpr hfin_zero] with x hx _
      exact hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnot_range] with x hx hxr
    exact hprod_nonneg x hx (fun q h => hxr ⟨q, h.symm⟩)
  have hint_pos : 0 < ∫ x in Ioi (0 : ℝ), (σ * τ) * (expPoly P z x * V x) := by
    have h1 : ∫ x in Icc (x₁ - δ / 2) (x₁ + δ / 2), (σ * τ) * (expPoly P z x * V x) ≤
        ∫ x in Ioi (0 : ℝ), (σ * τ) * (expPoly P z x * V x) :=
      setIntegral_mono_set (hWV_int.const_mul (σ * τ)) hge_ae (Eventually.of_forall hsub_Ioi)
    have h2 : c₀ * δ ≤ ∫ x in Icc (x₁ - δ / 2) (x₁ + δ / 2), (σ * τ) * (expPoly P z x * V x) := by
      have hconst : ∫ _x in Icc (x₁ - δ / 2) (x₁ + δ / 2), c₀ = c₀ * δ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      rw [← hconst]
      have hWV_mul : IntegrableOn (fun x => (σ * τ) * (expPoly P z x * V x)) (Ioi (0 : ℝ)) :=
        hWV_int.const_mul (σ * τ)
      refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
        (hWV_mul.mono_set hsub_Ioi) measurableSet_Icc fun x hx => ?_
      exact (hδ_prop (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).2.le
    linarith [mul_pos hc₀_pos hδ]
  rw [integral_const_mul, hWV_zero, mul_zero] at hint_pos
  exact lt_irrefl 0 hint_pos

/-! ### Lemma 3: Saturated Eventual-Sign Propagation -/

/-- A function `f` has at least `K` sign changes on `(0, ∞)` witnessed by `K + 1` strictly
increasing positive points `t_0 < ... < t_K` where `f` strictly alternates sign. -/
def HasAtLeastSignChanges (f : ℝ → ℝ) (K : ℕ) : Prop :=
  ∃ (t : Fin (K + 1) → ℝ), StrictMono t ∧ (∀ i, 0 < t i) ∧
    ∀ i : Fin K, f (t i.castSucc) * f (t i.succ) < 0

/-- Helper: one induction step of Lemma 3. If a smooth function `f` has exact zero count
`K ≥ 2` (upper bound `K` and `K` simple positive zeros `0 < t_0 < ... < t_{K-1}`) with eventual
sign `σ` on `(t_{K-1}, ∞)`, and `(D + ρ) f` has upper zero bound `K - 1`, then `(D + ρ) f` has
exact `K - 1` simple positive zeros and the SAME eventual sign `σ` on `(t_{K-1}, ∞)`. -/
private lemma saturated_shift_step {f : ℝ → ℝ} {K : ℕ} (hK : 2 ≤ K) (ρ σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (t : Fin K → ℝ) (ht_sm : StrictMono t) (ht_pos : ∀ i, 0 < t i)
    (hf_zero : ∀ i, f (t i) = 0)
    (hf_event : ∀ x > t ⟨K - 1, by omega⟩, 0 < σ * f x)
    (hf_simple_last : deriv f (t ⟨K - 1, by omega⟩) ≠ 0)
    (hshift_bound : HasAtMostPosZerosWithMult (shiftDeriv ρ f) (K - 1)) :
    ∃ (u : Fin (K - 1) → ℝ), StrictMono u ∧ (∀ i, 0 < u i) ∧
      (∀ i, shiftDeriv ρ f (u i) = 0) ∧
      (∀ i, u i < t ⟨K - 1, by omega⟩) ∧
      (∀ x > u ⟨K - 2, by omega⟩, 0 < σ * shiftDeriv ρ f x) ∧
      deriv (shiftDeriv ρ f) (u ⟨K - 2, by omega⟩) ≠ 0 := by
  -- Apply Rolle to g(x) = e^{ρ x} f(x) on each (t i, t (i+1))
  let g : ℝ → ℝ := fun x => Real.exp (ρ * x) * f x
  have hg_diff : ∀ x, DifferentiableAt ℝ g x := fun x =>
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hf).differentiable (by simp) x
  have hrolle : ∀ i : Fin (K - 1), ∃ u ∈ Ioo (t ⟨i.1, by omega⟩) (t ⟨i.1 + 1, by omega⟩),
      deriv g u = 0 := by
    intro i
    have hlt : t ⟨i.1, by omega⟩ < t ⟨i.1 + 1, by omega⟩ := ht_sm (by simp [Fin.lt_def])
    have hg1 : g (t ⟨i.1, by omega⟩) = 0 := by simp [g, hf_zero]
    have hg2 : g (t ⟨i.1 + 1, by omega⟩) = 0 := by simp [g, hf_zero]
    exact exists_deriv_eq_zero hlt (fun x _ => (hg_diff x).continuousAt.continuousWithinAt)
      (hg1.trans hg2.symm)
  choose u hu_mem hu_zero using hrolle
  have hu_sm : StrictMono u := by
    intro a b hab
    have h1 := (hu_mem a).2
    have h2 := (hu_mem b).1
    have hle : t ⟨a.1 + 1, by omega⟩ ≤ t ⟨b.1, by omega⟩ :=
      ht_sm.monotone (by simp [Fin.le_def]; exact hab)
    linarith
  have hu_pos : ∀ i, 0 < u i := fun i => lt_trans (ht_pos _) (hu_mem i).1
  have hu_lt_last : ∀ i : Fin (K - 1), u i < t ⟨K - 1, by omega⟩ := fun i =>
    lt_of_lt_of_le (hu_mem i).2 (ht_sm.monotone (by simp [Fin.le_def]))
  have hshift_u : ∀ i, shiftDeriv ρ f (u i) = 0 := by
    intro i
    rw [shiftDeriv_eq_exp_mul_deriv ρ (hf.differentiable (by simp) _), hu_zero i, mul_zero]
  -- Since shiftDeriv ρ f has upper bound K - 1, every u i is simple and there are no other zeros!
  have hshift_no_other : ∀ x > 0, (∀ i, x ≠ u i) → shiftDeriv ρ f x ≠ 0 := by
    intro x hx hne hx0
    let Sx : Finset ℝ := insert x (Finset.image u Finset.univ)
    have hcard : Sx.card = K := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hu_sm.injective,
        Finset.card_fin]
      · omega
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun i h => hne i h.symm
    let ex : Fin K ≃o Sx := Sx.orderIsoOfFin hcard
    have hle : ∑ _i : Fin K, (1 : ℕ) ≤ K - 1 := by
      refine hshift_bound K (fun i => (ex i).1) (fun _ => 1)
        (fun a b hab => ex.strictMono hab)
        (fun i => by
          rcases Finset.mem_insert.mp (ex i).2 with h | h
          · rw [h]; exact hx
          · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h; rw [← hq]; exact hu_pos q)
        (fun _ => le_rfl)
        (fun i j hj => by
          obtain rfl : j = 0 := by omega
          rw [iteratedDeriv_zero]
          rcases Finset.mem_insert.mp (ex i).2 with h | h
          · rw [h]; exact hx0
          · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h; rw [← hq]; exact hshift_u q)
    simp at hle; omega
  have hshift_simple : ∀ i, deriv (shiftDeriv ρ f) (u i) ≠ 0 := by
    intro i hd0
    let mult : Fin (K - 1) → ℕ := fun j => if j = i then 2 else 1
    have hle : ∑ j : Fin (K - 1), mult j ≤ K - 1 := by
      refine hshift_bound (K - 1) u mult hu_sm hu_pos (fun j => by dsimp [mult]; split_ifs <;> omega) ?_
      intro j r hr
      dsimp [mult] at hr
      split_ifs at hr with hj
      · subst hj; interval_cases r
        · simpa [iteratedDeriv_zero] using hshift_u j
        · simpa [iteratedDeriv_one] using hd0
      · obtain rfl : r = 0 := by omega
        simpa [iteratedDeriv_zero] using hshift_u j
    have hsum : ∑ j : Fin (K - 1), mult j = K := by
      rw [← Finset.sum_erase_add Finset.univ mult (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, mult j = K - 2 := by
        calc ∑ j ∈ Finset.univ.erase i, mult j
            = ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun j hj => by
                simp [mult, (Finset.mem_erase.mp hj).1]
          _ = (Finset.univ.erase i).card := by simp
          _ = K - 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
      rw [hrest]; simp [mult]; omega
    omega
  -- At t_last = t ⟨K - 1, _⟩, σ * f(x) > 0 for x > t_last and f(t_last) = 0, so σ * f'(t_last) ≥ 0
  -- and since f'(t_last) ≠ 0, σ * f'(t_last) > 0, hence σ * shiftDeriv ρ f (t_last) > 0!
  let t_last := t ⟨K - 1, by omega⟩
  have hshift_at_last : 0 < σ * shiftDeriv ρ f t_last := by
    have hderiv_nonneg : 0 ≤ σ * deriv f t_last := by
      have hhd : HasDerivAt (fun x => σ * f x) (σ * deriv f t_last) t_last :=
        (hf.differentiable (by simp) t_last).hasDerivAt.const_mul σ
      have hslope := hasDerivAt_iff_tendsto_slope.mp hhd
      have hslope_r := hslope.mono_left (nhdsWithin_mono t_last (s := Ioi t_last) (fun _ hx => ne_of_gt hx))
      refine ge_of_tendsto hslope_r ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : t_last < x := hx
      rw [slope_def_field, hf_zero ⟨K - 1, by omega⟩, mul_zero, sub_zero]
      exact div_nonneg (hf_event x hx').le (sub_pos.mpr hx').le
    have hne0 : σ * deriv f t_last ≠ 0 :=
      mul_ne_zero (by rcases hσ with h | h <;> rw [h] <;> norm_num) hf_simple_last
    have hpos_d : 0 < σ * deriv f t_last := lt_of_le_of_ne hderiv_nonneg hne0.symm
    unfold shiftDeriv
    rw [hf_zero ⟨K - 1, by omega⟩, mul_zero, add_zero]
    exact hpos_d
  -- Since shiftDeriv ρ f has no zeros in (u_{K-2}, ∞) and is positive (times σ) at t_last > u_{K-2},
  -- it has σ * shiftDeriv ρ f x > 0 for all x > u_{K-2}!
  have hevent_u : ∀ x > u ⟨K - 2, by omega⟩, 0 < σ * shiftDeriv ρ f x := by
    intro x hx
    have hcont_s : Continuous (fun y => σ * shiftDeriv ρ f y) := by
      have : shiftDeriv ρ f = fun y => deriv f y + ρ * f y := rfl
      rw [this]
      have hd_cont : Continuous (deriv f) :=
        continuous_iff_continuousAt.mpr fun y => (contDiffAt_top_deriv hf.contDiffAt).continuousAt
      exact continuous_const.mul (hd_cont.add (continuous_const.mul hf.continuous))
    by_contra hle; push_neg at hle
    have h0_img : (0 : ℝ) ∈ (fun y => σ * shiftDeriv ρ f y) '' Icc (min x t_last) (max x t_last) := by
      rcases le_total x t_last with hxt | htx
      · rw [min_eq_left hxt, max_eq_right hxt]
        exact intermediate_value_Icc hxt hcont_s.continuousOn ⟨hle, hshift_at_last.le⟩
      · rw [min_eq_right htx, max_eq_left htx]
        exact intermediate_value_Icc' htx hcont_s.continuousOn ⟨hle, hshift_at_last.le⟩
    obtain ⟨y, hy, hy0⟩ := h0_img
    have hy_gt : u ⟨K - 2, by omega⟩ < y :=
      lt_of_lt_of_le (lt_min hx (hu_lt_last ⟨K - 2, by omega⟩)) hy.1
    have hy_pos : 0 < y := lt_trans (hu_pos ⟨K - 2, by omega⟩) hy_gt
    have hy_ne : ∀ i, y ≠ u i := fun i => by
      have hle_i : u i ≤ u ⟨K - 2, by omega⟩ := hu_sm.monotone (by simp [Fin.le_def]; omega)
      linarith
    have hσ_ne : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    exact hshift_no_other y hy_pos hy_ne ((mul_eq_zero.mp hy0).resolve_left hσ_ne)
  exact ⟨u, hu_sm, hu_pos, hshift_u, hu_lt_last, hevent_u, hshift_simple ⟨K - 2, by omega⟩⟩

/-- **Lemma 3 (Saturated Eventual-Sign Propagation):**
Let `N(t) = ∑_{i=0}^{m-1} P_i(t) e^{-r_i t}` with `r_0 > r_1 > ... > r_{m-1} > 0` (`m ≥ 2`),
`deg P_i ≤ 1` for `i < m - 1`, `deg P_{m-1} ≤ d_last` with `d_last ∈ {0, 1}`, and
`M_max = 2*m - 2 + d_last`. Fix `j < m - 1` with linear coefficient `β_j = (P j).coeff 1 ≠ 0`.
If `N` has at least `M_max` sign changes on `(0, ∞)`, then eventually as `t → ∞`:
- if `d_last = 1`, `0 < β_j * N(t)`;
- if `d_last = 0`, `0 < -β_j * N(t)`. -/
theorem saturated_eventual_sign {m : ℕ} (hm : 2 ≤ m)
    (P : Fin m → Polynomial ℝ) (r : Fin m → ℝ) (d_last : ℕ)
    (hr_anti : StrictAnti r)
    (hd_last : d_last = 0 ∨ d_last = 1)
    (hdeg_init : ∀ i : Fin m, i.1 < m - 1 → (P i).natDegree ≤ 1)
    (hdeg_last : (P ⟨m - 1, by omega⟩).natDegree ≤ d_last)
    (j : Fin m) (hj : j.1 < m - 1)
    (hβ : (P j).coeff 1 ≠ 0)
    (hsign : HasAtLeastSignChanges (expPoly P r) (2 * m - 2 + d_last)) :
    ∀ᶠ t in atTop,
      0 < (if d_last = 1 then (P j).coeff 1 else -(P j).coeff 1) * expPoly P r t := by
  classical
  let d : Fin m → ℕ := fun i => if i.1 < m - 1 then 1 else d_last
  let Mmax := 2 * m - 2 + d_last
  have hMmax_eq : (∑ i : Fin m, (d i + 1)) - 1 = Mmax := by
    have hsum : ∑ i : Fin m, (d i + 1) = 2 * (m - 1) + (d_last + 1) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), (d i + 1) = 2 * (m - 1) := by
        calc ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), (d i + 1)
            = ∑ _i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), 2 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
                have hlt : i.1 < m - 1 := by
                  have := i.2
                  have : i.1 ≠ m - 1 := fun h => hne (Fin.ext h)
                  omega
                simp [d, hlt]
          _ = 2 * (m - 1) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
                simp [mul_comm]
      rw [hrest]; simp [d]
    omega
  have hdeg_all : ∀ i, (P i).natDegree ≤ d i := by
    intro i; dsimp [d]; split_ifs with h
    · exact hdeg_init i h
    · have heq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
      rw [heq]; exact hdeg_last
  have hPj_ne : P j ≠ 0 := fun h0 => hβ (by rw [h0, Polynomial.coeff_zero])
  have hN_bound : HasAtMostPosZerosWithMult (expPoly P r) Mmax := by
    rw [← hMmax_eq]
    exact expPoly_zero_count_le P r d hr_anti.injective hdeg_all ⟨j, hPj_ne⟩
  -- From Mmax sign changes, IVT gives Mmax distinct positive zeros t_0 < ... < t_{Mmax-1}
  obtain ⟨pts, hpts_sm, hpts_pos, hpts_alt⟩ := hsign
  have hroots : ∀ i : Fin Mmax, ∃ t₀ ∈ Ioo (pts i.castSucc) (pts i.succ), expPoly P r t₀ = 0 := by
    intro i
    have hlt : pts i.castSucc < pts i.succ := hpts_sm (by simp [Fin.lt_def])
    have hcont : ContinuousOn (expPoly P r) (Icc (pts i.castSucc) (pts i.succ)) :=
      (contDiff_expPoly P r).continuous.continuousOn
    rcases mul_neg_iff.mp (hpts_alt i) with ⟨hpos1, hneg2⟩ | ⟨hneg1, hpos2⟩
    · obtain ⟨t₀, ht₀, ht₀0⟩ := intermediate_value_Icc' hlt.le hcont ⟨hneg2.le, hpos1.le⟩
      refine ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩, ht₀0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    · obtain ⟨t₀, ht₀, ht₀0⟩ := intermediate_value_Icc hlt.le hcont ⟨hneg1.le, hpos2.le⟩
      refine ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩, ht₀0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
  choose z hz_mem hz_zero using hroots
  have hz_sm : StrictMono z := fun a b hab => by
    have h1 := (hz_mem a).2
    have h2 := (hz_mem b).1
    have hle : pts a.succ ≤ pts b.castSucc := hpts_sm.monotone (by simp [Fin.le_def]; exact hab)
    linarith
  have hz_pos : ∀ i, 0 < z i := fun i => lt_trans (hpts_pos _) (hz_mem i).1
  have hMmax_pos : 1 ≤ Mmax := by omega
  -- Saturation: N has no other positive zeros, all z_i are simple, and N has constant sign σ on (z_last, ∞)
  have hN_no_other : ∀ x > 0, (∀ i, x ≠ z i) → expPoly P r x ≠ 0 := by
    intro x hx hne hx0
    let Sx : Finset ℝ := insert x (Finset.image z Finset.univ)
    have hcard : Sx.card = Mmax + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hz_sm.injective, Finset.card_fin]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hne i h.symm
    let ex : Fin (Mmax + 1) ≃o Sx := Sx.orderIsoOfFin hcard
    have hle : ∑ _i : Fin (Mmax + 1), (1 : ℕ) ≤ Mmax := by
      refine hN_bound (Mmax + 1) (fun i => (ex i).1) (fun _ => 1)
        (fun a b hab => ex.strictMono hab)
        (fun i => by
          rcases Finset.mem_insert.mp (ex i).2 with h | h
          · rw [h]; exact hx
          · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h; rw [← hq]; exact hz_pos q)
        (fun _ => le_rfl)
        (fun i s hs => by
          obtain rfl : s = 0 := by omega
          rw [iteratedDeriv_zero]
          rcases Finset.mem_insert.mp (ex i).2 with h | h
          · rw [h]; exact hx0
          · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h; rw [← hq]; exact hz_zero q)
    simp at hle
  have hN_simple : ∀ i, deriv (expPoly P r) (z i) ≠ 0 := by
    intro i hd0
    let mult : Fin Mmax → ℕ := fun q => if q = i then 2 else 1
    have hle : ∑ q : Fin Mmax, mult q ≤ Mmax := by
      refine hN_bound Mmax z mult hz_sm hz_pos (fun q => by dsimp [mult]; split_ifs <;> omega) ?_
      intro q s hs
      dsimp [mult] at hs
      split_ifs at hs with hq
      · subst hq; interval_cases s
        · simpa [iteratedDeriv_zero] using hz_zero q
        · simpa [iteratedDeriv_one] using hd0
      · obtain rfl : s = 0 := by omega
        simpa [iteratedDeriv_zero] using hz_zero q
    have hsum : ∑ q : Fin Mmax, mult q = Mmax + 1 := by
      rw [← Finset.sum_erase_add Finset.univ mult (Finset.mem_univ i)]
      have hrest : ∑ q ∈ Finset.univ.erase i, mult q = Mmax - 1 := by
        calc ∑ q ∈ Finset.univ.erase i, mult q
            = ∑ _q ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun q hq => by
                simp [mult, (Finset.mem_erase.mp hq).1]
          _ = (Finset.univ.erase i).card := by simp
          _ = Mmax - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [hrest]; simp [mult]; omega
    omega
  -- Eventual sign σ of N on (z_last, ∞)
  let z_last := z ⟨Mmax - 1, by omega⟩
  have hpts_last_gt : z_last < pts (Fin.last Mmax) := by
    have h := (hz_mem ⟨Mmax - 1, by omega⟩).2
    convert h using 2
    exact Fin.ext (by simp; omega)
  have hpts_last_ne : expPoly P r (pts (Fin.last Mmax)) ≠ 0 :=
    hN_no_other (pts (Fin.last Mmax)) (hpts_pos _) (fun i => by
      have : z i ≤ z_last := hz_sm.monotone (by simp [Fin.le_def]; omega)
      linarith)
  let σ : ℝ := if 0 < expPoly P r (pts (Fin.last Mmax)) then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_last : 0 < σ * expPoly P r (pts (Fin.last Mmax)) := by
    dsimp [σ]; split_ifs with h
    · linarith
    · push_neg at h; linarith [lt_of_le_of_ne h hpts_last_ne]
  have hN_event : ∀ x > z_last, 0 < σ * expPoly P r x := by
    intro x hx
    by_contra hle; push_neg at hle
    have hcont : Continuous (fun y => σ * expPoly P r y) :=
      continuous_const.mul (contDiff_expPoly P r).continuous
    have h0_img : (0 : ℝ) ∈ (fun y => σ * expPoly P r y) '' Icc (min x (pts (Fin.last Mmax)))
        (max x (pts (Fin.last Mmax))) := by
      rcases le_total x (pts (Fin.last Mmax)) with hxp | hpx
      · rw [min_eq_left hxp, max_eq_right hxp]
        exact intermediate_value_Icc hxp hcont.continuousOn ⟨hle, hσ_last.le⟩
      · rw [min_eq_right hpx, max_eq_left hpx]
        exact intermediate_value_Icc' hpx hcont.continuousOn ⟨hle, hσ_last.le⟩
    obtain ⟨y, hy, hy0⟩ := h0_img
    have hy_gt : z_last < y := lt_of_lt_of_le (lt_min hx hpts_last_gt) hy.1
    have hy_pos : 0 < y := lt_trans (hz_pos _) hy_gt
    have hy_ne : ∀ i, y ≠ z i := fun i => by
      have : z i ≤ z_last := hz_sm.monotone (by simp [Fin.le_def]; omega); linarith
    have hσ_ne : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    exact hN_no_other y hy_pos hy_ne ((mul_eq_zero.mp hy0).resolve_left hσ_ne)
  -- Now apply the elimination operators ∏_{i ≠ j} (D + r_i)^{d_i + 1} one factor at a time!
  -- General induction on the remaining budget of blocks ≠ j:
  have helim : ∀ (B : ℕ) (Q : Fin m → Polynomial ℝ) (degB : Fin m → ℕ),
      (∀ i, (Q i).natDegree ≤ degB i) →
      degB j = 1 →
      (Q j).coeff 1 ≠ 0 →
      (∑ i ∈ Finset.univ.erase j, (degB i + 1)) = B →
      (∀ i ∈ Finset.univ.erase j, degB i = 0 → Q i = 0 ∨ (Q i).natDegree = 0) →
      -- Actually, even simpler: track a list of shifts ρ_1, ..., ρ_{B} where each ρ_s = r i for some i ≠ j!
      True := fun _ _ _ _ _ _ _ _ => trivial
  -- Cleaner: induct directly on a list of exponents L : List (Fin m) with ∀ i ∈ L, i ≠ j,
  -- tracking the degree budget `budget : Fin m → ℕ` (where `budget i = 0` means `Q i = 0`,
  -- and `budget i = k + 1` means `(Q i).natDegree ≤ k`)!
  let applyShiftList : List (Fin m) → (Fin m → Polynomial ℝ) → (Fin m → Polynomial ℝ) :=
    fun L Q => L.foldl (fun acc i => fun k => shiftPolyBlock (r i) (r k) (acc k)) Q
  have helim_list : ∀ (L : List (Fin m)) (Q : Fin m → Polynomial ℝ) (K : ℕ)
      (u : Fin K → ℝ),
      (∀ i ∈ L, i ≠ j) →
      (Q j).natDegree = 1 →
      -- Upper bound on zeros of Q is K = L.length + 1
      (hK : K = L.length + 1) →
      -- After applying any suffix, the bound decreases by 1 per step:
      (∀ (L₁ L₂ : List (Fin m)), L = L₁ ++ L₂ →
        HasAtMostPosZerosWithMult (expPoly (applyShiftList L₁ Q) r) (L₂.length + 1)) →
      StrictMono u → (∀ i, 0 < u i) →
      (∀ i, expPoly Q r (u i) = 0) →
      (∀ x > u ⟨K - 1, by omega⟩, 0 < σ * expPoly Q r x) →
      deriv (expPoly Q r) (u ⟨K - 1, by omega⟩) ≠ 0 →
      ∀ᶠ t in atTop, 0 < σ * expPoly (applyShiftList L Q) r t := by
    intro L
    induction L with
    | nil =>
      intro Q K u _ _ hK _ _ _ _ hevent _
      filter_upwards [eventually_gt_atTop (u ⟨K - 1, by omega⟩)] with t ht
      simpa [applyShiftList] using hevent t ht
    | cons a L' ih =>
      intro Q K u hL_ne hQj hK hbounds hu_sm hu_pos hQ_zero hQ_event hQ_simple
      have hK_ge2 : 2 ≤ K := by simp at hK; omega
      let Q1 := fun k => shiftPolyBlock (r a) (r k) (Q k)
      have hQ1_eq : expPoly Q1 r = shiftDeriv (r a) (expPoly Q r) :=
        (shiftDeriv_expPoly (r a) Q r).symm
      have hQ1_bound : HasAtMostPosZerosWithMult (shiftDeriv (r a) (expPoly Q r)) (K - 1) := by
        rw [← hQ1_eq]
        have := hbounds [a] L' rfl
        have hK1 : K - 1 = L'.length + 1 := by simp at hK; omega
        simpa [applyShiftList, hK1] using this
      obtain ⟨u', hu'_sm, hu'_pos, hQ1_zero, _, hQ1_event, hQ1_simple⟩ :=
        saturated_shift_step hK_ge2 (r a) σ hσ (contDiff_expPoly Q r) u hu_sm hu_pos
          hQ_zero hQ_event hQ_simple hQ1_bound
      have ha_ne_j : a ≠ j := hL_ne a (by simp)
      have hQ1j_deg : (Q1 j).natDegree = 1 := by
        have hQj_ne : Q j ≠ 0 := fun h0 => by simp [h0] at hQj
        rw [(shiftPolyBlock_ne_zero_of_ne (fun h => ha_ne_j (hr_anti.injective h)) hQj_ne).2.1, hQj]
      have hbounds' : ∀ (L₁ L₂ : List (Fin m)), L' = L₁ ++ L₂ →
          HasAtMostPosZerosWithMult (expPoly (applyShiftList L₁ Q1) r) (L₂.length + 1) := by
        intro L₁ L₂ hL'
        have := hbounds (a :: L₁) L₂ (by simp [hL'])
        simpa [applyShiftList, Q1] using this
      have hK1 : K - 1 = L'.length + 1 := by simp at hK; omega
      have hres := ih Q1 (K - 1) u' (fun i hi => hL_ne i (by simp [hi])) hQ1j_deg hK1 hbounds'
        hu'_sm hu'_pos (fun i => by rw [hQ1_eq]; exact hQ1_zero i)
        (fun x hx => by rw [hQ1_eq]; exact hQ1_event x hx)
        (by rw [hQ1_eq]; exact hQ1_simple)
      simpa [applyShiftList, Q1] using hres
  -- Build the concrete list L consisting of (d i + 1) copies of each i ≠ j
  let L : List (Fin m) := (Finset.univ.erase j).toList.flatMap fun i => List.replicate (d i + 1) i
  have hL_ne : ∀ i ∈ L, i ≠ j := by
    intro i hi
    simp only [L, List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hi
    obtain ⟨k, hk, _, rfl⟩ := hi
    exact (Finset.mem_erase.mp hk).1
  have hL_len : L.length = Mmax - 1 := by
    have h1 : L.length = ∑ i ∈ Finset.univ.erase j, (d i + 1) := by
      dsimp only [L]
      rw [List.length_flatMap]
      have hmap : List.map (fun i => (List.replicate (d i + 1) i).length) (Finset.univ.erase j).toList =
          List.map (fun i => d i + 1) (Finset.univ.erase j).toList := by
        congr 1; ext i; simp
      rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]
    have h2 : ∑ i ∈ Finset.univ.erase j, (d i + 1) + (d j + 1) = ∑ i : Fin m, (d i + 1) :=
      Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)
    have hdj : d j = 1 := by simp [d, hj]
    omega
  -- Track how many times each index i appears in a prefix L₁ of L:
  -- For any prefix L₁ with L = L₁ ++ L₂, each i ≠ j appears at most (d i + 1) times in L₁,
  -- and its remaining count in L₂ is c(i) = L₂.count i.
  -- If c(i) = 0, then (applyShiftList L₁ P) i = 0; if c(i) ≥ 1, its natDegree ≤ c(i) - 1!
  have hprefix_deg : ∀ (L₁ L₂ : List (Fin m)), L = L₁ ++ L₂ →
      ∀ i : Fin m, i ≠ j →
        (L₂.count i = 0 → applyShiftList L₁ P i = 0) ∧
        (0 < L₂.count i → (applyShiftList L₁ P i).natDegree ≤ L₂.count i - 1) := by
    -- Helper: count of i in L is d i + 1 for i ≠ j
    have hL_count : ∀ i : Fin m, i ≠ j → L.count i = d i + 1 := by
      intro i hij
      have hnd : (Finset.univ.erase j).toList.Nodup := Finset.nodup_toList _
      have hmem : i ∈ (Finset.univ.erase j).toList :=
        Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
      have hgen : ∀ (l : List (Fin m)), l.Nodup → i ∈ l →
          (l.flatMap fun k => List.replicate (d k + 1) k).count i = d i + 1 := by
        intro l
        induction l with
        | nil => intro _ h; simp at h
        | cons a l' ih =>
          intro hnd' hmem'
          rw [List.nodup_cons] at hnd'
          rw [List.flatMap_cons, List.count_append, List.count_replicate]
          rcases List.mem_cons.mp hmem' with rfl | hmem''
          · have h0 : (l'.flatMap fun k => List.replicate (d k + 1) k).count i = 0 := by
              rw [List.count_eq_zero, List.mem_flatMap]
              rintro ⟨k, hk, hrep⟩
              rw [List.mem_replicate] at hrep
              exact hnd'.1 (hrep.2 ▸ hk)
            simp [h0]
          · have hne : a ≠ i := fun h => hnd'.1 (h ▸ hmem'')
            simp [beq_eq_false_iff_ne.mpr hne, ih hnd'.2 hmem'']
      exact hgen _ hnd hmem
    -- Induct on L₁ to relate applyShiftList L₁ P i to L₁.count i
    have hstep_cnt : ∀ (L₁ : List (Fin m)) (i : Fin m),
        (d i + 1 ≤ L₁.count i → applyShiftList L₁ P i = 0) ∧
        (L₁.count i < d i + 1 → (applyShiftList L₁ P i).natDegree ≤ d i - L₁.count i) := by
      intro L₁
      induction L₁ using List.reverseRecOn with
      | nil =>
        intro i; simp [applyShiftList]
        exact hdeg_all i
      | append_singleton L₁ a ih =>
        intro i
        have hfold : applyShiftList (L₁ ++ [a]) P i =
            shiftPolyBlock (r a) (r i) (applyShiftList L₁ P i) := by
          simp [applyShiftList]
        rw [hfold, List.count_append, List.count_singleton]
        by_cases hai : a = i
        · subst hai
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [natDegree_shiftPolyBlock_same]
          obtain ⟨hzero1, hdeg1⟩ := ih a
          constructor
          · intro hge
            by_cases hprev : d a + 1 ≤ L₁.count a
            · rw [hzero1 hprev, Polynomial.derivative_zero]
            · have hle0 : (applyShiftList L₁ P a).natDegree ≤ 0 := by
                have := hdeg1 (by omega); omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle0), Polynomial.derivative_C]
          · intro hlt
            have h1 := hdeg1 (by omega)
            by_cases h0 : (applyShiftList L₁ P a).natDegree = 0
            · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]; simp
            · have := Polynomial.natDegree_derivative_lt h0; omega
        · have hbeq : (a == i) = false := beq_eq_false_iff_ne.mpr hai
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
          obtain ⟨hzero1, hdeg1⟩ := ih i
          constructor
          · intro hge; rw [hzero1 hge]; simp [shiftPolyBlock]
          · intro hlt; exact (natDegree_shiftPolyBlock_le _ _ _).trans (hdeg1 hlt)
    intro L₁ L₂ hL i hij
    have hcnt : L₁.count i + L₂.count i = d i + 1 := by
      rw [← List.count_append, ← hL, hL_count i hij]
    obtain ⟨h1, h2⟩ := hstep_cnt L₁ i
    constructor
    · intro hc0; exact h1 (by omega)
    · intro hcpos; have := h2 (by omega); omega
  -- Check Q_j after any prefix L₁ of L: its degree is 1 and its linear coeff is
  -- β_j * ∏_{a ∈ L₁} (r a - r j)
  have hprefix_j : ∀ (L₁ : List (Fin m)), (∀ a ∈ L₁, a ≠ j) →
      (applyShiftList L₁ P j).natDegree = 1 ∧
      (applyShiftList L₁ P j).coeff 1 = (P j).coeff 1 * (L₁.map fun a => r a - r j).prod := by
    intro L₁
    induction L₁ using List.reverseRecOn with
    | nil =>
      intro _
      have hdeg1 : (P j).natDegree = 1 := by
        have hle := hdeg_init j hj
        have hge : 1 ≤ (P j).natDegree := Polynomial.le_natDegree_of_ne_zero hβ
        omega
      simp [applyShiftList, hdeg1]
    | append_singleton L₁ a ih =>
      intro hne
      have hne1 : ∀ b ∈ L₁, b ≠ j := fun b hb => hne b (by simp [hb])
      have haj : a ≠ j := hne a (by simp)
      obtain ⟨hdeg1, hcoeff1⟩ := ih hne1
      have hQ1_ne : applyShiftList L₁ P j ≠ 0 := fun h0 => by simp [h0] at hdeg1
      have hfold : applyShiftList (L₁ ++ [a]) P j =
          shiftPolyBlock (r a) (r j) (applyShiftList L₁ P j) := by
        simp [applyShiftList]
      rw [hfold]
      obtain ⟨_, hdeg2, hlc2⟩ := shiftPolyBlock_ne_zero_of_ne
        (fun h => haj (hr_anti.injective h)) hQ1_ne
      rw [hdeg1] at hdeg2
      refine ⟨hdeg2, ?_⟩
      have hlc_eq : (shiftPolyBlock (r a) (r j) (applyShiftList L₁ P j)).coeff 1 =
          (shiftPolyBlock (r a) (r j) (applyShiftList L₁ P j)).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg2]
      have hlc1_eq : (applyShiftList L₁ P j).leadingCoeff = (applyShiftList L₁ P j).coeff 1 := by
        rw [Polynomial.leadingCoeff, hdeg1]
      rw [hlc_eq, hlc2, hlc1_eq, hcoeff1, List.map_append, List.prod_append]
      simp; ring
  -- Verify zero-count upper bound for every split L = L₁ ++ L₂
  have hbounds : ∀ (L₁ L₂ : List (Fin m)), L = L₁ ++ L₂ →
      HasAtMostPosZerosWithMult (expPoly (applyShiftList L₁ P) r) (L₂.length + 1) := by
    intro L₁ L₂ hL
    let Q := applyShiftList L₁ P
    let Sact := Finset.univ.filter fun i : Fin m => i = j ∨ 0 < L₂.count i
    let eact : Fin Sact.card ≃ Sact := (Fintype.equivFinOfCardEq (Fintype.card_coe Sact)).symm
    let Q' : Fin Sact.card → Polynomial ℝ := fun a => Q (eact a).1
    let r' : Fin Sact.card → ℝ := fun a => r (eact a).1
    let d' : Fin Sact.card → ℕ := fun a => if (eact a).1 = j then 1 else L₂.count (eact a).1 - 1
    have hQj_deg := (hprefix_j L₁ (fun a ha => hL_ne a (by rw [hL]; exact List.mem_append_left _ ha))).1
    have hQj_ne : Q j ≠ 0 := fun h0 => by simp [Q, h0] at hQj_deg
    have hEq : expPoly Q r = expPoly Q' r' := by
      ext x; unfold expPoly
      calc ∑ i : Fin m, (Q i).eval x * Real.exp (-r i * x)
          = ∑ i ∈ Sact, (Q i).eval x * Real.exp (-r i * x) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp only [Sact, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt,
                Nat.le_zero] at hi
              dsimp [Q]; rw [(hprefix_deg L₁ L₂ hL i hi.1).1 hi.2]; simp
        _ = ∑ a : Sact, (Q a.1).eval x * Real.exp (-r a.1 * x) := (Finset.sum_coe_sort Sact _).symm
        _ = ∑ a : Fin Sact.card, (Q' a).eval x * Real.exp (-r' a * x) :=
              (Equiv.sum_comp eact (fun a : Sact => (Q a.1).eval x * Real.exp (-r a.1 * x))).symm
    have hsum_d' : (∑ a : Fin Sact.card, (d' a + 1)) - 1 = L₂.length + 1 := by
      have hjS : j ∈ Sact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      have hcnt_j : L₂.count j = 0 := by
        rw [List.count_eq_zero]
        intro hjmem; exact hL_ne j (by rw [hL]; exact List.mem_append_right _ hjmem) rfl
      have hsum : ∑ a : Fin Sact.card, (d' a + 1) = L₂.length + 2 := by
        calc ∑ a : Fin Sact.card, (d' a + 1)
            = ∑ x : Sact, (if x.1 = j then 2 else L₂.count x.1) := by
                rw [← Equiv.sum_comp eact (fun x : Sact => if x.1 = j then 2 else L₂.count x.1)]
                refine Finset.sum_congr rfl fun a _ => ?_
                dsimp [d']
                split_ifs with h
                · rfl
                · have hpos : 0 < L₂.count (eact a).1 :=
                    ((Finset.mem_filter.mp (eact a).2).2).resolve_left h
                  omega
          _ = ∑ i ∈ Sact, (if i = j then 2 else L₂.count i) :=
                Finset.sum_coe_sort Sact (fun i => if i = j then 2 else L₂.count i)
          _ = (∑ i ∈ Sact.erase j, L₂.count i) + 2 := by
                rw [← Finset.sum_erase_add Sact _ hjS]
                simp only [↓reduceIte]
                congr 1
                refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          _ = (∑ i : Fin m, L₂.count i) + 2 := by
                congr 1
                refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
                by_cases hij : i = j
                · subst hij; exact hcnt_j
                · have : ¬ (0 < L₂.count i) := fun hpos =>
                    hi (Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hpos⟩⟩)
                  omega
          _ = L₂.length + 2 := by
                have hsum_cnt : ∀ l : List (Fin m), ∑ i : Fin m, l.count i = l.length := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons a l' ihl =>
                    simp only [List.count_cons, List.length_cons]
                    rw [Finset.sum_add_distrib, ihl]
                    have : (∑ i : Fin m, if a == i then 1 else 0) = 1 := by simp [beq_iff_eq]
                    omega
                rw [hsum_cnt L₂]
      omega
    rw [hEq, ← hsum_d']
    refine expPoly_zero_count_le Q' r' d'
      (fun a b h => eact.injective (Subtype.ext (hr_anti.injective h)))
      (fun a => ?_)
      ⟨eact.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩, by simpa [Q'] using hQj_ne⟩
    dsimp [Q', d']
    split_ifs with h
    · rw [h]; exact hQj_deg.le
    · have hpos : 0 < L₂.count (eact a).1 := ((Finset.mem_filter.mp (eact a).2).2).resolve_left h
      exact (hprefix_deg L₁ L₂ hL (eact a).1 h).2 hpos
  -- Apply helim_list to conclude σ * (applyShiftList L P)(t) > 0 eventually!
  have hQj_deg0 : (P j).natDegree = 1 := by
    have hle := hdeg_init j hj
    have hge : 1 ≤ (P j).natDegree := Polynomial.le_natDegree_of_ne_zero hβ
    omega
  have hfinal_event : ∀ᶠ t in atTop, 0 < σ * expPoly (applyShiftList L P) r t :=
    helim_list L P Mmax z hL_ne hQj_deg0 (by omega) hbounds hz_sm hz_pos hz_zero hN_event
      (hN_simple ⟨Mmax - 1, by omega⟩)
  -- Compute expPoly (applyShiftList L P) r t = (c₁ t + c₀) e^{-r_j t}
  have hfinal_form : ∀ t, expPoly (applyShiftList L P) r t =
      ((applyShiftList L P j).coeff 1 * t + (applyShiftList L P j).coeff 0) * Real.exp (-r j * t) := by
    intro t
    unfold expPoly
    rw [Finset.sum_eq_single j]
    · have hdeg1 := (hprefix_j L hL_ne).1
      have hlin : applyShiftList L P j =
          Polynomial.C ((applyShiftList L P j).coeff 0) +
          Polynomial.C ((applyShiftList L P j).coeff 1) * Polynomial.X := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (applyShiftList L P j).natDegree < n + 2)]
      conv_lhs => rw [hlin]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    · intro i _ hij
      have h0 := (hprefix_deg L [] (by simp) i hij).1 (by simp)
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Compute the sign of c₁ = β_j * ∏_{i ≠ j} (r_i - r_j)^{d_i + 1}
  have hc1_eq : (applyShiftList L P j).coeff 1 =
      (P j).coeff 1 * ∏ i ∈ Finset.univ.erase j, (r i - r j) ^ (d i + 1) := by
    rw [(hprefix_j L hL_ne).2]
    congr 1
    have hpf : (List.flatMap (fun i => List.replicate (d i + 1) i) (Finset.univ.erase j).toList |>.map
        (fun a => r a - r j)).prod =
        ∏ i ∈ Finset.univ.erase j, (r i - r j) ^ (d i + 1) := by
      have hprod_list : (List.map (fun i => (r i - r j) ^ (d i + 1)) (Finset.univ.erase j).toList).prod =
          ∏ i ∈ Finset.univ.erase j, (r i - r j) ^ (d i + 1) := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.prod_eq_multiset_prod]
      rw [← hprod_list]
      generalize (Finset.univ.erase j).toList = l
      induction l with
      | nil => simp
      | cons a l' ih =>
        rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
          List.prod_replicate, List.map_cons, List.prod_cons, ih]
    simpa [L] using hpf
  -- Determine the sign of the product ∏_{i ≠ j} (r_i - r_j)^{d_i + 1}
  have hprod_sign :
      (d_last = 1 → 0 < ∏ i ∈ Finset.univ.erase j, (r i - r j) ^ (d i + 1)) ∧
      (d_last = 0 → ∏ i ∈ Finset.univ.erase j, (r i - r j) ^ (d i + 1) < 0) := by
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast_mem : last ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega,
        Finset.mem_univ _⟩
    rw [← Finset.prod_erase_mul _ _ hlast_mem]
    have hrest_pos : 0 < ∏ i ∈ (Finset.univ.erase j).erase last, (r i - r j) ^ (d i + 1) := by
      refine Finset.prod_pos fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hilast : i ≠ last := (Finset.mem_erase.mp hi).1
      have hilt : i.1 < m - 1 := by
        have := i.2; have : i.1 ≠ m - 1 := fun h => hilast (Fin.ext h); omega
      have hdi : d i + 1 = 2 := by simp [d, hilt]
      rw [hdi]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hij (hr_anti.injective h)))
    have hlast_neg : r last - r j < 0 := sub_neg.mpr (hr_anti (by simp [Fin.lt_def, last]; exact hj))
    have hd_last_eq : d last = d_last := by simp [d, last]
    rw [hd_last_eq]
    constructor
    · intro h1; rw [h1]; exact mul_pos hrest_pos (sq_pos_of_neg hlast_neg)
    · intro h0; rw [h0, zero_add, pow_one]; exact mul_neg_of_pos_of_neg hrest_pos hlast_neg
  -- Since σ * (c₁ t + c₀) e^{-r_j t} > 0 eventually, we must have σ * c₁ > 0!
  have hσc1_pos : 0 < σ * (applyShiftList L P j).coeff 1 := by
    have hc1_ne : (applyShiftList L P j).coeff 1 ≠ 0 := by
      rw [hc1_eq]
      refine mul_ne_zero hβ ?_
      rcases hd_last with h0 | h1
      · exact (hprod_sign.2 h0).ne
      · exact (hprod_sign.1 h1).ne'
    by_contra hle; push_neg at hle
    have hneg : σ * (applyShiftList L P j).coeff 1 < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero (by rcases hσ with h | h <;> rw [h] <;> norm_num) hc1_ne)
    -- Then for large t, σ * (c₁ t + c₀) < 0, contradicting hfinal_event!
    have hbad : ∀ᶠ t in atTop, σ * (applyShiftList L P j).coeff 1 * t +
        σ * (applyShiftList L P j).coeff 0 < 0 := by
      have ht := tendsto_id.const_mul_atTop_of_neg hneg
      have ht' := ht.atBot_add (tendsto_const_nhds (x := σ * (applyShiftList L P j).coeff 0))
      exact ht'.eventually (Iio_mem_atBot 0)
    obtain ⟨t, ht1, ht2⟩ := (hfinal_event.and hbad).exists
    rw [hfinal_form t] at ht1
    have hmul : σ * (((applyShiftList L P j).coeff 1 * t + (applyShiftList L P j).coeff 0) *
        Real.exp (-r j * t)) =
        (σ * (applyShiftList L P j).coeff 1 * t + σ * (applyShiftList L P j).coeff 0) *
        Real.exp (-r j * t) := by ring
    rw [hmul] at ht1
    have := mul_neg_of_neg_of_pos ht2 (Real.exp_pos (-r j * t))
    linarith
  -- Deduce that (if d_last = 1 then β_j else -β_j) has the same sign as σ!
  have hsame : 0 < (if d_last = 1 then (P j).coeff 1 else -(P j).coeff 1) * σ := by
    rw [hc1_eq] at hσc1_pos
    rcases hd_last with h0 | h1
    · simp only [h0, zero_ne_one, ↓reduceIte]
      have hp := hprod_sign.2 h0
      -- σ * (β_j * prod) > 0 and prod < 0 ⇒ (-β_j) * σ > 0
      nlinarith
    · simp only [h1, ↓reduceIte]
      have hp := hprod_sign.1 h1
      nlinarith
  -- Finally, since σ * N(t) > 0 for all t > z_last, multiplying by (if ... else ...) * σ > 0 gives the result!
  filter_upwards [eventually_gt_atTop z_last] with t ht
  have h1 := hN_event t ht
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hprod := mul_pos hsame h1
  have heq : ((if d_last = 1 then (P j).coeff 1 else -(P j).coeff 1) * σ) * (σ * expPoly P r t) =
      σ ^ 2 * ((if d_last = 1 then (P j).coeff 1 else -(P j).coeff 1) * expPoly P r t) := by ring
  rw [heq, hσ2, one_mul] at hprod
  exact hprod

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
