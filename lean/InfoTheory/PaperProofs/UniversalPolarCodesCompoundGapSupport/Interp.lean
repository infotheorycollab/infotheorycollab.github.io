import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.CodeModel
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.BinaryF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Flagged-mixture interpolation (Lemma 5)

The code conditional entropy `condEnt ν r C = H(X | Y)` (nats) under the
labelled channel with label law `ν`, and its derivative along the affine
path of label laws `ν₀ + θ (ν₁ - ν₀)`. Because the labels are observed, the
entropy is multi-affine in the per-coordinate label laws, and the chain rule
at coordinate `j` gives

`d/dθ H(X | Y) = - Σ_j E[ Σ_a (ν₁ a - ν₀ a) ι_{r a}(m_j) ]`,

where `m_j` is the extrinsic mean and `ι_ρ(m) = fb ρ - fb(ρ m)` is the
information a reliability-`ρ` bit carries about an input of mean `m`.

The concrete channels live on four labels with reliabilities `t, u, 0, 1`:
`S = BSC` (label `t`), `Q_u` (label `u` w.p. `fb t / fb u`, else erased),
`E = BEC` (label `1` w.p. `fb t / ln 2`, else erased), and the flagged
mixture `W_θ = (1-θ) S + θ Q_u`.
-/

open scoped BigOperators
open Real

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Interp

open CodeModel BinaryF Classical

variable {ℓ : ℕ} {K : Type} [Fintype K]

set_option linter.unusedSectionVars false

/-- Binary entropy (nats) of a reliability-`ρ` bit; `fb ρ = ln 2 - bent ρ`. -/
noncomputable def bent (ρ : ℝ) : ℝ := negMulLog ((1 + ρ) / 2) + negMulLog ((1 - ρ) / 2)

theorem fb_eq_bent (ρ : ℝ) : fb ρ = Real.log 2 - bent ρ := by unfold fb bent; ring

/-- Information carried by a reliability-`ρ` bit about an input of mean `m`. -/
noncomputable def iota (ρ m : ℝ) : ℝ := fb ρ - fb (ρ * m)

theorem iota_zero_rel (m : ℝ) : iota 0 m = 0 := by simp [iota]

theorem bsw_zero' (ρ : ℝ) : bsw ρ 0 = (1 + ρ) / 2 := by simp [bsw, sgn_zero]

theorem bsw_one' (ρ : ℝ) : bsw ρ 1 = (1 - ρ) / 2 := by simp [bsw, sgn_one]; ring

theorem sum_nml_bsw (ρ : ℝ) (b : ZMod 2) :
    ∑ s : ZMod 2, negMulLog (bsw ρ (s + b)) = bent ρ := by
  rw [zmod2_sum]
  rcases zmod2_cases b with rfl | rfl
  · rw [add_zero, add_zero, bsw_zero', bsw_one']; rfl
  · rw [zero_add, show (1 : ZMod 2) + 1 = 0 by decide, bsw_zero', bsw_one', bent, add_comm]

theorem sum_nml_bsw_mul (ρ L : ℝ) (b : ZMod 2) :
    ∑ s : ZMod 2, negMulLog (bsw ρ (s + b) * L) = negMulLog L + L * bent ρ := by
  simp_rw [negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_nml_bsw, bsw_sum]
  ring

/-! ### The entropy integrand and its one-coordinate chain rule -/

/-- Mass with coordinate `j` removed. -/
noncomputable def massR (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (j : Fin ℓ)
    (ω : Obs ℓ K) : ℝ :=
  ∑ c : C, likRest r ∅ j ω c

/-- Entropy integrand: `Σ_ω lw ω · cent ω = H(X | Y)` in nats. -/
noncomputable def cent (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) : ℝ :=
  (∑ c : C, negMulLog (lik r ∅ ω c) - negMulLog (mass r ∅ C ω)) / Fintype.card C

/-- The same integrand with coordinate `j` removed. -/
noncomputable def centR (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (j : Fin ℓ)
    (ω : Obs ℓ K) : ℝ :=
  (∑ c : C, negMulLog (likRest r ∅ j ω c) - negMulLog (massR r C j ω)) / Fintype.card C

/-- The code conditional entropy `H(X | Y)` in nats. -/
noncomputable def condEnt (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) : ℝ :=
  ∑ ω, lw ν ω * cent r C ω

variable {r : K → ℝ} {ν : K → ℝ}

theorem lik_update_obs (r : K → ℝ) (j : Fin ℓ) (ω : Obs ℓ K) (o : K × ZMod 2) (x : Word ℓ) :
    lik r ∅ (Function.update ω j o) x = bsw (r o.1) (o.2 + x j) * likRest r ∅ j ω x := by
  rw [lik_eq_mul_rest r ∅ j, likRest_update, rel_update_self]
  simp

theorem lik_update_erased (r : K → ℝ) {E : Finset (Fin ℓ)} {j : Fin ℓ} (hj : j ∈ E)
    (ω : Obs ℓ K) (o : K × ZMod 2) (x : Word ℓ) :
    lik r E (Function.update ω j o) x = lik r E ω x := by
  rw [lik_eq_mul_rest r E j, lik_eq_mul_rest r E j ω, likRest_update]
  simp [rel, hj, bsw_zero_rel]

theorem ext_update (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (j : Fin ℓ) (ω : Obs ℓ K)
    (o : K × ZMod 2) : ext r C j (Function.update ω j o) = ext r C j ω := by
  have h := lik_update_erased r (Finset.mem_singleton_self j) ω o
  unfold ext post mass
  simp_rw [h]

theorem lik_single (r : K → ℝ) (j : Fin ℓ) (ω : Obs ℓ K) (x : Word ℓ) :
    lik r {j} ω x = 1 / 2 * likRest r ∅ j ω x := by
  rw [lik_eq_mul_rest r {j} j, show ({j} : Finset (Fin ℓ)) = insert j ∅ by simp, likRest_insert]
  simp [rel, bsw_zero_rel]

/-- `massR · m_j = Σ_c (-1)^{c_j} likRest(c)`. -/
theorem massR_mul_ext (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (j : Fin ℓ)
    (ω : Obs ℓ K) :
    massR r C j ω * ext r C j ω = ∑ c : C, sgn ((c : Word ℓ) j) * likRest r ∅ j ω c := by
  have h := sum_mul_lik_eq hr {j} C ω (fun c => sgn (c j))
  simp_rw [lik_single] at h
  unfold mass at h
  simp_rw [lik_single] at h
  unfold ext massR
  rw [← Finset.mul_sum] at h
  have h2 : ∑ c : C, sgn ((c : Word ℓ) j) * (1 / 2 * likRest r ∅ j ω c) =
      1 / 2 * ∑ c : C, sgn ((c : Word ℓ) j) * likRest r ∅ j ω c := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [h2] at h
  linarith

theorem mass_update_obs (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (j : Fin ℓ)
    (ω : Obs ℓ K) (a : K) (s : ZMod 2) :
    mass r ∅ C (Function.update ω j (a, s)) = bsw (r a * ext r C j ω) s * massR r C j ω := by
  unfold mass
  simp_rw [lik_update_obs]
  have h (c : C) : bsw (r a) (s + (c : Word ℓ) j) * likRest r ∅ j ω c =
      likRest r ∅ j ω c / 2 + r a * sgn s / 2 * (sgn ((c : Word ℓ) j) * likRest r ∅ j ω c) := by
    unfold bsw; rw [sgn_add]; ring
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← massR_mul_ext hr]
  unfold bsw massR
  ring

/-- **One-coordinate chain rule.** Summing the integrand over the received
bit at coordinate `j` with label `a` removes `j` at the cost of the
information `ι_{r a}(m_j)`. -/
theorem cent_update_sum (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (j : Fin ℓ)
    (ω : Obs ℓ K) (a : K) :
    ∑ s : ZMod 2, cent r C (Function.update ω j (a, s)) =
      centR r C j ω - massR r C j ω / Fintype.card C * iota (r a) (ext r C j ω) := by
  unfold cent centR
  rw [← Finset.sum_div]
  simp_rw [mass_update_obs hr C j ω a, lik_update_obs]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have h1 : ∑ c : C, ∑ s : ZMod 2, negMulLog (bsw (r a) (s + (c : Word ℓ) j) *
      likRest r ∅ j ω c) = ∑ c : C, negMulLog (likRest r ∅ j ω c) + massR r C j ω * bent (r a) := by
    simp_rw [sum_nml_bsw_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have h2 : ∑ s : ZMod 2, negMulLog (bsw (r a * ext r C j ω) s * massR r C j ω) =
      negMulLog (massR r C j ω) + massR r C j ω * bent (r a * ext r C j ω) := by
    simpa using sum_nml_bsw_mul (r a * ext r C j ω) (massR r C j ω) 0
  rw [h1, h2, iota, fb_eq_bent, fb_eq_bent]
  have hc : (Fintype.card C : ℝ) ≠ 0 := (card_code_pos C).ne'
  field_simp
  ring

/-- Weighted sum of the integrand over coordinate `j` against a signed label
weight `d` of total mass zero. -/
theorem cent_slice (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (j : Fin ℓ)
    (ω : Obs ℓ K) (d : K → ℝ) (hd : ∑ a, d a = 0) :
    ∑ o : K × ZMod 2, d o.1 * cent r C (Function.update ω j o) =
      -(massR r C j ω / Fintype.card C * ∑ a, d a * iota (r a) (ext r C j ω)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, cent_update_sum hr C j ω]
  have h (a : K) : d a * (centR r C j ω - massR r C j ω / Fintype.card C *
      iota (r a) (ext r C j ω)) = centR r C j ω * d a -
        massR r C j ω / Fintype.card C * (d a * iota (r a) (ext r C j ω)) := by ring
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, ← Finset.mul_sum, hd,
    ← Finset.mul_sum]
  ring

/-! ### Derivative of label-weighted sums along an affine path of laws -/

/-- The affine path of label laws. -/
def mix (ν₀ ν₁ : K → ℝ) (θ : ℝ) : K → ℝ := fun a => ν₀ a + θ * (ν₁ a - ν₀ a)

theorem mix_lawOK {ν₀ ν₁ : K → ℝ} (h₀ : LawOK ν₀) (h₁ : LawOK ν₁) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : LawOK (mix ν₀ ν₁ θ) := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold mix
    have := h₀.1 a; have := h₁.1 a
    nlinarith [hθ.1, hθ.2]
  · unfold mix
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h₀.2, h₁.2]
    ring

theorem mix_zero (ν₀ ν₁ : K → ℝ) : mix ν₀ ν₁ 0 = ν₀ := by funext a; simp [mix]

theorem mix_one (ν₀ ν₁ : K → ℝ) : mix ν₀ ν₁ 1 = ν₁ := by funext a; simp [mix]

theorem hasDerivAt_lw (ν₀ ν₁ : K → ℝ) (ω : Obs ℓ K) (θ : ℝ) :
    HasDerivAt (fun θ => lw (mix ν₀ ν₁ θ) ω)
      (∑ j, (ν₁ (ω j).1 - ν₀ (ω j).1) * lwRest (mix ν₀ ν₁ θ) j ω) θ := by
  have h : ∀ k ∈ (Finset.univ : Finset (Fin ℓ)),
      HasDerivAt (fun θ => mix ν₀ ν₁ θ (ω k).1) (ν₁ (ω k).1 - ν₀ (ω k).1) θ := by
    intro k _
    unfold mix
    simpa using ((hasDerivAt_id θ).mul_const (ν₁ (ω k).1 - ν₀ (ω k).1)).const_add (ν₀ (ω k).1)
  have := HasDerivAt.fun_finsetProd h
  unfold lw lwRest
  convert this using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm]

theorem hasDerivAt_sum_lw (ν₀ ν₁ : K → ℝ) (F : Obs ℓ K → ℝ) (θ : ℝ) :
    HasDerivAt (fun θ => ∑ ω, lw (mix ν₀ ν₁ θ) ω * F ω)
      (∑ j, ∑ ω, (ν₁ (ω j).1 - ν₀ (ω j).1) * lwRest (mix ν₀ ν₁ θ) j ω * F ω) θ := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun ω _ => (hasDerivAt_lw ν₀ ν₁ ω θ).mul_const (F ω))
  convert h using 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Slicing a signed-weight sum at coordinate `j`. -/
theorem sum_dlw_slice (ν d : K → ℝ) (j : Fin ℓ) (o₀ : K × ZMod 2) (F : Obs ℓ K → ℝ) :
    ∑ ω, d (ω j).1 * lwRest ν j ω * F ω =
      ∑ ω, if ω j = o₀ then lwRest ν j ω * ∑ o : K × ZMod 2, d o.1 * F (Function.update ω j o)
        else 0 := by
  rw [sum_update_split j o₀]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω j = o₀
  · rw [if_pos h, if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Function.update_self, lwRest_update]
    ring
  · rw [if_neg h, if_neg h]

/-- Expectation of a function of the extrinsic mean `m_j`, sliced at `j`. -/
theorem expect_ext_slice (hν : LawOK ν) (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ))
    (j : Fin ℓ) (o₀ : K × ZMod 2) (Φ : ℝ → ℝ) :
    expect ν r C (fun ω => Φ (ext r C j ω)) =
      ∑ ω, if ω j = o₀ then lwRest ν j ω * (massR r C j ω / Fintype.card C) * Φ (ext r C j ω)
        else 0 := by
  unfold expect
  rw [sum_update_split j o₀]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω j = o₀
  · rw [if_pos h, if_pos h]
    simp_rw [ext_update]
    have h1 : ∀ o : K × ZMod 2, lw ν (Function.update ω j o) *
        (mass r ∅ C (Function.update ω j o) / Fintype.card C) * Φ (ext r C j ω) =
        (∑ c : C, lw ν (Function.update ω j o) * lik r ∅ (Function.update ω j o) c * 1) *
          (Φ (ext r C j ω) / Fintype.card C) := by
      intro o; unfold mass; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl fun o _ => h1 o, ← Finset.sum_mul, Finset.sum_comm]
    simp_rw [sum_update_weight hν r ∅ j ω]
    unfold massR
    rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  · rw [if_neg h, if_neg h]

theorem nonempty_obs (hν : LawOK ν) : Nonempty (K × ZMod 2) := by
  by_cases hK : Nonempty K
  · obtain ⟨a⟩ := hK; exact ⟨(a, 0)⟩
  · exfalso
    have := hν.2
    rw [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hK), Finset.sum_empty] at this
    exact zero_ne_one this

/-- The information functional of a signed label weight. -/
noncomputable def gainFn (d r : K → ℝ) (m : ℝ) : ℝ := ∑ a, d a * iota (r a) m

/-- **Derivative of the code entropy along the path of label laws.** -/
theorem hasDerivAt_condEnt {ν₀ ν₁ : K → ℝ} (h₀ : LawOK ν₀) (h₁ : LawOK ν₁) (hr : RelOK r)
    (C : Submodule (ZMod 2) (Word ℓ)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun θ => condEnt (mix ν₀ ν₁ θ) r C)
      (-∑ j, expect (mix ν₀ ν₁ θ) r C
        (fun ω => gainFn (fun a => ν₁ a - ν₀ a) r (ext r C j ω))) θ := by
  have hd : ∑ a, (ν₁ a - ν₀ a) = 0 := by rw [Finset.sum_sub_distrib, h₀.2, h₁.2, sub_self]
  obtain ⟨o₀⟩ := nonempty_obs h₀
  have hl := mix_lawOK h₀ h₁ hθ
  have h := hasDerivAt_sum_lw ν₀ ν₁ (cent r C) θ
  unfold condEnt
  convert h using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_dlw_slice (mix ν₀ ν₁ θ) (fun a => ν₁ a - ν₀ a) j o₀,
    expect_ext_slice hl hr C j o₀, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω j = o₀
  · rw [if_pos hω, if_pos hω, cent_slice hr C j ω _ hd, gainFn]
    ring
  · rw [if_neg hω, if_neg hω, neg_zero]

/-! ### Monotonicity and the gain bound -/

theorem expect_le (hν : LawOK ν) (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ))
    {F G : Obs ℓ K → ℝ} (h : ∀ ω, F ω ≤ G ω) : expect ν r C F ≤ expect ν r C G := by
  unfold expect
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) ?_
  exact mul_nonneg (lw_nonneg hν ω) (div_nonneg (mass_nonneg hr ∅ C ω) (card_code_pos C).le)

theorem expect_const_mul (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (κ : ℝ)
    (F : Obs ℓ K → ℝ) : expect ν r C (fun ω => κ * F ω) = κ * expect ν r C F := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Total extrinsic softness `A = Σ_j E[m_j² (1 - m_j²)]`. -/
noncomputable def soft (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) : ℝ :=
  ∑ j, expect ν r C (fun ω => ext r C j ω ^ 2 * (1 - ext r C j ω ^ 2))

theorem deriv_le_neg_soft {ν₀ ν₁ : K → ℝ} (h₀ : LawOK ν₀) (h₁ : LawOK ν₁) (hr : RelOK r)
    (C : Submodule (ZMod 2) (Word ℓ)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {κ : ℝ}
    (hgain : ∀ m : ℝ, |m| ≤ 1 → κ * (m ^ 2 * (1 - m ^ 2)) ≤ gainFn (fun a => ν₁ a - ν₀ a) r m) :
    -∑ j, expect (mix ν₀ ν₁ θ) r C (fun ω => gainFn (fun a => ν₁ a - ν₀ a) r (ext r C j ω)) ≤
      -(κ * soft (mix ν₀ ν₁ θ) r C) := by
  have hl := mix_lawOK h₀ h₁ hθ
  rw [neg_le_neg_iff, soft, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← expect_const_mul]
  exact expect_le hl hr C fun ω => hgain _ (abs_ext_le hr C j ω)

theorem condEnt_antitoneOn {ν₀ ν₁ : K → ℝ} (h₀ : LawOK ν₀) (h₁ : LawOK ν₁) (hr : RelOK r)
    (C : Submodule (ZMod 2) (Word ℓ))
    (hgain : ∀ m : ℝ, |m| ≤ 1 → 0 ≤ gainFn (fun a => ν₁ a - ν₀ a) r m) :
    AntitoneOn (fun θ => condEnt (mix ν₀ ν₁ θ) r C) (Set.Icc 0 1) := by
  have hD := fun θ (hθ : θ ∈ Set.Icc (0 : ℝ) 1) => hasDerivAt_condEnt h₀ h₁ hr C hθ
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (f' := fun θ => -∑ j, expect (mix ν₀ ν₁ θ) r C
      (fun ω => gainFn (fun a => ν₁ a - ν₀ a) r (ext r C j ω)))
    (fun θ hθ => (hD θ hθ).continuousAt.continuousWithinAt) (fun θ hθ => ?_) (fun θ hθ => ?_)
  · rw [interior_Icc] at hθ
    exact (hD θ (Set.Ioo_subset_Icc_self hθ)).hasDerivWithinAt
  · rw [interior_Icc] at hθ
    have := deriv_le_neg_soft h₀ h₁ hr C (Set.Ioo_subset_Icc_self hθ) (κ := 0)
      (fun m hm => by simpa using hgain m hm)
    simpa using this

/-! ### The four-label channels -/

/-- Reliabilities: `S` (label 0), `Q_u` unerased (1), erased (2), `E` unerased (3). -/
noncomputable def rel4 (t u : ℝ) : Fin 4 → ℝ := ![t, u, 0, 1]

/-- The BSC with reliability `t`. -/
noncomputable def lawS : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- The equal-capacity channel `Q_u`. -/
noncomputable def lawQ (t u : ℝ) : Fin 4 → ℝ := ![0, fb t / fb u, 1 - fb t / fb u, 0]

/-- The BEC of capacity `fb t` (nats). -/
noncomputable def lawE (t : ℝ) : Fin 4 → ℝ :=
  ![0, 0, 1 - fb t / Real.log 2, fb t / Real.log 2]

/-- The flagged mixture `W_θ = (1 - θ) S + θ Q_u`. -/
noncomputable def lawW (t u θ : ℝ) : Fin 4 → ℝ := mix lawS (lawQ t u) θ

/-- Admissible parameters `0 < t < u < 1`. -/
structure Params (t u : ℝ) : Prop where
  t_pos : 0 < t
  t_lt_u : t < u
  u_lt_one : u < 1

/-- The Lemma 5 gain constant (nats). -/
noncomputable def kappa (t u : ℝ) : ℝ := t ^ 2 * u ^ 2 * (u ^ 2 - t ^ 2) / (24 * fb u)

variable {t u : ℝ}

theorem Params.abs_t (hp : Params t u) : |t| < 1 := by
  rw [abs_of_pos hp.t_pos]; linarith [hp.t_lt_u, hp.u_lt_one]

theorem Params.abs_u (hp : Params t u) : |u| < 1 := by
  rw [abs_of_pos (hp.t_pos.trans hp.t_lt_u)]; exact hp.u_lt_one

theorem Params.fb_u_pos (hp : Params t u) : 0 < fb u :=
  fb_pos hp.abs_u (hp.t_pos.trans hp.t_lt_u).ne'

theorem Params.fb_t_pos (hp : Params t u) : 0 < fb t := fb_pos hp.abs_t hp.t_pos.ne'

theorem Params.fb_t_le_u (hp : Params t u) : fb t ≤ fb u := by
  refine fb_mono ?_ hp.abs_u
  rw [abs_of_pos hp.t_pos, abs_of_pos (hp.t_pos.trans hp.t_lt_u)]; exact hp.t_lt_u.le

theorem bent_nonneg {ρ : ℝ} (h : |ρ| ≤ 1) : 0 ≤ bent ρ := by
  have h1 := neg_abs_le ρ; have h2 := le_abs_self ρ
  unfold bent
  exact add_nonneg (negMulLog_nonneg (by linarith) (by linarith))
    (negMulLog_nonneg (by linarith) (by linarith))

theorem fb_le_log_two {ρ : ℝ} (h : |ρ| ≤ 1) : fb ρ ≤ Real.log 2 := by
  rw [fb_eq_bent]; linarith [bent_nonneg h]

theorem Params.kappa_pos (hp : Params t u) : 0 < kappa t u := by
  have ht := hp.t_pos; have hu := hp.t_pos.trans hp.t_lt_u
  have : t ^ 2 < u ^ 2 := by nlinarith [hp.t_lt_u]
  unfold kappa
  have := hp.fb_u_pos
  have : 0 < u ^ 2 - t ^ 2 := by linarith
  positivity

theorem rel4_ok (hp : Params t u) : RelOK (rel4 t u) := by
  have ht := hp.t_pos; have hu := hp.t_lt_u; have h1 := hp.u_lt_one
  intro a
  fin_cases a <;> simp [rel4] <;> constructor <;> linarith

theorem lawS_ok : LawOK lawS := by
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a <;> simp [lawS]
  · simp [lawS, Fin.sum_univ_four]

theorem lawQ_ok (hp : Params t u) : LawOK (lawQ t u) := by
  have h1 := hp.fb_u_pos; have h2 := hp.fb_t_pos; have h3 := hp.fb_t_le_u
  have hq : fb t / fb u ≤ 1 := (div_le_one h1).mpr h3
  have hq0 : 0 ≤ fb t / fb u := div_nonneg h2.le h1.le
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a <;> simp [lawQ] <;> linarith
  · simp [lawQ, Fin.sum_univ_four]

theorem lawE_ok (hp : Params t u) : LawOK (lawE t) := by
  have h2 := hp.fb_t_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : fb t ≤ Real.log 2 := fb_le_log_two hp.abs_t.le
  have hq : fb t / Real.log 2 ≤ 1 := (div_le_one hl).mpr h3
  have hq0 : 0 ≤ fb t / Real.log 2 := div_nonneg h2.le hl.le
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a <;> simp [lawE] <;> linarith
  · simp [lawE, Fin.sum_univ_four]

theorem gain_SQ (hp : Params t u) (m : ℝ) :
    gainFn (fun a => lawQ t u a - lawS a) (rel4 t u) m =
      (fb (t * m) * fb u - fb t * fb (u * m)) / fb u := by
  have h1 := hp.fb_u_pos.ne'
  simp only [gainFn, Fin.sum_univ_four, lawQ, lawS, rel4, iota]
  simp
  field_simp
  ring

/-- **Lemma 5, single-use gain** for the step `S → Q_u`. -/
theorem gain_SQ_ge (hp : Params t u) {m : ℝ} (hm : |m| ≤ 1) :
    kappa t u * (m ^ 2 * (1 - m ^ 2)) ≤ gainFn (fun a => lawQ t u a - lawS a) (rel4 t u) m := by
  rw [gain_SQ hp, kappa, le_div_iff₀ hp.fb_u_pos]
  have h := fb_cross_ge hp.t_pos.le hp.t_lt_u.le hp.u_lt_one hm
  have h1 := hp.fb_u_pos.ne'
  have : t ^ 2 * u ^ 2 * (u ^ 2 - t ^ 2) / (24 * fb u) * (m ^ 2 * (1 - m ^ 2)) * fb u =
      t ^ 2 * u ^ 2 * (u ^ 2 - t ^ 2) * (m ^ 2 * (1 - m ^ 2)) / 24 := by
    field_simp
  rw [this]
  linarith

/-- The step `Q_u → E` carries nonnegative gain. -/
theorem gain_QE_nonneg (hp : Params t u) {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ gainFn (fun a => lawE t a - lawQ t u a) (rel4 t u) m := by
  have h1 := hp.fb_u_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc := fb_cross_one (hp.t_pos.trans hp.t_lt_u).le hp.u_lt_one hm
  have heq : gainFn (fun a => lawE t a - lawQ t u a) (rel4 t u) m =
      fb t * (fb (u * m) * Real.log 2 - fb m * fb u) / (fb u * Real.log 2) := by
    simp only [gainFn, Fin.sum_univ_four, lawQ, lawE, rel4, iota]
    simp [fb_one]
    field_simp
    ring
  rw [heq]
  exact div_nonneg (mul_nonneg hp.fb_t_pos.le (by linarith)) (by positivity)

/-- **Lemma 5 (code level).** Along the flagged mixture the code entropy has
derivative at most `-κ A(θ)`, and `H_S ≥ H_{W_θ} ≥ H_{Q_u} ≥ H_E`. -/
theorem lemma5_deriv (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ D', HasDerivAt (fun θ => condEnt (lawW t u θ) (rel4 t u) C) D' θ ∧
      D' ≤ -(kappa t u * soft (lawW t u θ) (rel4 t u) C) :=
  ⟨_, hasDerivAt_condEnt lawS_ok (lawQ_ok hp) (rel4_ok hp) C hθ,
    deriv_le_neg_soft lawS_ok (lawQ_ok hp) (rel4_ok hp) C hθ fun _ hm => gain_SQ_ge hp hm⟩

theorem condEnt_W_antitone (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) :
    AntitoneOn (fun θ => condEnt (lawW t u θ) (rel4 t u) C) (Set.Icc 0 1) :=
  condEnt_antitoneOn lawS_ok (lawQ_ok hp) (rel4_ok hp) C fun m hm =>
    le_trans (mul_nonneg (hp.kappa_pos.le) (mul_nonneg (sq_nonneg m) (by
      have : m ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg m]
      linarith))) (gain_SQ_ge hp hm)

theorem condEnt_Q_ge_E (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) :
    condEnt (lawE t) (rel4 t u) C ≤ condEnt (lawQ t u) (rel4 t u) C := by
  have h := condEnt_antitoneOn (lawQ_ok hp) (lawE_ok hp) (rel4_ok hp) C fun m hm =>
    gain_QE_nonneg hp hm
  have := h (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [mix_zero, mix_one] using this

theorem lemma5_order (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    condEnt (lawE t) (rel4 t u) C ≤ condEnt (lawW t u θ) (rel4 t u) C ∧
      condEnt (lawW t u θ) (rel4 t u) C ≤ condEnt lawS (rel4 t u) C := by
  have h := condEnt_W_antitone hp C
  have h0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  constructor
  · have := h hθ (Set.right_mem_Icc.mpr zero_le_one) hθ.2
    have h1 : lawW t u 1 = lawQ t u := mix_one _ _
    simp only [h1] at this
    exact (condEnt_Q_ge_E hp C).trans this
  · have := h (Set.left_mem_Icc.mpr zero_le_one) hθ hθ.1
    have h1 : lawW t u 0 = lawS := mix_zero _ _
    simp only [h1] at this
    exact this

end Interp
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
