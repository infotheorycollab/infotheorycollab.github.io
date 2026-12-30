import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Binary linear codes over labelled reliability channels

The finite observation model behind Theorem 2 (flag rigidity). A codeword
`X` of a binary linear code `C ⊆ 𝔽₂^ℓ` is drawn uniformly. Coordinate `k`
reveals a label `a ∈ K`, drawn from a law `ν` independently of everything
else, and a bit that equals `X_k` with probability `(1 + r a)/2`, where
`r a ∈ [0, 1]` is the reliability of label `a`. An observation is a word
`ω : Fin ℓ → K × 𝔽₂`.

Erasing a set `E` of coordinates sets their reliability to `0`. Posterior
averages are ratios of finite sums over the code, and the *extrinsic mean*
`ext i ω = E[(-1)^{X_i} | Y_{-i}]` is the posterior mean of the sign of
`X_i` with coordinate `i` erased.

This file gives the definitions and the basic identities: normalization,
marginalization of a coordinate that a function does not read, and
translation by codewords.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace CodeModel

open Classical

variable {ℓ : ℕ} {K : Type} [Fintype K]

set_option linter.unusedSectionVars false

/-- Words of length `ℓ` over `𝔽₂`. -/
abbrev Word (ℓ : ℕ) := Fin ℓ → ZMod 2

/-- Observation words: a label and a received bit at each coordinate. -/
abbrev Obs (ℓ : ℕ) (K : Type) := Fin ℓ → K × ZMod 2

/-- The sign of a bit, `0 ↦ 1` and `1 ↦ -1`. -/
def sgn (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h : b.val = 0 ∨ b.val = 1 := by have := b.val_lt; omega
  exact h.imp ((ZMod.val_eq_zero b).mp) (fun h => ZMod.val_injective 2 (h.trans (by decide)))

theorem zmod2_sum (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

theorem zmod2_add_self (b : ZMod 2) : b + b = 0 := by
  rcases zmod2_cases b with rfl | rfl <;> decide

theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

theorem sgn_one : sgn 1 = -1 := by simp [sgn]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, show (1 : ZMod 2) + 1 = 0 by decide]

theorem sgn_sq (b : ZMod 2) : sgn b ^ 2 = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [sgn]

theorem sgn_mul_self (b : ZMod 2) : sgn b * sgn b = 1 := by
  rw [← sq, sgn_sq]

theorem abs_sgn (b : ZMod 2) : |sgn b| = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [sgn]

theorem sgn_add_one (b : ZMod 2) : sgn (b + 1) = -sgn b := by
  rw [sgn_add, sgn_one, mul_neg_one]

/-- The probability that a BSC with reliability `ρ` flips by `b`:
`(1 + ρ (-1)^b)/2`. -/
noncomputable def bsw (ρ : ℝ) (b : ZMod 2) : ℝ := (1 + ρ * sgn b) / 2

theorem bsw_nonneg {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (b : ZMod 2) : 0 ≤ bsw ρ b := by
  unfold bsw
  rcases zmod2_cases b with rfl | rfl <;> simp [sgn] <;> linarith

theorem bsw_add_one (ρ : ℝ) (b : ZMod 2) : bsw ρ b + bsw ρ (b + 1) = 1 := by
  unfold bsw
  rw [sgn_add_one]
  ring

theorem bsw_sum (ρ : ℝ) (b : ZMod 2) : ∑ s : ZMod 2, bsw ρ (s + b) = 1 := by
  rw [zmod2_sum, zero_add]
  rcases zmod2_cases b with rfl | rfl
  · rw [add_zero]; exact bsw_add_one ρ 0
  · exact bsw_add_one ρ 1

theorem bsw_zero_rel (b : ZMod 2) : bsw 0 b = 1 / 2 := by simp [bsw]

theorem bsw_ge {ρ u : ℝ} (hρ : ρ ≤ u) (h₀ : 0 ≤ ρ) (b : ZMod 2) : (1 - u) / 2 ≤ bsw ρ b := by
  unfold bsw
  rcases zmod2_cases b with rfl | rfl <;> simp [sgn] <;> linarith

theorem bsw_le_one {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (b : ZMod 2) : bsw ρ b ≤ 1 := by
  unfold bsw
  rcases zmod2_cases b with rfl | rfl <;> simp [sgn] <;> linarith

/-! ### Reliabilities, likelihoods and posteriors -/

/-- Reliability of coordinate `k`: `0` when `k` is erased. -/
def rel (r : K → ℝ) (E : Finset (Fin ℓ)) (ω : Obs ℓ K) (k : Fin ℓ) : ℝ :=
  if k ∈ E then 0 else r (ω k).1

/-- Likelihood of the received bits given the codeword `x` (labels excluded). -/
noncomputable def lik (r : K → ℝ) (E : Finset (Fin ℓ)) (ω : Obs ℓ K) (x : Word ℓ) : ℝ :=
  ∏ k, bsw (rel r E ω k) ((ω k).2 + x k)

/-- Unnormalized total posterior mass over the code. -/
noncomputable def mass (r : K → ℝ) (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ))
    (ω : Obs ℓ K) : ℝ :=
  ∑ c : C, lik r E ω c

/-- Posterior average of `φ` over the code. -/
noncomputable def post (r : K → ℝ) (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ))
    (ω : Obs ℓ K) (φ : Word ℓ → ℝ) : ℝ :=
  (∑ c : C, φ c * lik r E ω c) / mass r E C ω

/-- The extrinsic mean `E[(-1)^{X_i} | Y_{-i}]`. -/
noncomputable def ext (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ)
    (ω : Obs ℓ K) : ℝ :=
  post r {i} C ω (fun c => sgn (c i))

/-- Label weight of an observation word. -/
noncomputable def lw (ν : K → ℝ) (ω : Obs ℓ K) : ℝ := ∏ k, ν (ω k).1

/-- Expectation of a function of the observation under the joint law. -/
noncomputable def expect (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ))
    (F : Obs ℓ K → ℝ) : ℝ :=
  ∑ ω, lw ν ω * (mass r ∅ C ω / Fintype.card C) * F ω

/-- Admissible reliabilities. -/
def RelOK (r : K → ℝ) : Prop := ∀ a, 0 ≤ r a ∧ r a ≤ 1

/-- A probability vector on the labels. -/
def LawOK (ν : K → ℝ) : Prop := (∀ a, 0 ≤ ν a) ∧ ∑ a, ν a = 1

variable {r : K → ℝ} {ν : K → ℝ}

theorem rel_nonneg (hr : RelOK r) (E : Finset (Fin ℓ)) (ω : Obs ℓ K) (k : Fin ℓ) :
    0 ≤ rel r E ω k := by
  unfold rel; split_ifs
  · exact le_rfl
  · exact (hr _).1

theorem rel_le_one (hr : RelOK r) (E : Finset (Fin ℓ)) (ω : Obs ℓ K) (k : Fin ℓ) :
    rel r E ω k ≤ 1 := by
  unfold rel; split_ifs
  · exact zero_le_one
  · exact (hr _).2

theorem lik_nonneg (hr : RelOK r) (E : Finset (Fin ℓ)) (ω : Obs ℓ K) (x : Word ℓ) :
    0 ≤ lik r E ω x :=
  Finset.prod_nonneg fun k _ => bsw_nonneg (rel_nonneg hr E ω k) (rel_le_one hr E ω k) _

theorem mass_nonneg (hr : RelOK r) (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ))
    (ω : Obs ℓ K) : 0 ≤ mass r E C ω :=
  Finset.sum_nonneg fun c _ => lik_nonneg hr E ω c

theorem lw_nonneg (hν : LawOK ν) (ω : Obs ℓ K) : 0 ≤ lw ν ω :=
  Finset.prod_nonneg fun k _ => hν.1 _

theorem card_code_pos (C : Submodule (ZMod 2) (Word ℓ)) : (0 : ℝ) < Fintype.card C := by
  exact_mod_cast Fintype.card_pos

/-- The posterior identity `Σ_c φ(c) lik(c) = mass · post φ`, valid also when the
mass vanishes. -/
theorem sum_mul_lik_eq (hr : RelOK r) (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ))
    (ω : Obs ℓ K) (φ : Word ℓ → ℝ) :
    ∑ c : C, φ c * lik r E ω c = mass r E C ω * post r E C ω φ := by
  by_cases h : mass r E C ω = 0
  · have hz : ∀ c : C, lik r E ω c = 0 := by
      unfold mass at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun (c : C) _ => lik_nonneg hr E ω (c : Word ℓ)).1 h
      exact fun c => this c (Finset.mem_univ c)
    simp [h, hz]
  · unfold post; field_simp

theorem abs_post_le (hr : RelOK r) (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ))
    (ω : Obs ℓ K) {φ : Word ℓ → ℝ} (hφ : ∀ x, |φ x| ≤ 1) : |post r E C ω φ| ≤ 1 := by
  unfold post
  rw [abs_div, abs_of_nonneg (mass_nonneg hr E C ω)]
  refine div_le_one_of_le₀ ?_ (mass_nonneg hr E C ω)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul, abs_of_nonneg (lik_nonneg hr E ω c)]
  exact mul_le_of_le_one_left (lik_nonneg hr E ω c) (hφ c)

theorem abs_ext_le (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ)
    (ω : Obs ℓ K) : |ext r C i ω| ≤ 1 :=
  abs_post_le hr _ C ω fun x => (abs_sgn (x i)).le

theorem ext_sq_le_one (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ)
    (ω : Obs ℓ K) : ext r C i ω ^ 2 ≤ 1 := by
  have h := abs_ext_le hr C i ω
  nlinarith [abs_nonneg (ext r C i ω), sq_abs (ext r C i ω)]

/-! ### Splitting off one coordinate -/

section Split

variable {O : Type} [Fintype O] [DecidableEq O]

/-- Summing over all words equals summing over a slice `ω i = o₀` and then
over the value at `i`. -/
theorem sum_update_split (i : Fin ℓ) (o₀ : O) (Ψ : (Fin ℓ → O) → ℝ) :
    ∑ ω, Ψ ω = ∑ ω, if ω i = o₀ then ∑ o, Ψ (Function.update ω i o) else 0 := by
  let e := Equiv.funSplitAt i O
  have hupd (ω : Fin ℓ → O) (o : O) : Function.update ω i o = e.symm (o, (e ω).2) := by
    rw [Equiv.eq_symm_apply]
    refine Prod.ext ?_ ?_
    · simp [e]
    · funext j; simp [e, Function.update_of_ne j.2]
  have hR : (∑ ω, if ω i = o₀ then ∑ o, Ψ (Function.update ω i o) else 0) =
      ∑ g : {j // j ≠ i} → O, ∑ o, Ψ (e.symm (o, g)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single o₀]
    · refine Finset.sum_congr rfl fun g _ => ?_
      have h1 : (e.symm (o₀, g)) i = o₀ := by simp [e]
      rw [if_pos h1]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hupd, Equiv.apply_symm_apply]
    · intro o' _ ho'
      refine Finset.sum_eq_zero fun g _ => ?_
      have h1 : (e.symm (o', g)) i = o' := by simp [e]
      rw [if_neg (by rw [h1]; exact ho')]
    · simp
  rw [hR, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

end Split

theorem update_self_eq {O : Type} (ω : Fin ℓ → O) (i : Fin ℓ) : Function.update ω i (ω i) = ω :=
  Function.update_eq_self i ω

/-- The factor of a likelihood at all coordinates except `i`. -/
noncomputable def likRest (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ) (ω : Obs ℓ K)
    (x : Word ℓ) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, bsw (rel r E ω k) ((ω k).2 + x k)

theorem lik_eq_mul_rest (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ) (ω : Obs ℓ K)
    (x : Word ℓ) :
    lik r E ω x = bsw (rel r E ω i) ((ω i).2 + x i) * likRest r E i ω x := by
  unfold lik likRest
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

theorem likRest_update (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ) (ω : Obs ℓ K)
    (o : K × ZMod 2) (x : Word ℓ) :
    likRest r E i (Function.update ω i o) x = likRest r E i ω x := by
  unfold likRest
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' : k ≠ i := Finset.ne_of_mem_erase hk
  simp [rel, Function.update_of_ne hk']

theorem likRest_insert (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ) (ω : Obs ℓ K)
    (x : Word ℓ) : likRest r (insert i E) i ω x = likRest r E i ω x := by
  unfold likRest
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' : k ≠ i := Finset.ne_of_mem_erase hk
  simp [rel, Finset.mem_insert, hk']

theorem rel_update_self (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ) (ω : Obs ℓ K)
    (o : K × ZMod 2) : rel r E (Function.update ω i o) i = if i ∈ E then 0 else r o.1 := by
  simp [rel]

theorem rel_insert_self (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ) (ω : Obs ℓ K) :
    rel r (insert i E) ω i = 0 := by
  simp [rel]

/-- The label weight factors at coordinate `i`. -/
noncomputable def lwRest (ν : K → ℝ) (i : Fin ℓ) (ω : Obs ℓ K) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, ν (ω k).1

theorem lw_eq_mul_rest (ν : K → ℝ) (i : Fin ℓ) (ω : Obs ℓ K) :
    lw ν ω = ν (ω i).1 * lwRest ν i ω := by
  unfold lw lwRest
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

theorem lwRest_update (ν : K → ℝ) (i : Fin ℓ) (ω : Obs ℓ K) (o : K × ZMod 2) :
    lwRest ν i (Function.update ω i o) = lwRest ν i ω := by
  unfold lwRest
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- A function that does not read coordinate `i`. -/
def Blind (i : Fin ℓ) (F : Obs ℓ K → ℝ) : Prop :=
  ∀ ω o, F (Function.update ω i o) = F ω

theorem sum_label_bsw (hν : LawOK ν) (ρ : K → ℝ) (b : ZMod 2) :
    ∑ o : K × ZMod 2, ν o.1 * bsw (ρ o.1) (o.2 + b) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, bsw_sum, mul_one, hν.2]

/-- Summing out coordinate `i` of a weight `ν(a) · bsw` leaves the rest. -/
theorem sum_update_weight (hν : LawOK ν) (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ)
    (ω : Obs ℓ K) (x : Word ℓ) (G : ℝ) :
    ∑ o, lw ν (Function.update ω i o) * lik r E (Function.update ω i o) x * G =
      lwRest ν i ω * likRest r E i ω x * G := by
  have h (o : K × ZMod 2) :
      lw ν (Function.update ω i o) * lik r E (Function.update ω i o) x * G =
        (ν o.1 * bsw (if i ∈ E then 0 else r o.1) (o.2 + x i)) *
          (lwRest ν i ω * likRest r E i ω x * G) := by
    rw [lw_eq_mul_rest ν i, lik_eq_mul_rest r E i, lwRest_update, likRest_update,
      rel_update_self]
    simp only [Function.update_self]
    ring
  simp_rw [h, ← Finset.sum_mul]
  rw [sum_label_bsw hν (fun a => if i ∈ E then 0 else r a) (x i), one_mul]

/-- **Marginalization.** A function that does not read coordinate `i` has the
same average whether coordinate `i` is observed or erased. -/
theorem sum_lik_blind (hν : LawOK ν) (r : K → ℝ) (E : Finset (Fin ℓ)) (i : Fin ℓ)
    (x : Word ℓ) {F : Obs ℓ K → ℝ} (hF : Blind i F) :
    ∑ ω, lw ν ω * lik r E ω x * F ω = ∑ ω, lw ν ω * lik r (insert i E) ω x * F ω := by
  obtain ⟨o₀⟩ : Nonempty (K × ZMod 2) := by
    by_cases hK : Nonempty K
    · obtain ⟨a⟩ := hK; exact ⟨(a, 0)⟩
    · exfalso
      have := hν.2
      rw [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hK), Finset.sum_empty] at this
      exact zero_ne_one this
  rw [sum_update_split i o₀ (fun ω => lw ν ω * lik r E ω x * F ω),
    sum_update_split i o₀ (fun ω => lw ν ω * lik r (insert i E) ω x * F ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω i = o₀
  · rw [ite_cond_eq_true _ _ (eq_true h), ite_cond_eq_true _ _ (eq_true h)]
    have e1 (E' : Finset (Fin ℓ)) : ∀ o, lw ν (Function.update ω i o) *
        lik r E' (Function.update ω i o) x * F (Function.update ω i o) =
          lw ν (Function.update ω i o) * lik r E' (Function.update ω i o) x * F ω :=
      fun o => by rw [hF ω o]
    rw [Finset.sum_congr rfl fun o _ => e1 E o, Finset.sum_congr rfl fun o _ => e1 (insert i E) o,
      sum_update_weight hν r E i ω x, sum_update_weight hν r (insert i E) i ω x, likRest_insert]
  · rw [ite_cond_eq_false _ _ (eq_false h), ite_cond_eq_false _ _ (eq_false h)]

theorem sum_prod_fun {O : Type} [Fintype O] (g : Fin ℓ → O → ℝ) :
    ∑ ω : Fin ℓ → O, ∏ k, g k (ω k) = ∏ k, ∑ o, g k o :=
  (Fintype.prod_sum g).symm

/-- Normalization of the observation law for a fixed codeword. -/
theorem sum_lw_lik (hν : LawOK ν) (r : K → ℝ) (E : Finset (Fin ℓ)) (x : Word ℓ) :
    ∑ ω : Obs ℓ K, lw ν ω * lik r E ω x = 1 := by
  have h (ω : Obs ℓ K) : lw ν ω * lik r E ω x = ∏ k, (fun k (o : K × ZMod 2) =>
      ν o.1 * bsw (if k ∈ E then 0 else r o.1) (o.2 + x k)) k (ω k) := by
    unfold lw lik
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [rel]
  rw [Finset.sum_congr rfl fun ω _ => h ω]
  exact (sum_prod_fun (fun k (o : K × ZMod 2) =>
    ν o.1 * bsw (if k ∈ E then 0 else r o.1) (o.2 + x k))).trans
    (Finset.prod_eq_one fun k _ => sum_label_bsw hν (fun a => if k ∈ E then 0 else r a) (x k))

theorem word_add_self (x : Word ℓ) : x + x = 0 := funext fun k => zmod2_add_self (x k)

/-! ### Translation by codewords -/

/-- Shift every received bit by the corresponding bit of `x`. -/
def shift (x : Word ℓ) (ω : Obs ℓ K) : Obs ℓ K := fun k => ((ω k).1, (ω k).2 + x k)

theorem shift_shift (x : Word ℓ) (ω : Obs ℓ K) : shift x (shift x ω) = ω := by
  funext k
  simp only [shift, add_assoc, zmod2_add_self, add_zero]

/-- `shift x` as a permutation of observation words. -/
def shiftEquiv (x : Word ℓ) : Obs ℓ K ≃ Obs ℓ K :=
  ⟨shift x, shift x, shift_shift x, shift_shift x⟩

theorem lik_shift (r : K → ℝ) (E : Finset (Fin ℓ)) (x : Word ℓ) (ω : Obs ℓ K) (c : Word ℓ) :
    lik r E (shift x ω) c = lik r E ω (c + x) := by
  unfold lik
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [rel, shift, Pi.add_apply]
  congr 1
  ring

theorem lw_shift (ν : K → ℝ) (x : Word ℓ) (ω : Obs ℓ K) : lw ν (shift x ω) = lw ν ω := rfl

/-- Translation by a codeword permutes the code. -/
noncomputable def codeShift (C : Submodule (ZMod 2) (Word ℓ)) {x : Word ℓ} (hx : x ∈ C) :
    C ≃ C :=
  Equiv.addRight (⟨x, hx⟩ : C)

theorem sum_code_shift (C : Submodule (ZMod 2) (Word ℓ)) {x : Word ℓ} (hx : x ∈ C)
    (g : Word ℓ → ℝ) : ∑ c : C, g ((c : Word ℓ) + x) = ∑ c : C, g c := by
  exact Equiv.sum_comp (codeShift C hx) (fun c : C => g c)

theorem mass_shift (r : K → ℝ) (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ))
    {x : Word ℓ} (hx : x ∈ C) (ω : Obs ℓ K) : mass r E C (shift x ω) = mass r E C ω := by
  unfold mass
  simp_rw [lik_shift]
  exact sum_code_shift C hx (lik r E ω)

theorem post_shift (r : K → ℝ) (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ))
    {x : Word ℓ} (hx : x ∈ C) (ω : Obs ℓ K) (φ : Word ℓ → ℝ) :
    post r E C (shift x ω) φ = post r E C ω (fun c => φ (c + x)) := by
  unfold post
  rw [mass_shift r E C hx]
  congr 1
  simp_rw [lik_shift]
  rw [← sum_code_shift C hx (fun c => φ (c + x) * lik r E ω c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [add_assoc, word_add_self, add_zero]

theorem ext_shift (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) {x : Word ℓ} (hx : x ∈ C)
    (i : Fin ℓ) (ω : Obs ℓ K) : ext r C i (shift x ω) = sgn (x i) * ext r C i ω := by
  unfold ext
  rw [post_shift r _ C hx]
  unfold post
  simp only [Pi.add_apply, sgn_add]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The conditional expectation given the codeword: the law of the
observation when `x` is sent. -/
noncomputable def expectAt (ν r : K → ℝ) (x : Word ℓ) (F : Obs ℓ K → ℝ) : ℝ :=
  ∑ ω, lw ν ω * lik r ∅ ω x * F ω

theorem expect_eq_avg (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (F : Obs ℓ K → ℝ) :
    expect ν r C F = (∑ c : C, expectAt ν r c F) / Fintype.card C := by
  unfold expect expectAt mass
  conv_rhs => rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Sending `x` is sending `0` and shifting the observation. -/
theorem expectAt_eq_zero_shift (ν r : K → ℝ) (x : Word ℓ) (F : Obs ℓ K → ℝ) :
    expectAt ν r x F = expectAt ν r 0 (fun ω => F (shift x ω)) := by
  unfold expectAt
  rw [← (shiftEquiv x).sum_comp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  change lw ν (shift x ω) * lik r ∅ (shift x ω) x * F (shift x ω) = _
  rw [lw_shift, lik_shift, word_add_self]

end CodeModel
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
