import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Interp
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.LocalPair

/-!
# Two-coordinate slices of the code posterior (Lemma 6)

Fix coordinates `i ≠ j`. With both erased, the code posterior of
`(X_i, X_j)` given the other outputs is described by four moments
`Z, X_i, X_j, X_ij` (`mZ, mI, mJ, mIJ`); every quantity of Lemma 6 is an
explicit function of them and of the outputs at `i` and `j`:

* `expect_pair`: expectations sliced at `i` and `j`;
* `charge_upper`: `E[(m_i - α_ij)²] ≤ u²/(1-u) · T_ij`;
* `charge_lower`: `ν(a₀) c (1-t) t²/4 · T_ij ≤ E[m_j² (1 - m_j²)]` when label
  `a₀` has reliability `t`;
* `deriv_term_abs`: the `θ`-derivative of `E[m_i²]` through coordinate `j`
  is at most `u²/(1-u) · T_ij` in absolute value,

where `T_ij = E[Z k²]` is the expected squared local covariance and
`α_ij = E[X_i | Y_{-i,-j}]`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace PairSlice

open CodeModel Interp LocalPair Classical

variable {ℓ : ℕ} {K : Type} [Fintype K]

set_option linter.unusedSectionVars false

/-- Coordinates other than `i` and `j`. -/
def rest2 (i j : Fin ℓ) : Finset (Fin ℓ) := (Finset.univ.erase i).erase j

theorem mem_rest2 {i j k : Fin ℓ} : k ∈ rest2 i j ↔ k ≠ j ∧ k ≠ i := by
  simp [rest2]

theorem prod_split2 {i j : Fin ℓ} (hij : i ≠ j) (f : Fin ℓ → ℝ) :
    ∏ k, f k = f i * f j * ∏ k ∈ rest2 i j, f k := by
  unfold rest2
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  ring

/-- The likelihood factor off `{i, j}`. -/
noncomputable def lik2 (r : K → ℝ) (i j : Fin ℓ) (ω : Obs ℓ K) (x : Word ℓ) : ℝ :=
  ∏ k ∈ rest2 i j, bsw (rel r ∅ ω k) ((ω k).2 + x k)

/-- The label weight off `{i, j}`. -/
noncomputable def lw2 (ν : K → ℝ) (i j : Fin ℓ) (ω : Obs ℓ K) : ℝ :=
  ∏ k ∈ rest2 i j, ν (ω k).1

/-- Replace the outputs at `i` and `j`. -/
def upd2 (ω : Obs ℓ K) (i j : Fin ℓ) (oi oj : K × ZMod 2) : Obs ℓ K :=
  Function.update (Function.update ω i oi) j oj

variable {i j : Fin ℓ}

theorem upd2_i (hij : i ≠ j) (ω : Obs ℓ K) (oi oj : K × ZMod 2) : upd2 ω i j oi oj i = oi := by
  simp [upd2, Function.update_of_ne hij]

theorem upd2_j (ω : Obs ℓ K) (oi oj : K × ZMod 2) : upd2 ω i j oi oj j = oj := by
  simp [upd2]

theorem upd2_k {k : Fin ℓ} (hk : k ∈ rest2 i j) (ω : Obs ℓ K) (oi oj : K × ZMod 2) :
    upd2 ω i j oi oj k = ω k := by
  rw [mem_rest2] at hk
  simp [upd2, Function.update_of_ne hk.1, Function.update_of_ne hk.2]

theorem lik2_upd2 (r : K → ℝ) (ω : Obs ℓ K) (oi oj : K × ZMod 2) (x : Word ℓ) :
    lik2 r i j (upd2 ω i j oi oj) x = lik2 r i j ω x := by
  unfold lik2
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [rel, upd2_k hk]

theorem lik2_nonneg {r : K → ℝ} (hr : RelOK r) (ω : Obs ℓ K) (x : Word ℓ) :
    0 ≤ lik2 r i j ω x :=
  Finset.prod_nonneg fun k _ => bsw_nonneg (rel_nonneg hr ∅ ω k) (rel_le_one hr ∅ ω k) _

theorem lik_upd2 (hij : i ≠ j) (r : K → ℝ) (E : Finset (Fin ℓ))
    (hE : ∀ k ∈ E, k = i ∨ k = j) (ω : Obs ℓ K) (oi oj : K × ZMod 2) (x : Word ℓ) :
    lik r E (upd2 ω i j oi oj) x =
      bsw (if i ∈ E then 0 else r oi.1) (oi.2 + x i) *
        bsw (if j ∈ E then 0 else r oj.1) (oj.2 + x j) * lik2 r i j ω x := by
  unfold lik
  rw [prod_split2 hij]
  simp only [rel, upd2_i hij, upd2_j]
  congr 1
  unfold lik2
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' := mem_rest2.mp hk
  have hkE : k ∉ E := fun h => (hE k h).elim hk'.2 hk'.1
  simp [rel, hkE, upd2_k hk]

theorem lw_upd2 (hij : i ≠ j) (ν : K → ℝ) (ω : Obs ℓ K) (oi oj : K × ZMod 2) :
    lw ν (upd2 ω i j oi oj) = ν oi.1 * ν oj.1 * lw2 ν i j ω := by
  unfold lw
  rw [prod_split2 hij, upd2_i hij, upd2_j]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [upd2_k hk]

theorem lwRest_upd2 (hij : i ≠ j) (ν : K → ℝ) (ω : Obs ℓ K) (oi oj : K × ZMod 2) :
    lwRest ν j (upd2 ω i j oi oj) = ν oi.1 * lw2 ν i j ω := by
  unfold lwRest lw2
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) _
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), upd2_i hij]
  congr 1
  have : (Finset.univ.erase j).erase i = rest2 i j := by
    ext k; simp [rest2, mem_rest2]; tauto
  rw [this]
  exact Finset.prod_congr rfl fun k hk => by rw [upd2_k hk]

/-! ### The four local moments -/

/-- Local moments of the posterior with `i` and `j` erased (unnormalized). -/
noncomputable def mom (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ)
    (φ : ZMod 2 → ZMod 2 → ℝ) (ω : Obs ℓ K) : ℝ :=
  ∑ c : C, φ ((c : Word ℓ) i) ((c : Word ℓ) j) * lik2 r i j ω c

noncomputable abbrev mZ (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ) :=
  mom r C i j (fun _ _ => 1)
noncomputable abbrev mI (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ) :=
  mom r C i j (fun a _ => sgn a)
noncomputable abbrev mJ (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ) :=
  mom r C i j (fun _ b => sgn b)
noncomputable abbrev mIJ (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ) :=
  mom r C i j (fun a b => sgn a * sgn b)

theorem bsw_expand (ρ : ℝ) (s b : ZMod 2) : bsw ρ (s + b) = (1 + ρ * sgn s * sgn b) / 2 := by
  unfold bsw; rw [sgn_add]; ring

variable {r : K → ℝ} {ν : K → ℝ}

theorem mom_cells (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K)
    (σ₁ σ₂ : ℝ) (h₁ : |σ₁| ≤ 1) (h₂ : |σ₂| ≤ 1) :
    0 ≤ mZ r C i j ω + σ₁ * mI r C i j ω + σ₂ * mJ r C i j ω +
      σ₁ * σ₂ * mIJ r C i j ω := by
  have e : mZ r C i j ω + σ₁ * mI r C i j ω + σ₂ * mJ r C i j ω + σ₁ * σ₂ * mIJ r C i j ω =
      ∑ c : C, (1 + σ₁ * sgn ((c : Word ℓ) i)) * (1 + σ₂ * sgn ((c : Word ℓ) j)) *
        lik2 r i j ω c := by
    simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e]
  refine Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg ?_ ?_) (lik2_nonneg hr ω c)
  · have := abs_sgn ((c : Word ℓ) i)
    have h := abs_mul σ₁ (sgn ((c : Word ℓ) i))
    rw [this, mul_one] at h
    linarith [neg_abs_le (σ₁ * sgn ((c : Word ℓ) i))]
  · have := abs_sgn ((c : Word ℓ) j)
    have h := abs_mul σ₂ (sgn ((c : Word ℓ) j))
    rw [this, mul_one] at h
    linarith [neg_abs_le (σ₂ * sgn ((c : Word ℓ) j))]

theorem mom_upd2 (C : Submodule (ZMod 2) (Word ℓ)) (φ : ZMod 2 → ZMod 2 → ℝ) (ω : Obs ℓ K)
    (oi oj : K × ZMod 2) : mom r C i j φ (upd2 ω i j oi oj) = mom r C i j φ ω := by
  unfold mom; simp_rw [lik2_upd2]

/-- Signed reliabilities of the outputs at `i` and `j`. -/
noncomputable def sr (r : K → ℝ) (o : K × ZMod 2) : ℝ := r o.1 * sgn o.2

/-- The pair weight: `mass` at `upd2 ω i j oi oj`. -/
noncomputable def pw (Z XI XJ XIJ A B : ℝ) : ℝ := (Z + A * XI + B * XJ + A * B * XIJ) / 4

theorem mass_upd2 (hij : i ≠ j) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K)
    (oi oj : K × ZMod 2) :
    mass r ∅ C (upd2 ω i j oi oj) =
      pw (mZ r C i j ω) (mI r C i j ω) (mJ r C i j ω) (mIJ r C i j ω) (sr r oi) (sr r oj) := by
  unfold mass
  simp_rw [lik_upd2 hij r ∅ (by simp) ω oi oj]
  simp only [Finset.notMem_empty, if_false, bsw_expand]
  unfold pw sr
  simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem ratio_quarter (x y : ℝ) : (1 / 4 * x) / (1 / 4 * y) = x / y :=
  mul_div_mul_left x y (by norm_num)

theorem likI_upd2 (hij : i ≠ j) (ω : Obs ℓ K) (oi oj : K × ZMod 2) (x : Word ℓ) :
    lik r {i} (upd2 ω i j oi oj) x = 1 / 4 * ((1 + sr r oj * sgn (x j)) * lik2 r i j ω x) := by
  rw [lik_upd2 hij r {i} (by simp) ω oi oj x]
  simp only [Finset.mem_singleton, if_true, Ne.symm hij, if_false, bsw_expand, sr]
  ring

theorem likJ_upd2 (hij : i ≠ j) (ω : Obs ℓ K) (oi oj : K × ZMod 2) (x : Word ℓ) :
    lik r {j} (upd2 ω i j oi oj) x = 1 / 4 * ((1 + sr r oi * sgn (x i)) * lik2 r i j ω x) := by
  rw [lik_upd2 hij r {j} (by simp) ω oi oj x]
  simp only [Finset.mem_singleton, if_true, hij, if_false, bsw_expand, sr]
  ring

theorem ext_i_upd2 (hij : i ≠ j) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K)
    (oi oj : K × ZMod 2) :
    ext r C i (upd2 ω i j oi oj) =
      (mI r C i j ω + sr r oj * mIJ r C i j ω) / (mZ r C i j ω + sr r oj * mJ r C i j ω) := by
  unfold ext post mass
  simp_rw [likI_upd2 hij]
  have hn : ∑ c : C, sgn ((c : Word ℓ) i) * (1 / 4 * ((1 + sr r oj * sgn ((c : Word ℓ) j)) *
      lik2 r i j ω c)) = 1 / 4 * (mI r C i j ω + sr r oj * mIJ r C i j ω) := by
    simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hd : ∑ c : C, 1 / 4 * ((1 + sr r oj * sgn ((c : Word ℓ) j)) * lik2 r i j ω c) =
      1 / 4 * (mZ r C i j ω + sr r oj * mJ r C i j ω) := by
    simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hn, hd, ratio_quarter]

theorem ext_j_upd2 (hij : i ≠ j) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K)
    (oi oj : K × ZMod 2) :
    ext r C j (upd2 ω i j oi oj) =
      (mJ r C i j ω + sr r oi * mIJ r C i j ω) / (mZ r C i j ω + sr r oi * mI r C i j ω) := by
  unfold ext post mass
  simp_rw [likJ_upd2 hij]
  have hn : ∑ c : C, sgn ((c : Word ℓ) j) * (1 / 4 * ((1 + sr r oi * sgn ((c : Word ℓ) i)) *
      lik2 r i j ω c)) = 1 / 4 * (mJ r C i j ω + sr r oi * mIJ r C i j ω) := by
    simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hd : ∑ c : C, 1 / 4 * ((1 + sr r oi * sgn ((c : Word ℓ) i)) * lik2 r i j ω c) =
      1 / 4 * (mZ r C i j ω + sr r oi * mI r C i j ω) := by
    simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hn, hd, ratio_quarter]

/-- `α_ij = E[(-1)^{X_i} | Y_{-i,-j}]`. -/
noncomputable def alpha2 (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ)
    (ω : Obs ℓ K) : ℝ :=
  post r {i, j} C ω (fun c => sgn (c i))

theorem alpha2_eq (hij : i ≠ j) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    alpha2 r C i j ω = mI r C i j ω / mZ r C i j ω := by
  have hE : ∀ k ∈ ({i, j} : Finset (Fin ℓ)), k = i ∨ k = j := by simp
  have key : ∀ x, lik r {i, j} ω x = 1 / 4 * lik2 r i j ω x := by
    intro x
    have h := lik_upd2 hij r {i, j} hE ω (ω i) (ω j) x
    have hω : upd2 ω i j (ω i) (ω j) = ω := by
      unfold upd2; simp
    rw [hω] at h
    rw [h]
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true, bsw_zero_rel]
    ring
  unfold alpha2 post mass
  simp_rw [key]
  have hn : ∑ c : C, sgn ((c : Word ℓ) i) * (1 / 4 * lik2 r i j ω c) = 1 / 4 * mI r C i j ω := by
    simp only [mom, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  have hd : ∑ c : C, 1 / 4 * lik2 r i j ω c = 1 / 4 * mZ r C i j ω := by
    simp only [mom, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hn, hd, ratio_quarter]

theorem alpha2_upd2 (hij : i ≠ j) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K)
    (oi oj : K × ZMod 2) : alpha2 r C i j (upd2 ω i j oi oj) = alpha2 r C i j ω := by
  rw [alpha2_eq hij, alpha2_eq hij]
  unfold mI mZ
  rw [mom_upd2, mom_upd2]

theorem alpha2_blind_j (C : Submodule (ZMod 2) (Word ℓ)) : Blind j (alpha2 r C i j) := by
  intro ω o
  have h := lik_update_erased r (show j ∈ ({i, j} : Finset (Fin ℓ)) by simp) ω o
  unfold alpha2 post mass
  simp_rw [h]

theorem alpha2_blind_i (C : Submodule (ZMod 2) (Word ℓ)) : Blind i (alpha2 r C i j) := by
  intro ω o
  have h := lik_update_erased r (show i ∈ ({i, j} : Finset (Fin ℓ)) by simp) ω o
  unfold alpha2 post mass
  simp_rw [h]

/-! ### Slicing at two coordinates -/

theorem sum_pair_split (hij : i ≠ j) (o₀ : K × ZMod 2) (Ψ : Obs ℓ K → ℝ) :
    ∑ ω, Ψ ω = ∑ ω, if ω i = o₀ ∧ ω j = o₀ then
      ∑ oi, ∑ oj, Ψ (upd2 ω i j oi oj) else 0 := by
  rw [sum_update_split j o₀ Ψ,
    sum_update_split i o₀ (fun ω => if ω j = o₀ then ∑ o, Ψ (Function.update ω j o) else 0)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hi : ω i = o₀
  · by_cases hj : ω j = o₀
    · rw [if_pos hi, if_pos ⟨hi, hj⟩]
      refine Finset.sum_congr rfl fun oi _ => ?_
      rw [Function.update_of_ne hij.symm, if_pos hj]
      rfl
    · rw [if_pos hi, if_neg (fun h => hj h.2)]
      refine Finset.sum_eq_zero fun oi _ => ?_
      rw [Function.update_of_ne hij.symm, if_neg hj]
  · rw [if_neg hi, if_neg (fun h => hi h.1)]

/-- **Expectations sliced at `i` and `j`.** -/
theorem expect_pair (hij : i ≠ j) (C : Submodule (ZMod 2) (Word ℓ)) (o₀ : K × ZMod 2)
    (F : Obs ℓ K → ℝ) :
    expect ν r C F = ∑ ω, if ω i = o₀ ∧ ω j = o₀ then
      lw2 ν i j ω / Fintype.card C * ∑ oi, ∑ oj, ν oi.1 * ν oj.1 *
        pw (mZ r C i j ω) (mI r C i j ω) (mJ r C i j ω) (mIJ r C i j ω) (sr r oi) (sr r oj) *
          F (upd2 ω i j oi oj) else 0 := by
  unfold expect
  rw [sum_pair_split hij o₀]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun oi _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun oj _ => ?_
    rw [lw_upd2 hij, mass_upd2 hij]
    ring
  · rfl

/-- Summing the pair weight over the output at `i`. -/
theorem sum_pw_i (hν : ∑ a, ν a = 1) (Z XI XJ XIJ : ℝ) (oj : K × ZMod 2) :
    ∑ oi : K × ZMod 2, ν oi.1 * pw Z XI XJ XIJ (sr r oi) (sr r oj) =
      (Z + sr r oj * XJ) / 2 := by
  rw [Fintype.sum_prod_type]
  have h (a : K) : ∑ s : ZMod 2, ν (a, s).1 * pw Z XI XJ XIJ (sr r (a, s)) (sr r oj) =
      ν a * ((Z + sr r oj * XJ) / 2) := by
    rw [zmod2_sum]; simp only [pw, sr, sgn_zero, sgn_one]; ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, hν, one_mul]

theorem sum_pw_j (hν : ∑ a, ν a = 1) (Z XI XJ XIJ : ℝ) (oi : K × ZMod 2) :
    ∑ oj : K × ZMod 2, ν oj.1 * pw Z XI XJ XIJ (sr r oi) (sr r oj) =
      (Z + sr r oi * XI) / 2 := by
  rw [Fintype.sum_prod_type]
  have h (a : K) : ∑ s : ZMod 2, ν (a, s).1 * pw Z XI XJ XIJ (sr r oi) (sr r (a, s)) =
      ν a * ((Z + sr r oi * XI) / 2) := by
    rw [zmod2_sum]; simp only [pw, sr, sgn_zero, sgn_one]; ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, hν, one_mul]

/-- A double sum whose summand reads only the output at `j`. -/
theorem inner_blind_i (w : K → ℝ) (hν : ∑ a, ν a = 1) (Z XI XJ XIJ : ℝ)
    (φ : K × ZMod 2 → ℝ) :
    ∑ oi : K × ZMod 2, ∑ oj : K × ZMod 2, ν oi.1 * w oj.1 * pw Z XI XJ XIJ (sr r oi) (sr r oj) *
      φ oj = ∑ oj : K × ZMod 2, w oj.1 * ((Z + sr r oj * XJ) / 2) * φ oj := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun oj _ => ?_
  rw [← sum_pw_i (r := r) hν Z XI XJ XIJ oj, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun oi _ => by ring

theorem inner_blind_j (hν : ∑ a, ν a = 1) (Z XI XJ XIJ : ℝ) (φ : K × ZMod 2 → ℝ) :
    ∑ oi : K × ZMod 2, ∑ oj : K × ZMod 2, ν oi.1 * ν oj.1 * pw Z XI XJ XIJ (sr r oi) (sr r oj) *
      φ oi = ∑ oi : K × ZMod 2, ν oi.1 * ((Z + sr r oi * XI) / 2) * φ oi := by
  refine Finset.sum_congr rfl fun oi _ => ?_
  rw [← sum_pw_j (r := r) hν Z XI XJ XIJ oi, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun oj _ => by ring

/-! ### Normalized local quantities -/

/-- `Z k²`: the local squared covariance, unnormalized by one factor `Z`. -/
noncomputable def covSq (Z XI XJ XIJ : ℝ) : ℝ := Z * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2

theorem covSq_nonneg {Z XI XJ XIJ : ℝ} (hZ : 0 ≤ Z) : 0 ≤ covSq Z XI XJ XIJ :=
  mul_nonneg hZ (sq_nonneg _)

theorem cells_of_mom {Z XI XJ XIJ : ℝ} (hZ : 0 < Z)
    (h : ∀ σ₁ σ₂ : ℝ, |σ₁| ≤ 1 → |σ₂| ≤ 1 → 0 ≤ Z + σ₁ * XI + σ₂ * XJ + σ₁ * σ₂ * XIJ) :
    Cells (XI / Z) (XJ / Z) (XIJ / Z) := by
  have hc (σ₁ σ₂ : ℝ) (h₁ : |σ₁| ≤ 1) (h₂ : |σ₂| ≤ 1) :
      0 ≤ 1 + σ₁ * (XI / Z) + σ₂ * (XJ / Z) + σ₁ * σ₂ * (XIJ / Z) := by
    have := div_nonneg (h σ₁ σ₂ h₁ h₂) hZ.le
    have e : (Z + σ₁ * XI + σ₂ * XJ + σ₁ * σ₂ * XIJ) / Z =
        1 + σ₁ * (XI / Z) + σ₂ * (XJ / Z) + σ₁ * σ₂ * (XIJ / Z) := by field_simp
    rwa [e] at this
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h2 : |(-1 : ℝ)| ≤ 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hc 1 1 h1 h1
  · have := hc 1 (-1) h1 h2; linarith
  · have := hc (-1) 1 h2 h1; linarith
  · have := hc (-1) (-1) h2 h2; linarith

/-- Two-sign sum of the variance created at `i`, in normalized form. -/
theorem two_sign_var {Z : ℝ} (hZ : 0 < Z) (α β E ρ : ℝ) :
    ∑ s : ZMod 2, (Z + ρ * sgn s * (β * Z)) / 2 *
      ((α * Z + ρ * sgn s * (E * Z)) / (Z + ρ * sgn s * (β * Z)) - α * Z / Z) ^ 2 =
        Z * varAt α β E ρ := by
  rw [zmod2_sum]
  simp only [sgn_zero, sgn_one]
  have hz := hZ.ne'
  have e1 : (α * Z + ρ * 1 * (E * Z)) / (Z + ρ * 1 * (β * Z)) = (α + ρ * E) / (1 + ρ * β) := by
    rw [show α * Z + ρ * 1 * (E * Z) = Z * (α + ρ * E) by ring,
      show Z + ρ * 1 * (β * Z) = Z * (1 + ρ * β) by ring, mul_div_mul_left _ _ hz]
  have e2 : (α * Z + ρ * -1 * (E * Z)) / (Z + ρ * -1 * (β * Z)) = (α - ρ * E) / (1 - ρ * β) := by
    rw [show α * Z + ρ * -1 * (E * Z) = Z * (α - ρ * E) by ring,
      show Z + ρ * -1 * (β * Z) = Z * (1 - ρ * β) by ring, mul_div_mul_left _ _ hz]
  rw [e1, e2, mul_div_cancel_right₀ α hz]
  unfold varAt
  ring

/-- Two-sign sum of the softness of `j`, in normalized form. -/
theorem two_sign_soft {Z : ℝ} (hZ : 0 < Z) (α β E t : ℝ) :
    ∑ s : ZMod 2, (Z + t * sgn s * (α * Z)) / 2 *
      g ((β * Z + t * sgn s * (E * Z)) / (Z + t * sgn s * (α * Z))) =
        Z * ((1 + t * α) / 2 * g ((β + t * E) / (1 + t * α)) +
          (1 - t * α) / 2 * g ((β - t * E) / (1 - t * α))) := by
  rw [zmod2_sum]
  simp only [sgn_zero, sgn_one]
  have hz := hZ.ne'
  have e1 : (β * Z + t * 1 * (E * Z)) / (Z + t * 1 * (α * Z)) = (β + t * E) / (1 + t * α) := by
    rw [show β * Z + t * 1 * (E * Z) = Z * (β + t * E) by ring,
      show Z + t * 1 * (α * Z) = Z * (1 + t * α) by ring, mul_div_mul_left _ _ hz]
  have e2 : (β * Z + t * -1 * (E * Z)) / (Z + t * -1 * (α * Z)) = (β - t * E) / (1 - t * α) := by
    rw [show β * Z + t * -1 * (E * Z) = Z * (β - t * E) by ring,
      show Z + t * -1 * (α * Z) = Z * (1 - t * α) by ring, mul_div_mul_left _ _ hz]
  rw [e1, e2]
  ring

/-- Two-sign sum of the second moment at `i`, in normalized form. -/
theorem two_sign_second {Z : ℝ} (hZ : 0 < Z) (α β E ρ : ℝ) (hc : Cells α β E)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ s : ZMod 2, (Z + ρ * sgn s * (β * Z)) / 2 *
      ((α * Z + ρ * sgn s * (E * Z)) / (Z + ρ * sgn s * (β * Z))) ^ 2 =
        Z * (α ^ 2 + varAt α β E ρ) := by
  rw [zmod2_sum]
  simp only [sgn_zero, sgn_one]
  have hz := hZ.ne'
  have e1 : (α * Z + ρ * 1 * (E * Z)) / (Z + ρ * 1 * (β * Z)) = (α + ρ * E) / (1 + ρ * β) := by
    rw [show α * Z + ρ * 1 * (E * Z) = Z * (α + ρ * E) by ring,
      show Z + ρ * 1 * (β * Z) = Z * (1 + ρ * β) by ring, mul_div_mul_left _ _ hz]
  have e2 : (α * Z + ρ * -1 * (E * Z)) / (Z + ρ * -1 * (β * Z)) = (α - ρ * E) / (1 - ρ * β) := by
    rw [show α * Z + ρ * -1 * (E * Z) = Z * (α - ρ * E) by ring,
      show Z + ρ * -1 * (β * Z) = Z * (1 - ρ * β) by ring, mul_div_mul_left _ _ hz]
  rw [e1, e2, ← local_second_moment hc hρ0 hρ1]
  ring

/-- Moments as multiples of `Z`. -/
theorem mom_eq_mul {Z X : ℝ} (hZ : 0 < Z) : X = X / Z * Z := (div_mul_cancel₀ X hZ.ne').symm

end PairSlice
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
