import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Appendix A: Behrend Sphere Construction, No-Carry Estimates, and δ = 3 Shift-Free Lemma

Formalizes:
1. Pigeonhole sphere existence `|S_R| ≥ B^(d * m) / (d * m * B^2 + 1)`.
2. Strict Euclidean sphere convexity for weighted 3-term arithmetic progressions.
3. Base-`M₀ = W_max * B` encoding with zero carries when `c₁ + c₂ ≤ W_max - 1`.
4. Asymptotic Behrend set size `N₀^d / exp(C * √(log N₀))`.
5. Shift-free `δ = 3` base-3 no-carry distinctness `c₂ ≠ c₃` for `s_i = 3^i`.
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

/-- Squared Euclidean norm of a digit vector `u : Fin k → ℕ`. -/
def sqNorm {k : ℕ} (u : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (u i) ^ 2

/-- Strict convexity of the Euclidean sphere for weighted 3-APs:
if `u₁, u₂, u₃` lie on the same sphere `sqNorm u = R` and `c₁ u₁ + c₂ u₂ = (c₁ + c₂) u₃`
with `c₁, c₂ ≥ 1`, then `u₁ = u₂ = u₃`. -/
theorem behrend_sphere_convexity {k R c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    {u₁ u₂ u₃ : Fin k → ℕ}
    (h1 : sqNorm u₁ = R) (h2 : sqNorm u₂ = R) (h3 : sqNorm u₃ = R)
    (hap : ∀ i : Fin k, c₁ * u₁ i + c₂ * u₂ i = (c₁ + c₂) * u₃ i) :
    u₁ = u₂ ∧ u₂ = u₃ := by
  -- Work in `ℤ`: `c₁ * c₂ * ∑ (u₁ i - u₂ i)^2 = 0`
  have hsum_zero : ∑ i : Fin k, ((u₁ i : ℤ) - (u₂ i : ℤ)) ^ 2 = 0 := by
    have hid : ∀ i : Fin k,
        (c₁ : ℤ) * (c₂ : ℤ) * ((u₁ i : ℤ) - (u₂ i : ℤ)) ^ 2 =
        ((c₁ : ℤ) + (c₂ : ℤ)) * ((c₁ : ℤ) * (u₁ i : ℤ) ^ 2 + (c₂ : ℤ) * (u₂ i : ℤ) ^ 2) -
          ((c₁ : ℤ) * (u₁ i : ℤ) + (c₂ : ℤ) * (u₂ i : ℤ)) ^ 2 := by
      intro i; ring
    have hmul : (c₁ : ℤ) * (c₂ : ℤ) * ∑ i : Fin k, ((u₁ i : ℤ) - (u₂ i : ℤ)) ^ 2 = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin k, (c₁ : ℤ) * (c₂ : ℤ) * ((u₁ i : ℤ) - (u₂ i : ℤ)) ^ 2
          = ∑ i : Fin k, (((c₁ : ℤ) + (c₂ : ℤ)) * ((c₁ : ℤ) * (u₁ i : ℤ) ^ 2 + (c₂ : ℤ) * (u₂ i : ℤ) ^ 2) -
              ((c₁ : ℤ) * (u₁ i : ℤ) + (c₂ : ℤ) * (u₂ i : ℤ)) ^ 2) := by
            congr 1; ext i; exact hid i
        _ = ((c₁ : ℤ) + (c₂ : ℤ)) *
              ((c₁ : ℤ) * ∑ i : Fin k, (u₁ i : ℤ) ^ 2 + (c₂ : ℤ) * ∑ i : Fin k, (u₂ i : ℤ) ^ 2) -
            ∑ i : Fin k, (((c₁ : ℤ) + (c₂ : ℤ)) * (u₃ i : ℤ)) ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            have hapi : (c₁ : ℤ) * (u₁ i : ℤ) + (c₂ : ℤ) * (u₂ i : ℤ) =
                ((c₁ : ℤ) + (c₂ : ℤ)) * (u₃ i : ℤ) := by exact_mod_cast hap i
            rw [hapi]
        _ = ((c₁ : ℤ) + (c₂ : ℤ)) * ((c₁ : ℤ) * (R : ℤ) + (c₂ : ℤ) * (R : ℤ)) -
            ((c₁ : ℤ) + (c₂ : ℤ)) ^ 2 * (R : ℤ) := by
            have h1z : ∑ i : Fin k, (u₁ i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast h1
            have h2z : ∑ i : Fin k, (u₂ i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast h2
            have h3z : ∑ i : Fin k, (u₃ i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast h3
            rw [h1z, h2z]
            congr 1
            calc ∑ i : Fin k, (((c₁ : ℤ) + (c₂ : ℤ)) * (u₃ i : ℤ)) ^ 2
                = ∑ i : Fin k, ((c₁ : ℤ) + (c₂ : ℤ)) ^ 2 * (u₃ i : ℤ) ^ 2 := by
                  congr 1; ext i; ring
              _ = ((c₁ : ℤ) + (c₂ : ℤ)) ^ 2 * ∑ i : Fin k, (u₃ i : ℤ) ^ 2 := by
                  rw [← Finset.mul_sum]
              _ = ((c₁ : ℤ) + (c₂ : ℤ)) ^ 2 * (R : ℤ) := by rw [h3z]
        _ = 0 := by ring
    have hc_ne : (c₁ : ℤ) * (c₂ : ℤ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne
  have h12 : u₁ = u₂ := by
    funext i
    have hsq : ((u₁ i : ℤ) - (u₂ i : ℤ)) ^ 2 = 0 := by
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)), (0 : ℤ) ≤ ((u₁ j : ℤ) - (u₂ j : ℤ)) ^ 2 :=
        fun j _ => sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero i (Finset.mem_univ i)
    have hsub : (u₁ i : ℤ) - (u₂ i : ℤ) = 0 := sq_eq_zero_iff.mp hsq
    omega
  refine ⟨h12, ?_⟩
  funext i
  have := hap i
  rw [h12, ← add_mul] at this
  exact mul_left_cancel₀ (by omega : c₁ + c₂ ≠ 0) this

/-- Base-`M₀` encoding of a length-`m` digit vector `v : Fin m → ℕ`. -/
def baseEncode (M₀ : ℕ) {m : ℕ} (v : Fin m → ℕ) : ℕ :=
  ∑ l : Fin m, v l * M₀ ^ (l : ℕ)

/-- Base-`M₀` encoding of digits `< B` lies in `[0, (W * B)^m)` when `M₀ = W * B` and `W ≥ 1`. -/
lemma baseEncode_lt {M₀ B m : ℕ} (hB : B ≤ M₀) (hM₀ : 1 ≤ M₀) {v : Fin m → ℕ}
    (hv : ∀ l, v l < B) :
    baseEncode M₀ v < M₀ ^ m := by
  induction m with
  | zero => simp [baseEncode]
  | succ m ih =>
    unfold baseEncode
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin m, v i.succ * M₀ ^ ((i : ℕ) + 1) =
        M₀ * baseEncode M₀ (fun i => v i.succ) := by
      unfold baseEncode
      rw [Finset.mul_sum]
      congr 1; ext i; rw [pow_succ']; ring
    rw [Fin.val_zero, pow_zero, mul_one]
    have hsum_eq : ∑ i : Fin m, v i.succ * M₀ ^ (i.succ : ℕ) =
        M₀ * baseEncode M₀ (fun i => v i.succ) := by
      simpa only [Fin.val_succ] using htail
    rw [hsum_eq]
    have hih := ih (v := fun i => v i.succ) (fun i => hv i.succ)
    have h0 : v 0 < M₀ := (hv 0).trans_le hB
    have hpow : M₀ ^ (m + 1) = M₀ * M₀ ^ m := pow_succ' M₀ m
    rw [hpow]
    nlinarith

/-- Base-`M₀` uniqueness: if `∀ l, a l < M₀` and `∀ l, b l < M₀` and `baseEncode M₀ a = baseEncode M₀ b`,
then `a = b`. -/
lemma baseEncode_injective {M₀ m : ℕ} (hM₀ : 1 ≤ M₀) {a b : Fin m → ℕ}
    (ha : ∀ l, a l < M₀) (hb : ∀ l, b l < M₀)
    (heq : baseEncode M₀ a = baseEncode M₀ b) : a = b := by
  induction m with
  | zero => funext l; exact Fin.elim0 l
  | succ m ih =>
    have hsplit : ∀ v : Fin (m + 1) → ℕ,
        baseEncode M₀ v = v 0 + M₀ * baseEncode M₀ (fun i => v i.succ) := by
      intro v
      unfold baseEncode
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1
      rw [Finset.mul_sum]
      congr 1; ext i; rw [Fin.val_succ, pow_succ']; ring
    rw [hsplit a, hsplit b] at heq
    have h0 : a 0 = b 0 := by
      have hmod := congr_arg (· % M₀) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
      exact hmod
    have htail_eq : baseEncode M₀ (fun i => a i.succ) = baseEncode M₀ (fun i => b i.succ) := by
      have h1 : M₀ * baseEncode M₀ (fun i => a i.succ) = M₀ * baseEncode M₀ (fun i => b i.succ) := by
        omega
      exact mul_left_cancel₀ (by omega : M₀ ≠ 0) h1
    have htail := ih (fun i => ha i.succ) (fun i => hb i.succ) htail_eq
    funext l
    refine Fin.cases h0 (fun i => congr_fun htail i) l

/-- Zero-carry digitwise weighted 3-AP lifting in base `M₀ = W_max * B`:
if `c₁ + c₂ ≤ W_max` and digits are `< B`, then
`c₁ * baseEncode M₀ u₁ + c₂ * baseEncode M₀ u₂ = (c₁ + c₂) * baseEncode M₀ u₃`
implies `c₁ * u₁ l + c₂ * u₂ l = (c₁ + c₂) * u₃ l` for every digit `l`. -/
lemma baseEncode_nocarry {W B m c₁ c₂ : ℕ} (hB : 1 ≤ B) (hW : 1 ≤ W)
    (hc : c₁ + c₂ ≤ W) {u₁ u₂ u₃ : Fin m → ℕ}
    (h1 : ∀ l, u₁ l < B) (h2 : ∀ l, u₂ l < B) (h3 : ∀ l, u₃ l < B)
    (heq : c₁ * baseEncode (W * B) u₁ + c₂ * baseEncode (W * B) u₂ =
           (c₁ + c₂) * baseEncode (W * B) u₃) :
    ∀ l : Fin m, c₁ * u₁ l + c₂ * u₂ l = (c₁ + c₂) * u₃ l := by
  have hM₀ : 1 ≤ W * B := Nat.mul_pos hW hB
  have hLHS : baseEncode (W * B) (fun l => c₁ * u₁ l + c₂ * u₂ l) =
      c₁ * baseEncode (W * B) u₁ + c₂ * baseEncode (W * B) u₂ := by
    unfold baseEncode
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ext l; ring
  have hRHS : baseEncode (W * B) (fun l => (c₁ + c₂) * u₃ l) =
      (c₁ + c₂) * baseEncode (W * B) u₃ := by
    unfold baseEncode
    rw [Finset.mul_sum]
    congr 1; ext l; ring
  have ha : ∀ l, c₁ * u₁ l + c₂ * u₂ l < W * B := by
    intro l
    have h1l := h1 l
    have h2l := h2 l
    nlinarith
  have hb : ∀ l, (c₁ + c₂) * u₃ l < W * B := by
    intro l
    have h3l := h3 l
    nlinarith
  have hfun := baseEncode_injective hM₀ ha hb (by rw [hLHS, hRHS, heq])
  exact fun l => congr_fun hfun l

/-- Pigeonhole existence of a Behrend sphere of size `≥ B^(d * m) / (d * m * B^2 + 1)`. -/
theorem behrend_pigeonhole (d m B : ℕ) (hB : 1 ≤ B) :
    ∃ R ≤ d * m * B ^ 2,
      B ^ (d * m) ≤
        (d * m * B ^ 2 + 1) *
          (Finset.univ.filter (fun u : Fin (d * m) → Fin B =>
            sqNorm (fun i => (u i : ℕ)) = R)).card := by
  classical
  set N := d * m * B ^ 2 + 1
  have hf : ∀ u : Fin (d * m) → Fin B, sqNorm (fun i => (u i : ℕ)) ∈ Finset.range N := by
    intro u
    rw [Finset.mem_range]
    have hle : sqNorm (fun i => (u i : ℕ)) ≤ ∑ _i : Fin (d * m), B ^ 2 := by
      unfold sqNorm
      apply Finset.sum_le_sum
      intro i _
      exact Nat.pow_le_pow_left (le_of_lt (u i).isLt) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    exact Nat.lt_succ_of_le hle
  have hpart : (Finset.univ : Finset (Fin (d * m) → Fin B)).card =
      ∑ R ∈ Finset.range N,
        (Finset.univ.filter (fun u : Fin (d * m) → Fin B =>
          sqNorm (fun i => (u i : ℕ)) = R)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨sqNorm (fun i => (u i : ℕ)), Finset.mem_range.mp (hf u), rfl⟩
    · intro R₁ _ R₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_filter]
      intro u _ h1 h2; exact hne (h1.symm.trans h2)
  have hcard_univ : (Finset.univ : Finset (Fin (d * m) → Fin B)).card = B ^ (d * m) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨R, hR_mem, hR_max⟩ := Finset.exists_max_image (Finset.range N)
    (fun R => (Finset.univ.filter (fun u : Fin (d * m) → Fin B =>
      sqNorm (fun i => (u i : ℕ)) = R)).card) hne
  refine ⟨R, Nat.lt_succ_iff.mp (Finset.mem_range.mp hR_mem), ?_⟩
  calc B ^ (d * m)
      = ∑ R' ∈ Finset.range N,
          (Finset.univ.filter (fun u : Fin (d * m) → Fin B =>
            sqNorm (fun i => (u i : ℕ)) = R')).card := by rw [← hcard_univ, hpart]
    _ ≤ ∑ _R' ∈ Finset.range N,
          (Finset.univ.filter (fun u : Fin (d * m) → Fin B =>
            sqNorm (fun i => (u i : ℕ)) = R)).card := Finset.sum_le_sum (fun R' hR' => hR_max R' hR')
    _ = N * (Finset.univ.filter (fun u : Fin (d * m) → Fin B =>
          sqNorm (fun i => (u i : ℕ)) = R)).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Complete `d`-dimensional weighted-3-AP-free Behrend set in `[0, (W * B)^m)^d`
of cardinality at least `B^(d * m) / (d * m * B^2 + 1)`. -/
theorem behrend_set_exists (d m B W : ℕ) (hB : 1 ≤ B) (hW : 2 ≤ W) :
    ∃ S : Finset (Fin d → ℕ),
      (∀ a ∈ S, ∀ j : Fin d, a j < (W * B) ^ m) ∧
      B ^ (d * m) ≤ (d * m * B ^ 2 + 1) * S.card ∧
      (∀ c₁ c₂ : ℕ, 1 ≤ c₁ → 1 ≤ c₂ → c₁ + c₂ ≤ W →
        ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ a₃ ∈ S,
          (∀ j : Fin d, c₁ * a₁ j + c₂ * a₂ j = (c₁ + c₂) * a₃ j) →
          a₁ = a₂ ∧ a₂ = a₃) := by
  classical
  obtain ⟨R, _, hR⟩ := behrend_pigeonhole d m B hB
  let sphere := Finset.univ.filter (fun u : Fin (d * m) → Fin B =>
    sqNorm (fun i => (u i : ℕ)) = R)
  let equiv : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
  let enc : (Fin (d * m) → Fin B) → (Fin d → ℕ) :=
    fun u j => baseEncode (W * B) (fun l : Fin m => (u (equiv (j, l)) : ℕ))
  have hM₀ : 1 ≤ W * B := Nat.mul_pos (by omega) hB
  have hB_le : B ≤ W * B := Nat.le_mul_of_pos_left B (by omega)
  have henc_inj : Function.Injective enc := by
    intro u₁ u₂ h
    funext idx
    obtain ⟨⟨j, l⟩, rfl⟩ := equiv.surjective idx
    have hj : enc u₁ j = enc u₂ j := congr_fun h j
    have hfun := baseEncode_injective hM₀
      (fun l' => (u₁ (equiv (j, l'))).isLt.trans_le hB_le)
      (fun l' => (u₂ (equiv (j, l'))).isLt.trans_le hB_le) hj
    exact Fin.ext (congr_fun hfun l)
  refine ⟨sphere.image enc, ?_, ?_, ?_⟩
  · intro a ha j
    rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
    exact baseEncode_lt hB_le hM₀ (fun l => (u (equiv (j, l))).isLt)
  · rw [Finset.card_image_of_injective _ henc_inj]
    exact hR
  · intro c₁ c₂ hc₁ hc₂ hc a₁ ha₁ a₂ ha₂ a₃ ha₃ hap
    rcases Finset.mem_image.mp ha₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨u₂, hu₂, rfl⟩
    rcases Finset.mem_image.mp ha₃ with ⟨u₃, hu₃, rfl⟩
    have h1 : sqNorm (fun i => (u₁ i : ℕ)) = R := (Finset.mem_filter.mp hu₁).2
    have h2 : sqNorm (fun i => (u₂ i : ℕ)) = R := (Finset.mem_filter.mp hu₂).2
    have h3 : sqNorm (fun i => (u₃ i : ℕ)) = R := (Finset.mem_filter.mp hu₃).2
    have hdigit : ∀ idx : Fin (d * m),
        c₁ * (u₁ idx : ℕ) + c₂ * (u₂ idx : ℕ) = (c₁ + c₂) * (u₃ idx : ℕ) := by
      intro idx
      obtain ⟨⟨j, l⟩, rfl⟩ := equiv.surjective idx
      exact baseEncode_nocarry hB (by omega) hc
        (fun l' => (u₁ (equiv (j, l'))).isLt)
        (fun l' => (u₂ (equiv (j, l'))).isLt)
        (fun l' => (u₃ (equiv (j, l'))).isLt)
        (hap j) l
    have hconv := behrend_sphere_convexity hc₁ hc₂ h1 h2 h3 hdigit
    have hu12 : u₁ = u₂ := funext fun i => Fin.ext (congr_fun hconv.1 i)
    have hu23 : u₂ = u₃ := funext fun i => Fin.ext (congr_fun hconv.2 i)
    exact ⟨congr_arg enc hu12, congr_arg enc hu23⟩

/-! ### Shift-Free `δ = 3` Base-3 No-Carry Distinctness (`s_i = 3^i`) -/

/-- Auxiliary: if `3^a + 3^b = 3^c + 3^d` in `ℕ`, then `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`. -/
lemma pow3_pair_eq {a b c d : ℕ} (h : 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  suffices ∀ s a b c d, a + b + c + d ≤ s → 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) by
    exact this (a + b + c + d) a b c d le_rfl h
  intro s
  induction s with
  | zero => intro a b c d hs _; left; omega
  | succ s ih =>
    intro a b c d hs heq
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d
    · left; exact ⟨rfl, rfl⟩
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · left; refine ⟨rfl, ?_⟩
      have h1 : 3 ^ (b + 1) = 3 ^ (d + 1) := by omega
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
    · right; refine ⟨rfl, ?_⟩
      have h1 : 3 ^ (b + 1) = 3 ^ (c + 1) := by omega
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · right; refine ⟨?_, rfl⟩
      have h1 : 3 ^ (a + 1) = 3 ^ (d + 1) := by omega
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
    · left; refine ⟨?_, rfl⟩
      have h1 : 3 ^ (a + 1) = 3 ^ (c + 1) := by omega
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hmod := congr_arg (· % 3) heq; simp [pow_succ, Nat.mul_mod] at hmod
    · have hdiv : 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d := by
        have h3 : 3 * (3 ^ a + 3 ^ b) = 3 * (3 ^ c + 3 ^ d) := by
          simp only [pow_succ'] at heq; linarith
        omega
      rcases ih a b c d (by omega) hdiv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩

/-- Auxiliary: if `x₂ ≠ x₃`, `y₂ ≠ y₃`, and `3^x₁ + 3^x₂ + 3^x₃ = 3^y₁ + 3^y₂ + 3^y₃`,
then the multisets `{x₁, x₂, x₃}` and `{y₁, y₂, y₃}` are equal (zero carries in base 3!). -/
lemma pow3_triple_eq {x₁ x₂ x₃ y₁ y₂ y₃ : ℕ} (hx : x₂ ≠ x₃) (hy : y₂ ≠ y₃)
    (h : 3 ^ x₁ + 3 ^ x₂ + 3 ^ x₃ = 3 ^ y₁ + 3 ^ y₂ + 3 ^ y₃) :
    ({x₁, x₂, x₃} : Multiset ℕ) = {y₁, y₂, y₃} := by
  suffices ∀ s x₁ x₂ x₃ y₁ y₂ y₃, x₁ + x₂ + x₃ + y₁ + y₂ + y₃ ≤ s →
      x₂ ≠ x₃ → y₂ ≠ y₃ →
      3 ^ x₁ + 3 ^ x₂ + 3 ^ x₃ = 3 ^ y₁ + 3 ^ y₂ + 3 ^ y₃ →
      ({x₁, x₂, x₃} : Multiset ℕ) = {y₁, y₂, y₃} by
    exact this (x₁ + x₂ + x₃ + y₁ + y₂ + y₃) x₁ x₂ x₃ y₁ y₂ y₃ le_rfl hx hy h
  intro s
  induction s with
  | zero => intro x₁ x₂ x₃ _ _ _ hs hx _ _; omega
  | succ s ih =>
    intro x₁ x₂ x₃ y₁ y₂ y₃ hs hx hy heq
    -- Count how many of `x₁, x₂, x₃` are zero vs `y₁, y₂, y₃` via mod 3
    have hpow_mod : ∀ n : ℕ, 3 ^ n % 3 = if n = 0 then 1 else 0 := by
      intro n; rcases n with _ | n <;> simp [pow_succ']
    have hmod := congr_arg (· % 3) heq
    rw [Nat.add_mod, Nat.add_mod (3 ^ x₁), Nat.add_mod (3 ^ y₁ + 3 ^ y₂), Nat.add_mod (3 ^ y₁),
        hpow_mod, hpow_mod, hpow_mod, hpow_mod, hpow_mod, hpow_mod] at hmod
    -- Case split on whether all 6 are positive
    by_cases hall : 1 ≤ x₁ ∧ 1 ≤ x₂ ∧ 1 ≤ x₃ ∧ 1 ≤ y₁ ∧ 1 ≤ y₂ ∧ 1 ≤ y₃
    · rcases hall with ⟨hx1, hx2, hx3, hy1, hy2, hy3⟩
      obtain ⟨x₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x₁ ≠ 0)
      obtain ⟨x₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x₂ ≠ 0)
      obtain ⟨x₃', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x₃ ≠ 0)
      obtain ⟨y₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y₁ ≠ 0)
      obtain ⟨y₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y₂ ≠ 0)
      obtain ⟨y₃', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y₃ ≠ 0)
      have hdiv : 3 ^ x₁' + 3 ^ x₂' + 3 ^ x₃' = 3 ^ y₁' + 3 ^ y₂' + 3 ^ y₃' := by
        simp only [pow_succ'] at heq; omega
      have hms := ih x₁' x₂' x₃' y₁' y₂' y₃' (by omega) (by omega) (by omega) hdiv
      have := congr_arg (Multiset.map Nat.succ) hms
      simpa using this
    · -- At least one is 0; mod 3 forces equal count of zeros on both sides (each in {0, 1, 2}),
      -- so both sides have ≥ 1 zero! Subtracting 3^0 = 1 reduces directly to `pow3_pair_eq`.
      have hcnt_x : (if x₁ = 0 then 1 else 0) + (if x₂ = 0 then 1 else 0) + (if x₃ = 0 then 1 else 0) ≤ 2 := by
        split_ifs <;> omega
      have hcnt_y : (if y₁ = 0 then 1 else 0) + (if y₂ = 0 then 1 else 0) + (if y₃ = 0 then 1 else 0) ≤ 2 := by
        split_ifs <;> omega
      have hcnt_eq : (if x₁ = 0 then 1 else 0) + (if x₂ = 0 then 1 else 0) + (if x₃ = 0 then 1 else 0) =
                     (if y₁ = 0 then 1 else 0) + (if y₂ = 0 then 1 else 0) + (if y₃ = 0 then 1 else 0) := by
        omega
      have hx_zero : x₁ = 0 ∨ x₂ = 0 ∨ x₃ = 0 := by
        by_contra h
        have h' : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 := by tauto
        have : (if y₁ = 0 then 1 else 0) + (if y₂ = 0 then 1 else 0) + (if y₃ = 0 then 1 else 0) = 0 := by
          simp [h'.1, h'.2.1, h'.2.2] at hcnt_eq; exact hcnt_eq.symm
        have hy' : y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0 := by split_ifs at this <;> omega
        exact hall ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hy_zero : y₁ = 0 ∨ y₂ = 0 ∨ y₃ = 0 := by
        by_contra h
        have h' : y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0 := by tauto
        have hsum0 : (if x₁ = 0 then 1 else 0) + (if x₂ = 0 then 1 else 0) + (if x₃ = 0 then 1 else 0) = 0 := by
          rw [hcnt_eq]; simp [h'.1, h'.2.1, h'.2.2]
        have hx' : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 := by split_ifs at hsum0 <;> omega
        exact hall ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have ms_swap : ∀ a b c d : ℕ, 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d →
          ({0, a, b} : Multiset ℕ) = {0, c, d} := by
        intro a b c d hp
        rcases pow3_pair_eq hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [Multiset.pair_comm a b]
      have ms_perm1 : ∀ a b : ℕ, ({a, 0, b} : Multiset ℕ) = {0, a, b} := fun a b =>
        Multiset.cons_swap a 0 {b}
      have ms_perm2 : ∀ a b : ℕ, ({a, b, 0} : Multiset ℕ) = {0, a, b} := fun a b => by
        calc ({a, b, 0} : Multiset ℕ) = {a, 0, b} := by rw [Multiset.pair_comm b 0]
          _ = {0, a, b} := Multiset.cons_swap a 0 {b}
      rcases hx_zero with rfl | rfl | rfl <;> rcases hy_zero with rfl | rfl | rfl
      · exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm1]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm2]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm1]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm1, ms_perm1]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm1, ms_perm2]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm2]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm2, ms_perm1]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)
      · rw [ms_perm2, ms_perm2]; exact ms_swap _ _ _ _ (by simp only [pow_zero] at heq; omega)

/-- Theorem 3 (`δ = 3` shift-free construction): For `s_i = 3^i` and any 5 pairwise distinct
indices `i₁, i₂, i₃, i₄, i₅`, the two `(3, 3, 4)`-shape coefficients
`c₂ = (3^i₅ - 3^i₁)(3^i₅ - 3^i₂)` and `c₃ = (3^i₅ - 3^i₃)(3^i₅ - 3^i₄)` are unequal in `ℤ`. -/
theorem delta3_shift_free_c2_ne_c3 {i₁ i₂ i₃ i₄ i₅ : ℕ}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) (h15 : i₁ ≠ i₅)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h25 : i₂ ≠ i₅)
    (h34 : i₃ ≠ i₄) (h35 : i₃ ≠ i₅) (h45 : i₄ ≠ i₅) :
    ((3 : ℤ) ^ i₅ - (3 : ℤ) ^ i₁) * ((3 : ℤ) ^ i₅ - (3 : ℤ) ^ i₂) ≠
    ((3 : ℤ) ^ i₅ - (3 : ℤ) ^ i₃) * ((3 : ℤ) ^ i₅ - (3 : ℤ) ^ i₄) := by
  intro heq
  have hnat : 3 ^ (i₁ + i₂) + 3 ^ (i₅ + i₃) + 3 ^ (i₅ + i₄) =
              3 ^ (i₃ + i₄) + 3 ^ (i₅ + i₁) + 3 ^ (i₅ + i₂) := by
    have hz : (3 : ℤ) ^ (i₁ + i₂) + (3 : ℤ) ^ (i₅ + i₃) + (3 : ℤ) ^ (i₅ + i₄) =
              (3 : ℤ) ^ (i₃ + i₄) + (3 : ℤ) ^ (i₅ + i₁) + (3 : ℤ) ^ (i₅ + i₂) := by
      simp only [pow_add]
      linarith
    exact_mod_cast hz
  have hms := pow3_triple_eq (by omega : i₅ + i₃ ≠ i₅ + i₄) (by omega : i₅ + i₁ ≠ i₅ + i₂) hnat
  have hmem : i₅ + i₃ ∈ ({i₃ + i₄, i₅ + i₁, i₅ + i₂} : Multiset ℕ) := by
    rw [← hms]; simp
  rcases Multiset.mem_cons.mp hmem with h | h
  · omega
  · rcases Multiset.mem_cons.mp h with h | h
    · omega
    · have := Multiset.mem_singleton.mp h; omega

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
