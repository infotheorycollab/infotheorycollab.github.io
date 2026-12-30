import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Fano
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixBounds

/-!
# The depth-`k` SC converse (Proposition 1(2))

Under standard tie-breaking, every information index of a code whose block
error is at most `ε` carries a synthetic channel of entropy at most `h₂(ε)`.
Entropy conservation below each depth-`k` node then bounds the number of
information indices in its subtree, and letting `ε → 0` gives
`R_G(F) ≤ 1 - ℓ^{-k} Σ_v H(W_v^{(v)})` for every choice of channels `W_v ∈ F`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

section Tree

variable {S I : Type*} [Fintype I]

/-- Exact iterate of a conservation identity along all paths. -/
theorem descend_sum_eq_of_child_sum (child : S → I → S) (f : S → ℝ) (a : ℝ)
    (h : ∀ s, ∑ i, f (child s i) = a * f s) (m : ℕ) (s : S) :
    (∑ i : Fin m → I, f (descend child m s i)) = a ^ m * f s := by
  induction m generalizing s with
  | zero => simp [descend]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => I)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, descend, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ih, ← Finset.mul_sum, h, pow_succ]
    ring

/-- Peeling the last step of a path. -/
theorem descend_snoc (child : S → I → S) (M : ℕ) (s : S) (i : Fin (M + 1) → I) :
    descend child (M + 1) s i = child (descend child M s (Fin.init i)) (i (Fin.last M)) := by
  induction M generalizing s with
  | zero => rfl
  | succ M ih =>
    change descend child (M + 1) (child s (i 0)) (fun j => i j.succ) = _
    rw [ih]
    change _ = child (descend child M (child s (Fin.init i 0)) (fun j => Fin.init i j.succ)) _
    rfl

/-- The depth-`k` prefix of a path of length `k + n`. -/
def pathPrefix {k n : ℕ} (i : Fin (k + n) → I) : Fin k → I := fun j => i (Fin.castAdd n j)

/-- The last `n` steps of a path of length `k + n`. -/
def pathSuffix {k n : ℕ} (i : Fin (k + n) → I) : Fin n → I := fun j => i (Fin.natAdd k j)

theorem descend_split (child : S → I → S) (k n : ℕ) (s : S) (i : Fin (k + n) → I) :
    descend child (k + n) s i =
      descend child n (descend child k s (pathPrefix i)) (pathSuffix i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (descend_snoc child (k + n) s i).trans ?_
    rw [ih (Fin.init i), descend_snoc]
    have h₁ : pathPrefix (Fin.init i) = pathPrefix (n := n + 1) i := by
      funext j
      simp only [pathPrefix, Fin.init]
      congr 1
    have h₂ : pathSuffix (Fin.init i) = Fin.init (pathSuffix (k := k) i) := by
      funext j
      simp only [pathSuffix, Fin.init]
      congr 1
    have h₃ : i (Fin.last (k + n)) = pathSuffix (k := k) i (Fin.last n) := by
      simp only [pathSuffix]
      congr 1
    rw [h₁, h₂, h₃]

/-- Summing over paths of length `k + n` is summing over prefix–suffix pairs. -/
theorem sum_paths_split {k n : ℕ} (g : (Fin k → I) → (Fin n → I) → ℝ) :
    (∑ i : Fin (k + n) → I, g (pathPrefix i) (pathSuffix i)) =
      ∑ v : Fin k → I, ∑ w : Fin n → I, g v w := by
  let e : (Fin (k + n) → I) ≃ (Fin k → I) × (Fin n → I) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl I)).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin n) I)
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rfl

end Tree

variable {ℓ m : ℕ}

/-- An invertible kernel has a left-inverse kernel map. -/
theorem kernelWord_leftInverse {G : Fin ℓ → Fin ℓ → ZMod 2} {Ginv : Fin ℓ → Fin ℓ → ZMod 2}
    (h : ∀ i j : Fin ℓ, (∑ k : Fin ℓ, G i k * Ginv k j) = if i = j then 1 else 0) :
    Function.LeftInverse (kernelWord Ginv) (kernelWord G) := by
  intro u
  funext j
  unfold kernelWord
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp

/-- Conservation of entropy over all depth-`n` descendants. -/
theorem sum_descend_entropy (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (n : ℕ) (V : FiniteBMS) :
    (∑ w : Fin n → Fin ℓ, (descend (FiniteBMS.child G) n V w).entropy) =
      (ℓ : ℝ) ^ n * V.entropy := by
  obtain ⟨Ginv, hinv⟩ := hG
  exact descend_sum_eq_of_child_sum _ FiniteBMS.entropy _
    (fun s => FiniteBMS.child_entropy_sum G Ginv (kernelWord_leftInverse hinv) s) n V

/-- Leaf bound at an information path: the synthetic channel at a path in a
code of block error at most `ε ≤ 1/2` has entropy at most `h₂(ε)`. -/
theorem leaf_entropy_le (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) (W : FiniteBMS) (A : Finset (Fin m → Fin ℓ))
    (dec : Decoder W ℓ m) (hdec : IsStandardSC hℓ G W dec) (i : Fin m → Fin ℓ) (hi : i ∈ A)
    {ε : ℝ} (hε : seqBlockError hℓ G A W dec ≤ ε) (hε₂ : ε ≤ 1 / 2) :
    (descend (FiniteBMS.child G) m W i).entropy ≤ binaryEntropy ε := by
  let t := (polarIndexEquiv ℓ m hℓ).symm i
  have ht : polarIdx ℓ m hℓ t = i := (polarIndexEquiv ℓ m hℓ).apply_symm_apply i
  rw [← ht, ← tensorEntropy_descend hℓ G hG]
  rw [seqBlockError_eq_blockError] at hε
  exact tensorEntropy_le_of_blockError_le hℓ G W A dec hdec t (ht ▸ hi) hε hε₂

theorem binaryEntropy_tendsto_zero :
    Tendsto binaryEntropy (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto Real.binEntropy (𝓝[>] (0 : ℝ)) (𝓝 (Real.binEntropy 0)) :=
    (Real.binEntropy_continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun x => Real.binEntropy x / Real.log 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 := h1.div_const (Real.log 2)
    simpa using h2
  refine hb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact (Known.binaryEntropy_eq_binEntropy hx.1.le hx.2.le).symm

/-- **Proposition 1(2), depth-`k` SC converse.** Under standard SC
tie-breaking, for every depth `k` and every assignment of channels `W_v ∈ F`
to the depth-`k` nodes `v`,
`R_G(F) ≤ 1 - ℓ^{-k} Σ_v H(W_v^{(v)})`. -/
theorem compoundRate_le_depth (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) (F : Set FiniteBMS) (D : DecoderFamily ℓ)
    (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) (k : ℕ)
    (choice : (Fin k → Fin ℓ) → FiniteBMS) (hchoice : ∀ v, choice v ∈ F) :
    compoundRate ℓ F (scError hℓ G D) ≤
      1 - ((ℓ : ℝ) ^ k)⁻¹ *
        ∑ v : Fin k → Fin ℓ, (descend (FiniteBMS.child G) k (choice v) v).entropy := by
  classical
  set B : ℝ := 1 - ((ℓ : ℝ) ^ k)⁻¹ *
    ∑ v : Fin k → Fin ℓ, (descend (FiniteBMS.child G) k (choice v) v).entropy
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  apply compoundRate_le (fun W m => (seqBlockError_empty hℓ G W _).le)
  rintro R hR ⟨A, hA, hconv⟩
  -- the finite-depth bound
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → R * (1 - binaryEntropy ε) ≤ B := by
    intro ε hε hε₂
    obtain ⟨M, hM⟩ := hconv ε hε
    set n := M
    let leafH : (Fin (k + n) → Fin ℓ) → ℝ := fun i =>
      (descend (FiniteBMS.child G) (k + n) (choice (pathPrefix i)) i).entropy
    have hleaf : ∀ i ∈ A (k + n), leafH i ≤ binaryEntropy ε := fun i hi =>
      leaf_entropy_le hℓ G hG _ (A (k + n)) _ (hD _ _ _) i hi
        (hM (k + n) (by omega) _ (hchoice _)) hε₂
    have hle1 : ∀ i, leafH i ≤ 1 := fun i => (FiniteBMS.entropy_mem_Icc _).2
    have hcount : ((A (k + n)).card : ℝ) * (1 - binaryEntropy ε) ≤
        ∑ i : Fin (k + n) → Fin ℓ, (1 - leafH i) := by
      calc ((A (k + n)).card : ℝ) * (1 - binaryEntropy ε)
          = ∑ i ∈ A (k + n), (1 - binaryEntropy ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ A (k + n), (1 - leafH i) :=
            Finset.sum_le_sum fun i hi => by linarith [hleaf i hi]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => by linarith [hle1 i]
    have htotal : ∑ i : Fin (k + n) → Fin ℓ, (1 - leafH i) = (ℓ : ℝ) ^ (k + n) * B := by
      have hsplit := sum_paths_split (I := Fin ℓ) (k := k) (n := n) fun v w =>
        1 - (descend (FiniteBMS.child G) n
          (descend (FiniteBMS.child G) k (choice v) v) w).entropy
      have hl : ∀ i : Fin (k + n) → Fin ℓ, 1 - leafH i =
          1 - (descend (FiniteBMS.child G) n (descend (FiniteBMS.child G) k
            (choice (pathPrefix i)) (pathPrefix i)) (pathSuffix i)).entropy := by
        intro i
        simp only [leafH]
        rw [descend_split]
      simp_rw [hl]
      rw [hsplit]
      simp_rw [Finset.sum_sub_distrib, sum_descend_entropy G hG n]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hk : ((ℓ : ℝ) ^ k) ≠ 0 := by positivity
      simp only [B]
      push_cast
      rw [pow_add, ← Finset.mul_sum]
      field_simp
    have hRc := hA (k + n)
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ (k + n) := by positivity
    have hh1 : binaryEntropy ε ≤ 1 := by
      have := binaryEntropy_le_of_le hε.le hε₂ le_rfl
      have h12 : binaryEntropy (1 / 2) = 1 := by
        rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num), one_div,
          Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
      linarith
    have : R * (ℓ : ℝ) ^ (k + n) * (1 - binaryEntropy ε) ≤ (ℓ : ℝ) ^ (k + n) * B :=
      (mul_le_mul_of_nonneg_right hRc (by linarith)).trans (hcount.trans htotal.le)
    nlinarith
  -- let ε → 0
  have hlim : Tendsto (fun ε => R * (1 - binaryEntropy ε)) (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    have := (binaryEntropy_tendsto_zero.const_sub 1).const_mul R
    simpa using this
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  exact key ε hε.1 hε.2

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
