import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Link
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The Residue Genie Lower Bound (Lemma 1)

Formalization of **Lemma 1 (`lem:genie`)**:
For every `d > 0`, `σ > 0`, and `n ≥ 1`,
`J*(k, σ) ≥ (2 / (σ √(2π))) ∫_0^{d/2} V_n(r) dr`,
including the evenness of `V_n(r)`, the inequality `V_n(r) ≥ G_four(w(r))`, and the
Tonelli decomposition over lattice residues `x = r + i d` with `r ∈ [-d/2, d/2)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

/-- Truncated chain risk `Γ_r(s)` from eq. (7). -/
def Gamma_r (k σ d : ℝ) (n : ℕ) (r : ℝ) (s : ℤ → ℝ) : ℝ :=
  ∑ i ∈ chainIdx n, k ^ 2 * chainW σ d r i * (s i - chainX d r i) ^ 2 +
    ∫ y : ℝ, chainPointwiseRisk n (chainW σ d r) s y

/-- Set of nondecreasing chain vectors `s_{-n} ≤ ... ≤ s_n`. -/
def monotoneChain (n : ℕ) : Set (ℤ → ℝ) :=
  {s | ∀ i ∈ linkIdx n, s i ≤ s (i + 1)}

/-- Optimal truncated chain cost `V_n(r) = inf_{s_{-n} ≤ ... ≤ s_n} Γ_r(s)`. -/
def V_n (k σ d : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ⨅ s : {s : ℤ → ℝ // s ∈ monotoneChain n}, Gamma_r k σ d n r s.1

/-- Witsenhausen's total cost `J(f, g)` for a policy pair `(f, g)` (in `ℝ≥0∞`, unconditional). -/
def witsenhausenCostENN (k σ : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (gaussPdf σ x) *
    (ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) +
     ∫⁻ y : ℝ, ENNReal.ofReal (phi (y - f x) * (g y - f x) ^ 2))

/-- Real-valued Witsenhausen cost `J(f, g)` for policies with finite cost. -/
def witsenhausenCost (k σ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  (witsenhausenCostENN k σ f g).toReal

/-- Optimal Witsenhausen cost over nondecreasing first-stage policies `f` and Borel `g`
(which equals the infimum over all Borel pairs `(f, g)` by monotone rearrangement). -/
def J_star_monotone (k σ : ℝ) : ℝ :=
  ⨅ p : {p : (ℝ → ℝ) × (ℝ → ℝ) // Monotone p.1 ∧ Measurable p.2 ∧
      witsenhausenCostENN k σ p.1 p.2 ≠ ⊤},
    witsenhausenCost k σ p.1.1 p.1.2

lemma chainW_pos (σ d r : ℝ) (i : ℤ) : 0 < chainW σ d r i := Real.exp_pos _

lemma Gamma_r_nonneg (k σ d : ℝ) (n : ℕ) (r : ℝ) (s : ℤ → ℝ) :
    0 ≤ Gamma_r k σ d n r s := by
  unfold Gamma_r
  refine add_nonneg (sum_nonneg fun i _ => by positivity [chainW_pos σ d r i])
    (integral_nonneg fun y => ?_)
  rw [chainPointwiseRisk_eq_posterior n (chainW σ d r) s (fun j _ => chainW_pos σ d r j) y]
  exact sum_nonneg fun j hj => mul_nonneg (chainWeightFn_pos (fun k _ => chainW_pos σ d r k) hj y).le (sq_nonneg _)

lemma V_n_bddBelow (k σ d : ℝ) (n : ℕ) (r : ℝ) :
    BddBelow (Set.range fun s : {s : ℤ → ℝ // s ∈ monotoneChain n} => Gamma_r k σ d n r s.1) :=
  ⟨0, by rintro _ ⟨s, rfl⟩; exact Gamma_r_nonneg k σ d n r s.1⟩

lemma monotoneChain_nonempty (n : ℕ) : Nonempty {s : ℤ → ℝ // s ∈ monotoneChain n} :=
  ⟨⟨0, fun _ _ => le_rfl⟩⟩

lemma V_n_nonneg (k σ d : ℝ) (n : ℕ) (r : ℝ) : 0 ≤ V_n k σ d n r := by
  have := monotoneChain_nonempty n
  exact le_ciInf fun s => Gamma_r_nonneg k σ d n r s.1

/-- Symmetry of `Γ_r` under reflection `r ↦ -r`, `s_i ↦ -s_{-i}`. -/
lemma Gamma_r_neg (k σ d : ℝ) (n : ℕ) (r : ℝ) (s : ℤ → ℝ) :
    Gamma_r k σ d n (-r) (fun i => -s (-i)) = Gamma_r k σ d n r s := by
  unfold Gamma_r
  have hx : ∀ i : ℤ, chainX d (-r) (-i) = -chainX d r i := fun i => by
    unfold chainX; push_cast; ring
  have hw : ∀ i : ℤ, chainW σ d (-r) (-i) = chainW σ d r i := fun i => by
    unfold chainW; rw [hx, neg_sq]
  have hsum : ∑ i ∈ chainIdx n, k ^ 2 * chainW σ d (-r) i * (-s (-i) - chainX d (-r) i) ^ 2 =
      ∑ i ∈ chainIdx n, k ^ 2 * chainW σ d r i * (s i - chainX d r i) ^ 2 := by
    refine Finset.sum_nbij' (fun i => -i) (fun i => -i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [chainIdx, mem_Icc] at hi ⊢; omega
    · intro i hi; simp only [chainIdx, mem_Icc] at hi ⊢; omega
    · intro i _; exact neg_neg i
    · intro i _; exact neg_neg i
    · intro i _
      have hx' : chainX d (-r) i = -chainX d r (-i) := by
        simpa using hx (-i)
      have hw' : chainW σ d (-r) i = chainW σ d r (-i) := by
        simpa using hw (-i)
      rw [hw', hx']
      ring
  have hint : ∫ y : ℝ, chainPointwiseRisk n (chainW σ d (-r)) (fun i => -s (-i)) y =
      ∫ y : ℝ, chainPointwiseRisk n (chainW σ d r) s y := by
    have hneg := Measure.integral_comp_mul_left
      (fun y => chainPointwiseRisk n (chainW σ d (-r)) (fun i => -s (-i)) y) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hneg
    rw [← hneg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    unfold chainPointwiseRisk
    have hbi : ∀ v : ℝ,
        ∑ j ∈ chainIdx n, chainWeightFn n (chainW σ d (-r)) (fun i => -s (-i)) j (-y) * (v - -s (-j)) ^ 2 =
        ∑ j ∈ chainIdx n, chainWeightFn n (chainW σ d r) s j y * (-v - s j) ^ 2 := by
      intro v
      refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [chainIdx, mem_Icc] at hj ⊢; omega
      · intro j hj; simp only [chainIdx, mem_Icc] at hj ⊢; omega
      · intro j _; exact neg_neg j
      · intro j _; exact neg_neg j
      · intro j hj
        have hnj : -j ∈ chainIdx n := by simp only [chainIdx, mem_Icc] at hj ⊢; omega
        simp only [chainWeightFn, hj, hnj, ↓reduceIte]
        have hw' : chainW σ d (-r) j = chainW σ d r (-j) := by simpa using hw (-j)
        rw [hw']
        have hphi : phi (-y - -s (-j)) = phi (y - s (-j)) := by
          rw [← phi_even]; congr 1; ring
        rw [hphi]
        ring
    simp_rw [hbi]
    exact (Equiv.neg ℝ).iInf_congr fun _ => rfl
  rw [hsum, hint]

/-- Evenness of `V_n`: `V_n(-r) = V_n(r)`. -/
theorem V_n_even (k σ d : ℝ) (n : ℕ) (r : ℝ) :
    V_n k σ d n (-r) = V_n k σ d n r := by
  have hmem : ∀ s ∈ monotoneChain n, (fun i => -s (-i)) ∈ monotoneChain n := by
    intro s hs i hi
    have h1 : -i - 1 ∈ linkIdx n := by simp only [linkIdx, mem_Icc] at hi ⊢; omega
    have h2 := hs (-i - 1) h1
    have h3 : -i - 1 + 1 = -i := by omega
    have h4 : -(i + 1) = -i - 1 := by omega
    rw [h3] at h2
    dsimp only
    rw [h4]
    linarith
  have hle : ∀ r', V_n k σ d n (-r') ≤ V_n k σ d n r' := fun r' => by
    have := monotoneChain_nonempty n
    refine le_ciInf fun s => ?_
    calc V_n k σ d n (-r')
        ≤ Gamma_r k σ d n (-r') (fun i => -s.1 (-i)) :=
          ciInf_le (V_n_bddBelow k σ d n (-r')) ⟨fun i => -s.1 (-i), hmem s.1 s.2⟩
      _ = Gamma_r k σ d n r' s.1 := Gamma_r_neg k σ d n r' s.1
  exact le_antisymm (hle r) (by simpa using hle (-r))

/-- `G_four(w(r)) ≤ V_n(r)` (from Corollary 1 and translation invariance). -/
theorem G_four_le_V_n (k σ d : ℝ) (n : ℕ) (r : ℝ) :
    G_four k d n (chainW σ d r) ≤ V_n k σ d n r := by
  have := monotoneChain_nonempty n
  refine le_ciInf fun s => ?_
  set u : ℤ → ℝ := fun i => s.1 i - chainX d r i
  have hu : u ∈ feasibleDisp d n := by
    intro i hi
    have hle := s.2 i hi
    dsimp only [u, chainX]
    push_cast
    linarith
  have hG : G_four k d n (chainW σ d r) ≤ T_four k d n (chainW σ d r) u :=
    ciInf_le (G_four_bddBelow k d n (chainW σ d r) (fun j _ => chainW_pos σ d r j)) ⟨u, hu⟩
  refine hG.trans ?_
  unfold T_four Gamma_r
  dsimp only
  apply add_le_add_right
  -- Translate y ↦ y - r in the four-level integrals
  have htrans : ∑ i ∈ linkIdx n, (d + u (i + 1) - u i) ^ 2 *
      ∫ y : ℝ, psi (chainWeightFn n (chainW σ d r) (fun j => (j : ℝ) * d + u j) (i - 1) y +
                    chainWeightFn n (chainW σ d r) (fun j => (j : ℝ) * d + u j) i y)
                   (chainWeightFn n (chainW σ d r) (fun j => (j : ℝ) * d + u j) (i + 1) y +
                    chainWeightFn n (chainW σ d r) (fun j => (j : ℝ) * d + u j) (i + 2) y) =
      ∑ i ∈ linkIdx n, (s.1 (i + 1) - s.1 i) ^ 2 *
      ∫ y : ℝ, psi (chainWeightFn n (chainW σ d r) s.1 (i - 1) y +
                    chainWeightFn n (chainW σ d r) s.1 i y)
                   (chainWeightFn n (chainW σ d r) s.1 (i + 1) y +
                    chainWeightFn n (chainW σ d r) s.1 (i + 2) y) := by
    refine sum_congr rfl fun i _ => ?_
    have hgap : d + u (i + 1) - u i = s.1 (i + 1) - s.1 i := by
      dsimp only [u, chainX]; push_cast; ring
    rw [hgap]
    apply congrArg ((s.1 (i + 1) - s.1 i) ^ 2 * ·)
    have hW : ∀ j y, chainWeightFn n (chainW σ d r) (fun m => (m : ℝ) * d + u m) j (y + -r) =
        chainWeightFn n (chainW σ d r) s.1 j y := fun j y => by
      unfold chainWeightFn; split_ifs with hj
      · congr 2; dsimp only [u, chainX]; ring
      · rfl
    have hsh := integral_add_right_eq_self (μ := volume)
      (fun y => psi (chainWeightFn n (chainW σ d r) (fun m => (m : ℝ) * d + u m) (i - 1) y +
                     chainWeightFn n (chainW σ d r) (fun m => (m : ℝ) * d + u m) i y)
                    (chainWeightFn n (chainW σ d r) (fun m => (m : ℝ) * d + u m) (i + 1) y +
                     chainWeightFn n (chainW σ d r) (fun m => (m : ℝ) * d + u m) (i + 2) y)) (-r)
    exact hsh.symm.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [hW (i - 1) y, hW i y, hW (i + 1) y, hW (i + 2) y]))
  rw [htrans]
  exact four_level_relaxation n (chainW σ d r) s.1 s.2 (fun j _ => chainW_pos σ d r j)

/-- Lattice decomposition of Lebesgue integral on `ℝ` into `[-d/2, d/2)` plus integer shifts `i * d`. -/
lemma lintegral_lattice_decomp {d : ℝ} (hd : 0 < d) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : ℝ, F x = ∫⁻ r in Set.Ico (-d / 2) (d / 2), ∑' i : ℤ, F (r + (i : ℝ) * d) := by
  let S : ℤ → Set ℝ := fun i => Set.Ico ((i : ℝ) * d - d / 2) ((i : ℝ) * d + d / 2)
  have hmeas : ∀ i : ℤ, MeasurableSet (S i) := fun _ => measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    simp only [S, Set.mem_Ico] at hxi hxj
    have hlt : (i : ℝ) * d < (j : ℝ) * d ∨ (j : ℝ) * d < (i : ℝ) * d := by
      rcases lt_or_gt_of_ne hij with h | h
      · left; exact mul_lt_mul_of_pos_right (by exact_mod_cast h) hd
      · right; exact mul_lt_mul_of_pos_right (by exact_mod_cast h) hd
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith
  have hunion : (⋃ i : ℤ, S i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Ico]
    refine ⟨⌊x / d + 1 / 2⌋, ?_, ?_⟩
    · have h := Int.floor_le (x / d + 1 / 2)
      have hm := mul_le_mul_of_nonneg_right h hd.le
      rw [add_mul, div_mul_cancel₀ _ hd.ne'] at hm
      linarith
    · have h := Int.lt_floor_add_one (x / d + 1 / 2)
      have hm := mul_lt_mul_of_pos_right h hd
      rw [add_mul, div_mul_cancel₀ _ hd.ne'] at hm
      linarith
  calc ∫⁻ x : ℝ, F x
      = ∫⁻ x in ⋃ i : ℤ, S i, F x := by rw [hunion, Measure.restrict_univ]
    _ = ∑' i : ℤ, ∫⁻ x in S i, F x := lintegral_iUnion hmeas hdisj F
    _ = ∑' i : ℤ, ∫⁻ r in Set.Ico (-d / 2) (d / 2), F (r + (i : ℝ) * d) := by
        congr 1; ext i
        have hpre : (fun r => r + (i : ℝ) * d) ⁻¹' S i = Set.Ico (-d / 2) (d / 2) := by
          ext r; simp only [Set.mem_preimage, S, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        have hmp : MeasurePreserving (fun r : ℝ => r + (i : ℝ) * d) volume volume :=
          measurePreserving_add_right volume ((i : ℝ) * d)
        rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight ((i : ℝ) * d))]
    _ = ∫⁻ r in Set.Ico (-d / 2) (d / 2), ∑' i : ℤ, F (r + (i : ℝ) * d) := by
        symm
        exact lintegral_tsum (μ := volume.restrict (Set.Ico (-d / 2) (d / 2)))
          (f := fun (i : ℤ) (r : ℝ) => F (r + (i : ℝ) * d))
          (fun i => (hF.comp (measurable_id.add_const _)).aemeasurable)

/-- **Lemma 1 (`lem:genie`)** (for any nondecreasing `f` and Borel `g` with finite cost):
`(2 / (σ √(2π))) ∫_0^{d/2} V_n(r) dr ≤ J(f, g)`. -/
theorem residue_genie_of_monotone {k σ d : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hd : 0 < d)
    (f g : ℝ → ℝ) (hf : Monotone f) (hg : Measurable g)
    (hfin : witsenhausenCostENN k σ f g ≠ ⊤)
    (hVn_int : IntervalIntegrable (V_n k σ d n) volume 0 (d / 2)) :
    (2 / (σ * Real.sqrt (2 * Real.pi))) * ∫ r in (0 : ℝ)..(d / 2), V_n k σ d n r ≤
      witsenhausenCost k σ f g := by
  have hCpos : 0 < σ * Real.sqrt (2 * Real.pi) := mul_pos hσ sqrt_two_pi_pos
  -- Step 1: Decompose witsenhausenCostENN over x = r + i * d
  set F : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (gaussPdf σ x) *
      (ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) +
       ∫⁻ y : ℝ, ENNReal.ofReal (phi (y - f x) * (g y - f x) ^ 2))
  have hFmeas : Measurable F := by
    have hfmeas : Measurable f := hf.measurable
    refine (ENNReal.measurable_ofReal.comp (by unfold gaussPdf; fun_prop)).mul ?_
    refine (ENNReal.measurable_ofReal.comp (by fun_prop)).add ?_
    have h2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (phi (p.2 - f p.1) * (g p.2 - f p.1) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_phi.comp (measurable_snd.sub (hfmeas.comp measurable_fst))).mul
          (((hg.comp measurable_snd).sub (hfmeas.comp measurable_fst)).pow_const 2))
    exact h2.lintegral_prod_right'
  have hdecomp : witsenhausenCostENN k σ f g =
      ∫⁻ r in Set.Ico (-d / 2) (d / 2), ∑' i : ℤ, F (r + (i : ℝ) * d) :=
    lintegral_lattice_decomp hd F hFmeas
  -- Step 2: Pointwise lower bound: for each r, (1 / (σ √(2π))) * V_n(r) ≤ ∑'_i F(r + i * d)
  have hpt : ∀ r : ℝ,
      ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r) ≤
        ∑' i : ℤ, F (r + (i : ℝ) * d) := by
    intro r
    set s : ℤ → ℝ := fun i => f (chainX d r i)
    have hs : s ∈ monotoneChain n := by
      intro i _
      refine hf ?_
      unfold chainX; push_cast; linarith
    have hVle : V_n k σ d n r ≤ Gamma_r k σ d n r s :=
      ciInf_le (V_n_bddBelow k σ d n r) ⟨s, hs⟩
    have h1 : ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r) ≤
        ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * Gamma_r k σ d n r s) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hVle (inv_nonneg.mpr hCpos.le))
    refine h1.trans ?_
    -- Truncate tsum to chainIdx n
    have htrunc : ∑ i ∈ chainIdx n, F (r + (i : ℝ) * d) ≤ ∑' i : ℤ, F (r + (i : ℝ) * d) :=
      sum_le_tsum (chainIdx n)
    refine le_trans ?_ htrunc
    -- Compare ENNReal.ofReal ((σ√(2π))⁻¹ * Gamma_r) with ∑_{i ∈ chainIdx n} F(x_i(r))
    have hpdf : ∀ i : ℤ, gaussPdf σ (r + (i : ℝ) * d) =
        (σ * Real.sqrt (2 * Real.pi))⁻¹ * chainW σ d r i := fun i => by
      unfold gaussPdf chainW chainX; rw [div_eq_inv_mul]
    have hFsum : ∑ i ∈ chainIdx n, F (r + (i : ℝ) * d) =
        ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
          ∑ i ∈ chainIdx n, k ^ 2 * chainW σ d r i * (s i - chainX d r i) ^ 2) +
        ENNReal.ofReal (σ * Real.sqrt (2 * Real.pi))⁻¹ *
          ∫⁻ y : ℝ, ∑ i ∈ chainIdx n,
            ENNReal.ofReal (chainWeightFn n (chainW σ d r) s i y * (g y - s i) ^ 2) := by
      have hterm : ∀ i ∈ chainIdx n, F (r + (i : ℝ) * d) =
          ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * (k ^ 2 * chainW σ d r i * (s i - chainX d r i) ^ 2)) +
          ENNReal.ofReal (σ * Real.sqrt (2 * Real.pi))⁻¹ *
            ∫⁻ y : ℝ, ENNReal.ofReal (chainWeightFn n (chainW σ d r) s i y * (g y - s i) ^ 2) := by
        intro i hi
        dsimp only [F]
        rw [hpdf i, mul_add]
        congr 1
        · rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hCpos.le) (chainW_pos σ d r i).le)]
          congr 1; dsimp only [s, chainX]; ring
        · rw [ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le), mul_assoc]
          congr 1
          have hcm := (lintegral_const_mul (μ := volume) (ENNReal.ofReal (chainW σ d r i))
            (f := fun y => ENNReal.ofReal (phi (y - f (r + (i : ℝ) * d)) * (g y - f (r + (i : ℝ) * d)) ^ 2))
            (ENNReal.measurable_ofReal.comp
              ((measurable_phi.comp (measurable_id.sub_const _)).mul ((hg.sub_const _).pow_const 2)))).symm
          rw [hcm]
          congr 1; ext y
          rw [← ENNReal.ofReal_mul (chainW_pos σ d r i).le]
          simp only [chainWeightFn, hi, ↓reduceIte, s, chainX]
          congr 1; ring
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← ENNReal.ofReal_sum_of_nonneg]
      · rw [← mul_sum]
        congr 1
        congr 1
        have hlsum : ∀ (t : Finset ℤ) (G : ℤ → ℝ → ℝ≥0∞), (∀ i ∈ t, Measurable (G i)) →
            ∑ i ∈ t, ∫⁻ y : ℝ, G i y = ∫⁻ y : ℝ, ∑ i ∈ t, G i y := by
          intro t G hG
          classical
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t' ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [ih (fun i hi => hG i (mem_insert_of_mem hi)),
              lintegral_add_left (hG a (mem_insert_self a t'))]
        exact hlsum (chainIdx n)
          (fun i y => ENNReal.ofReal (chainWeightFn n (chainW σ d r) s i y * (g y - s i) ^ 2))
          fun i hi => by
            have hWmeas : Measurable (fun y => chainWeightFn n (chainW σ d r) s i y) := by
              simp only [chainWeightFn, hi, ↓reduceIte]
              exact measurable_const.mul (measurable_phi.comp (measurable_id.sub_const _))
            exact ENNReal.measurable_ofReal.comp (hWmeas.mul ((hg.sub_const _).pow_const 2))
      · intro i _; positivity [chainW_pos σ d r i]
    rw [hFsum]
    unfold Gamma_r
    rw [mul_add, ENNReal.ofReal_add
      (mul_nonneg (inv_nonneg.mpr hCpos.le) (sum_nonneg fun i _ => by positivity [chainW_pos σ d r i]))
      (mul_nonneg (inv_nonneg.mpr hCpos.le) (integral_nonneg fun y => by
        rw [chainPointwiseRisk_eq_posterior n (chainW σ d r) s (fun j _ => chainW_pos σ d r j) y]
        exact sum_nonneg fun j hj => mul_nonneg (chainWeightFn_pos (fun m _ => chainW_pos σ d r m) hj y).le (sq_nonneg _)))]
    refine add_le_add le_rfl ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le)]
    gcongr
    -- Compare ENNReal.ofReal (∫ y, chainPointwiseRisk y) with ∫⁻ y, ∑ i, ENNReal.ofReal (W_i(y) (g(y) - s_i)^2)
    have hrisk_nn : ∀ y, 0 ≤ chainPointwiseRisk n (chainW σ d r) s y := fun y => by
      rw [chainPointwiseRisk_eq_posterior n (chainW σ d r) s (fun j _ => chainW_pos σ d r j) y]
      exact sum_nonneg fun j hj => mul_nonneg (chainWeightFn_pos (fun m _ => chainW_pos σ d r m) hj y).le (sq_nonneg _)
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_chainPointwiseRisk n (chainW σ d r) s
      (fun j _ => chainW_pos σ d r j)) (Filter.Eventually.of_forall hrisk_nn)]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg
      (chainWeightFn_pos (fun m _ => chainW_pos σ d r m) hi y).le (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold chainPointwiseRisk
    refine ciInf_le ⟨0, ?_⟩ (g y)
    rintro _ ⟨v, rfl⟩
    exact sum_nonneg fun j hj =>
      mul_nonneg (chainWeightFn_pos (fun m _ => chainW_pos σ d r m) hj y).le (sq_nonneg _)
  -- Step 3: Integrate hpt over [-d/2, d/2) and use evenness of V_n
  have hint_full : ∫⁻ r in Set.Ico (-d / 2) (d / 2),
      ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r) ≤
      witsenhausenCostENN k σ f g := by
    rw [hdecomp]
    exact lintegral_mono hpt
  -- Split Ico (-d/2) (d/2) = Ico (-d/2) 0 ∪ Ico 0 (d/2)
  have hsplit_set : Set.Ico (-d / 2) (d / 2) = Set.Ico (-d / 2) 0 ∪ Set.Ico 0 (d / 2) := by
    ext r; simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨h1, h2⟩; rcases lt_or_ge r 0 with hr | hr
      · left; exact ⟨h1, hr⟩
      · right; exact ⟨hr, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj_set : Disjoint (Set.Ico (-d / 2) 0) (Set.Ico 0 (d / 2)) := by
    rw [Set.disjoint_left]; intro r h1 h2; linarith [h1.2, h2.1]
  have hsymm_int : ∫⁻ r in Set.Ico (-d / 2) 0,
      ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r) =
      ∫⁻ r in Set.Ico 0 (d / 2),
      ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r) := by
    have h1 : ∫⁻ r in Set.Ico (-d / 2) 0,
        ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r) =
        ∫⁻ r in Set.Ioc 0 (d / 2),
        ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n (-r)) := by
      have hpre : (fun r : ℝ => -r) ⁻¹' Set.Ico (-d / 2) 0 = Set.Ioc 0 (d / 2) := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      rw [← hpre, ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        measurableEmbedding_neg]
    rw [h1]
    simp_rw [V_n_even]
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  rw [hsplit_set, lintegral_union measurableSet_Ico hdisj_set, hsymm_int, ← two_mul] at hint_full
  -- Convert the lintegral on Ico 0 (d/2) to Bochner intervalIntegral
  have hboch : ∫⁻ r in Set.Ico 0 (d / 2),
      ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r) =
      ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ * ∫ r in (0 : ℝ)..(d / 2), V_n k σ d n r) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hint_on : IntegrableOn (fun r => (σ * Real.sqrt (2 * Real.pi))⁻¹ * V_n k σ d n r)
        (Set.Ioc 0 (d / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hVn_int.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (Filter.Eventually.of_forall fun r => mul_nonneg (inv_nonneg.mpr hCpos.le) (V_n_nonneg k σ d n r))]
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ d / 2),
      intervalIntegral.integral_const_mul]
  rw [hboch] at hint_full
  have h2eq : (2 : ℝ≥0∞) * ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ r in (0 : ℝ)..(d / 2), V_n k σ d n r) =
      ENNReal.ofReal ((2 / (σ * Real.sqrt (2 * Real.pi))) *
      ∫ r in (0 : ℝ)..(d / 2), V_n k σ d n r) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [h2eq] at hint_full
  unfold witsenhausenCost
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hint_full

/-- **Lemma 1 (`lem:genie`)**: Residue genie lower bound on `J_star_monotone k σ`. -/
theorem residue_genie_bound {k σ d : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hd : 0 < d)
    (hVn_int : IntervalIntegrable (V_n k σ d n) volume 0 (d / 2))
    (hne : Nonempty {p : (ℝ → ℝ) × (ℝ → ℝ) // Monotone p.1 ∧ Measurable p.2 ∧
      witsenhausenCostENN k σ p.1 p.2 ≠ ⊤}) :
    (2 / (σ * Real.sqrt (2 * Real.pi))) * ∫ r in (0 : ℝ)..(d / 2), V_n k σ d n r ≤
      J_star_monotone k σ := by
  refine le_ciInf fun p => ?_
  exact residue_genie_of_monotone hσ hd p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 hVn_int

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
