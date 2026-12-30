import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellRatio
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.BinaryApproximation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveFluctuation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessBook

/-! Substep 2a: Fixed-cutoff mean density `l_0` and exchangeable histogram-transfer bound
`∑ z, |N(z) l_0(z) - p_0 F_w(z)| ≤ O(√(w / (n - w + 1)))`. -/

open InfoTheory InfoTheory.Bridge Real Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z]

/-- Active-coordinate likelihood ratio `∏ i ∈ S, Q₁(z_i) / Q₀(z_i)`. -/
def wordLikelihood (Q₀ Q₁ : ProbDist Z) {n w : ℕ} (S : ShellWord n w) (z : Fin n → Z) : ℝ :=
  ∏ i ∈ S.val, Q₁.pmf (z i) / Q₀.pmf (z i)

/-- Fixed-cutoff mean density `l_0(z) = E_S[L_S(z) 1_{L_S(z) ≤ exp m₀}]`. -/
def fixedCutoffDensity (Q₀ Q₁ : ProbDist Z) {n : ℕ} (w : ℕ) (m₀ : ℝ) (z : Fin n → Z) : ℝ :=
  (∑ S : ShellWord n w, if wordLikelihood Q₀ Q₁ S z ≤ Real.exp m₀
    then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ)

/-- Fixed-cutoff sub-probability mass `N(z) * l_0(z)`. -/
def fixedCutoffMass (Q₀ Q₁ : ProbDist Z) {n : ℕ} (w : ℕ) (m₀ : ℝ) (z : Fin n → Z) : ℝ :=
  (iidDist Q₀ n).pmf z * fixedCutoffDensity Q₀ Q₁ w m₀ z

/-- Active-only likelihood ratio on `Fin w → Z`. -/
def activeWordLikelihood (Q₀ Q₁ : ProbDist Z) {w : ℕ} (x : Fin w → Z) : ℝ :=
  ∏ j : Fin w, Q₁.pmf (x j) / Q₀.pmf (x j)

/-- Total mass `p_0 = P_{Q₁^w}(L_X ≤ exp m₀)`. -/
def fixedCutoffTotalMass (Q₀ Q₁ : ProbDist Z) (w : ℕ) (m₀ : ℝ) : ℝ :=
  ∑ x : Fin w → Z, if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀
    then (iidDist Q₁ w).pmf x else 0

/-- Empirical histogram of a finite sequence `u : Fin k → Z`. -/
def seqHist {k : ℕ} (u : Fin k → Z) : Z → ℕ :=
  fun a => (Finset.univ.filter fun j => u j = a).card

/-- Point-mass vector `e_a : Z → ℕ`. -/
def histUnit (a : Z) : Z → ℕ := fun z => if z = a then 1 else 0

/-- Histogram law of `m` i.i.d. draws from `Q₀` shifted by a deterministic count vector `a`. -/
def shiftedHistProb (Q₀ : ProbDist Z) (m : ℕ) (a h : Z → ℕ) : ℝ :=
  ∑ y : Fin m → Z, if a + seqHist y = h then (iidDist Q₀ m).pmf y else 0

theorem seqHist_sum {k : ℕ} (u : Fin k → Z) : ∑ a : Z, seqHist u a = k := by
  unfold seqHist
  rw [← Finset.card_biUnion]
  · have hu : Finset.univ.biUnion (fun a : Z => Finset.univ.filter fun j : Fin k => u j = a) =
        Finset.univ := by
      ext j; simp
    rw [hu, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun j hj1 hj2 => hab ?_
    rw [Finset.mem_filter] at hj1 hj2
    exact hj1.2.symm.trans hj2.2

theorem seqHist_comp_perm {k : ℕ} (u : Fin k → Z) (σ : Equiv.Perm (Fin k)) :
    seqHist (u ∘ σ) = seqHist u := by
  funext a
  unfold seqHist
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- Two sequences with the same histogram differ by a coordinate permutation. -/
theorem exists_perm_of_seqHist_eq {k : ℕ} {u v : Fin k → Z} (h : seqHist u = seqHist v) :
    ∃ σ : Equiv.Perm (Fin k), v = u ∘ σ := by
  have hcard (a : Z) :
      (Finset.univ.filter fun j : Fin k => v j = a).card =
        (Finset.univ.filter fun j : Fin k => u j = a).card :=
    (congrFun h a).symm
  have hequiv (a : Z) :
      Nonempty ({j : Fin k // v j = a} ≃ {j : Fin k // u j = a}) :=
    Fintype.card_eq.mp (by simpa only [Fintype.card_subtype] using hcard a)
  let e (a : Z) : {j : Fin k // v j = a} ≃ {j : Fin k // u j = a} := Classical.choice (hequiv a)
  let f : Fin k → Fin k := fun j => (e (v j) ⟨j, rfl⟩).val
  have hf_val (j : Fin k) : u (f j) = v j := (e (v j) ⟨j, rfl⟩).property
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hEq
    have hv : v j₁ = v j₂ := by rw [← hf_val j₁, ← hf_val j₂, hEq]
    have heq_e : ∀ (a b : Z) (_ : a = b) (x : {j : Fin k // v j = a}) (y : {j : Fin k // v j = b}),
        x.val = y.val → (e a x).val = (e b y).val := by
      rintro a _ rfl ⟨j, hx⟩ ⟨j', hy⟩ rfl; rfl
    have hsub : e (v j₁) ⟨j₁, rfl⟩ = e (v j₁) ⟨j₂, hv.symm⟩ := by
      apply Subtype.ext
      change f j₁ = (e (v j₁) ⟨j₂, hv.symm⟩).val
      rw [hEq]
      exact heq_e (v j₂) (v j₁) hv.symm ⟨j₂, rfl⟩ ⟨j₂, hv.symm⟩ rfl
    have harg := (e (v j₁)).injective hsub
    exact congrArg Subtype.val harg
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
    funext fun j => (hf_val j).symm⟩

/-- Fundamental single-letter identity:
`shiftedHistProb Q₀ m (histUnit a) h * ((m + 1) * Q₀(a)) = h(a) * shiftedHistProb Q₀ (m + 1) 0 h`. -/
theorem shiftedHistProb_unit_identity (Q₀ : ProbDist Z) (m : ℕ) (a : Z) (h : Z → ℕ) :
    shiftedHistProb Q₀ m (histUnit a) h * (((m + 1 : ℕ) : ℝ) * Q₀.pmf a) =
      (h a : ℝ) * shiftedHistProb Q₀ (m + 1) 0 h := by
  unfold shiftedHistProb
  have hrhs : (h a : ℝ) * (∑ u : Fin (m + 1) → Z, if 0 + seqHist u = h then (iidDist Q₀ (m + 1)).pmf u else 0) =
      ∑ j : Fin (m + 1), ∑ u : Fin (m + 1) → Z,
        if seqHist u = h ∧ u j = a then (iidDist Q₀ (m + 1)).pmf u else 0 := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [zero_add]
    by_cases hu : seqHist u = h
    · rw [if_pos hu]
      have hcnt : (∑ j : Fin (m + 1), if seqHist u = h ∧ u j = a then (iidDist Q₀ (m + 1)).pmf u else 0) =
          ((Finset.univ.filter fun j : Fin (m + 1) => u j = a).card : ℝ) * (iidDist Q₀ (m + 1)).pmf u := by
        simp only [hu, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcnt, ← hu]
      rfl
    · simp [hu]
  rw [hrhs]
  have hterm (j : Fin (m + 1)) :
      (∑ u : Fin (m + 1) → Z, if seqHist u = h ∧ u j = a then (iidDist Q₀ (m + 1)).pmf u else 0) =
      (∑ y : Fin m → Z, if histUnit a + seqHist y = h then (iidDist Q₀ m).pmf y else 0) * Q₀.pmf a := by
    rw [Finset.sum_mul]
    let ins (y : Fin m → Z) : Fin (m + 1) → Z := j.insertNth (α := fun _ => Z) a y
    have hins_hist (y : Fin m → Z) : seqHist (ins y) = histUnit a + seqHist y := by
      funext b
      change (Finset.univ.filter fun i : Fin (m + 1) => j.insertNth (α := fun _ => Z) a y i = b).card =
        histUnit a b + (Finset.univ.filter fun i : Fin m => y i = b).card
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, histUnit]
      congr 1
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    have hins_pmf (y : Fin m → Z) :
        (iidDist Q₀ (m + 1)).pmf (ins y) = (iidDist Q₀ m).pmf y * Q₀.pmf a := by
      unfold iidDist
      dsimp only
      rw [Fin.prod_univ_succAbove _ j]
      simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_comm]
    refine Finset.sum_bij_ne_zero (fun u _ _ => j.removeNth u) ?_ ?_ ?_ ?_
    · intro u _ _
      exact Finset.mem_univ _
    · intro u₁ _ hne₁ u₂ _ hne₂ heq
      have h1 : seqHist u₁ = h ∧ u₁ j = a := by
        by_contra hc; exact hne₁ (if_neg hc)
      have h2 : seqHist u₂ = h ∧ u₂ j = a := by
        by_contra hc; exact hne₂ (if_neg hc)
      have hi1 : j.insertNth (α := fun _ => Z) a (j.removeNth u₁) = u₁ := by
        rw [← h1.2]; exact Fin.insertNth_self_removeNth j u₁
      have hi2 : j.insertNth (α := fun _ => Z) a (j.removeNth u₂) = u₂ := by
        rw [← h2.2]; exact Fin.insertNth_self_removeNth j u₂
      rw [← hi1, ← hi2, heq]
    · intro y _ hne
      have hy : histUnit a + seqHist y = h := by
        by_contra hc; exact hne (by simp [hc])
      refine ⟨ins y, Finset.mem_univ _, ?_, by simp [ins]⟩
      have hj : ins y j = a := Fin.insertNth_apply_same (α := fun _ => Z) j a y
      rw [if_pos ⟨(hins_hist y).trans hy, hj⟩, hins_pmf y]
      intro h0
      exact hne (by rw [if_pos hy, h0])
    · intro u _ hne
      have h1 : seqHist u = h ∧ u j = a := by
        by_contra hc; exact hne (if_neg hc)
      have hi : ins (j.removeNth u) = u := by
        unfold ins
        rw [← h1.2]; exact Fin.insertNth_self_removeNth j u
      have hhist : histUnit a + seqHist (j.removeNth u) = h := by
        rw [← hins_hist (j.removeNth u), hi]; exact h1.1
      rw [if_pos h1, if_pos hhist, ← hins_pmf (j.removeNth u), hi]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Every histogram `h` with nonzero `shiftedHistProb Q₀ m a h` lies in the finite set
`Fintype` of vectors bounded by `m + ∑ z, a z`, so we can sum over a finite set `S`. -/
theorem shiftedHistProb_unit_l1_le (Q₀ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (m : ℕ) (a : Z) (S : Finset (Z → ℕ)) :
    ∑ h ∈ S, |shiftedHistProb Q₀ m (histUnit a) h - shiftedHistProb Q₀ (m + 1) 0 h| ≤
      1 / Real.sqrt (((m + 1 : ℕ) : ℝ) * Q₀.pmf a) := by
  let q := Q₀.pmf a
  have hq : 0 < q := hQ₀ a
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hterm (h : Z → ℕ) :
      |shiftedHistProb Q₀ m (histUnit a) h - shiftedHistProb Q₀ (m + 1) 0 h| =
      |((h a : ℝ) / (((m + 1 : ℕ) : ℝ) * q) - 1)| * shiftedHistProb Q₀ (m + 1) 0 h := by
    have hid := shiftedHistProb_unit_identity Q₀ m a h
    have h1 : shiftedHistProb Q₀ m (histUnit a) h =
        ((h a : ℝ) / (((m + 1 : ℕ) : ℝ) * q)) * shiftedHistProb Q₀ (m + 1) 0 h := by
      have hden : (((m + 1 : ℕ) : ℝ) * q) ≠ 0 := (mul_pos hm1 hq).ne'
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      exact hid
    have hnn : 0 ≤ shiftedHistProb Q₀ (m + 1) 0 h :=
      Finset.sum_nonneg fun u _ => by split_ifs <;> [exact ProbDist.nonneg _ _; exact le_rfl]
    rw [h1, ← sub_one_mul, abs_mul, abs_of_nonneg hnn]
  simp_rw [hterm]
  have hsum_le :
      (∑ h ∈ S, |((h a : ℝ) / (((m + 1 : ℕ) : ℝ) * q) - 1)| * shiftedHistProb Q₀ (m + 1) 0 h) ≤
      finiteMean (iidDist Q₀ (m + 1)) (fun u => |((seqHist u a : ℝ) / (((m + 1 : ℕ) : ℝ) * q) - 1)|) := by
    unfold shiftedHistProb finiteMean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    have h1 : (∑ h ∈ S, |((h a : ℝ) / (((m + 1 : ℕ) : ℝ) * q) - 1)| *
        if 0 + seqHist u = h then (iidDist Q₀ (m + 1)).pmf u else 0) =
        if seqHist u ∈ S then
          (iidDist Q₀ (m + 1)).pmf u * |((seqHist u a : ℝ) / (((m + 1 : ℕ) : ℝ) * q) - 1)|
        else 0 := by
      simp only [zero_add, mul_ite, mul_zero, Finset.sum_ite_eq]
      split_ifs <;> ring
    rw [h1]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (ProbDist.nonneg _ _) (abs_nonneg _)
  refine hsum_le.trans ?_
  refine (finiteMean_abs_le_sqrt _ _).trans ?_
  -- Compute variance of `seqHist u a = ∑ j, 1_{u j = a}` under `iidDist Q₀ (m + 1)`
  let ind (z : Z) : ℝ := if z = a then 1 else 0
  have hind_mean : finiteMean Q₀ ind = q := by
    unfold finiteMean ind q
    simp
  have hind_var : finiteVariance Q₀ ind = q * (1 - q) := by
    unfold finiteVariance
    rw [hind_mean]
    unfold finiteMean
    have hsq (z : Z) : Q₀.pmf z * (ind z - q) ^ 2 =
        Q₀.pmf z * ind z - 2 * q * (Q₀.pmf z * ind z) + q ^ 2 * Q₀.pmf z := by
      unfold ind
      split_ifs <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Q₀.sum_one]
    have hs : (∑ z, Q₀.pmf z * ind z) = q := hind_mean
    rw [hs]; ring
  have hvar_sum := finiteVariance_iid_sum Q₀ ind (m + 1)
  have hmean_sum := finiteMean_iid_sum Q₀ ind (m + 1)
  have hseq_eq (u : Fin (m + 1) → Z) : (seqHist u a : ℝ) = ∑ j : Fin (m + 1), ind (u j) := by
    unfold seqHist ind
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by by_cases h : u j = a <;> simp [h]
  have hvar_eq : finiteMean (iidDist Q₀ (m + 1))
      (fun u => ((seqHist u a : ℝ) / (((m + 1 : ℕ) : ℝ) * q) - 1) ^ 2) =
      (1 - q) / (((m + 1 : ℕ) : ℝ) * q) := by
    have hrewrite (u : Fin (m + 1) → Z) :
        ((seqHist u a : ℝ) / (((m + 1 : ℕ) : ℝ) * q) - 1) ^ 2 =
        ((∑ j : Fin (m + 1), ind (u j)) - (((m + 1 : ℕ) : ℝ) * q)) ^ 2 /
          ((((m + 1 : ℕ) : ℝ) * q) ^ 2) := by
      rw [hseq_eq u]
      field_simp [(mul_pos hm1 hq).ne']
    simp_rw [hrewrite, finiteMean, ← mul_div_assoc, ← Finset.sum_div]
    change finiteMean (iidDist Q₀ (m + 1))
      (fun u => ((∑ j : Fin (m + 1), ind (u j)) - (((m + 1 : ℕ) : ℝ) * q)) ^ 2) /
      ((((m + 1 : ℕ) : ℝ) * q) ^ 2) = _
    have hmean_eq : (((m + 1 : ℕ) : ℝ) * q) =
        finiteMean (iidDist Q₀ (m + 1)) (fun u => ∑ j : Fin (m + 1), ind (u j)) := by
      rw [hmean_sum, hind_mean]
    rw [hmean_eq]
    change finiteVariance (iidDist Q₀ (m + 1)) (fun u => ∑ j : Fin (m + 1), ind (u j)) / _ = _
    rw [hvar_sum, hind_var, ← hmean_eq]
    field_simp [hm1.ne', hq.ne']
  rw [hvar_eq]
  have hle : (1 - q) / (((m + 1 : ℕ) : ℝ) * q) ≤ 1 / (((m + 1 : ℕ) : ℝ) * q) :=
    div_le_div_of_nonneg_right (by linarith [Q₀.nonneg a]) (by positivity)
  calc
    Real.sqrt ((1 - q) / (((m + 1 : ℕ) : ℝ) * q))
        ≤ Real.sqrt (1 / (((m + 1 : ℕ) : ℝ) * q)) := Real.sqrt_le_sqrt hle
    _ = 1 / Real.sqrt (((m + 1 : ℕ) : ℝ) * q) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Single-count transfer bound for any two histograms differing by `e_{a₁} - e_{a₂}`. -/
theorem shiftedHistProb_transfer_le (Q₀ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (qmin : ℝ) (hqmin : 0 < qmin) (hq : ∀ z, qmin ≤ Q₀.pmf z)
    (m : ℕ) (c : Z → ℕ) (a₁ a₂ : Z) (S : Finset (Z → ℕ)) :
    ∑ h ∈ S, |shiftedHistProb Q₀ m (c + histUnit a₁) h -
        shiftedHistProb Q₀ m (c + histUnit a₂) h| ≤
      2 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin) := by
  -- Shift each `h ∈ S` by subtracting `c` on the subset where `c ≤ h`
  let S' := (S.filter fun h => ∀ z, c z ≤ h z).image (fun h => h - c)
  have hzero (a : Z) (h : Z → ℕ) (hn : ¬ ∀ z, c z ≤ h z) :
      shiftedHistProb Q₀ m (c + histUnit a) h = 0 := by
    unfold shiftedHistProb
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    intro heq
    apply hn
    intro z
    have hz := congrFun heq z
    change c z + histUnit a z + seqHist y z = h z at hz
    omega
  have hshift (a : Z) (h : Z → ℕ) (hc : ∀ z, c z ≤ h z) :
      shiftedHistProb Q₀ m (c + histUnit a) h = shiftedHistProb Q₀ m (histUnit a) (h - c) := by
    unfold shiftedHistProb
    refine Finset.sum_congr rfl fun y _ => ?_
    have hiff : c + histUnit a + seqHist y = h ↔ histUnit a + seqHist y = h - c := by
      constructor <;> intro heq <;> funext z <;> have hz := congrFun heq z <;>
        have hcz := hc z <;> dsimp [Pi.add_apply, Pi.sub_apply] at hz ⊢ <;> omega
    simp only [hiff]
  have hsum_eq :
      (∑ h ∈ S, |shiftedHistProb Q₀ m (c + histUnit a₁) h -
        shiftedHistProb Q₀ m (c + histUnit a₂) h|) =
      ∑ h' ∈ S', |shiftedHistProb Q₀ m (histUnit a₁) h' -
        shiftedHistProb Q₀ m (histUnit a₂) h'| := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun h => ∀ z, c z ≤ h z)]
    have h2 : (∑ h ∈ S.filter (fun h => ¬ ∀ z, c z ≤ h z),
        |shiftedHistProb Q₀ m (c + histUnit a₁) h -
          shiftedHistProb Q₀ m (c + histUnit a₂) h|) = 0 := by
      refine Finset.sum_eq_zero fun h hh => ?_
      rw [Finset.mem_filter] at hh
      rw [hzero a₁ h hh.2, hzero a₂ h hh.2, sub_self, abs_zero]
    rw [h2, add_zero]
    refine Finset.sum_bij (fun h _ => h - c) ?_ ?_ ?_ ?_
    · intro h hh; exact Finset.mem_image_of_mem _ hh
    · intro h₁ hh₁ h₂ hh₂ heq
      rw [Finset.mem_filter] at hh₁ hh₂
      funext z
      have hz := congrFun heq z
      have h1 := hh₁.2 z; have h2 := hh₂.2 z
      dsimp [Pi.sub_apply] at hz
      omega
    · intro h' hh'
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hh'
      exact ⟨h, hh, rfl⟩
    · intro h hh
      rw [Finset.mem_filter] at hh
      rw [hshift a₁ h hh.2, hshift a₂ h hh.2]
  rw [hsum_eq]
  have htri : (∑ h' ∈ S', |shiftedHistProb Q₀ m (histUnit a₁) h' -
      shiftedHistProb Q₀ m (histUnit a₂) h'|) ≤
      (∑ h' ∈ S', |shiftedHistProb Q₀ m (histUnit a₁) h' - shiftedHistProb Q₀ (m + 1) 0 h'|) +
      (∑ h' ∈ S', |shiftedHistProb Q₀ m (histUnit a₂) h' - shiftedHistProb Q₀ (m + 1) 0 h'|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h' _ => ?_
    simpa [abs_sub_comm (shiftedHistProb Q₀ m (histUnit a₂) h')] using
      abs_sub_le (shiftedHistProb Q₀ m (histUnit a₁) h')
        (shiftedHistProb Q₀ (m + 1) 0 h') (shiftedHistProb Q₀ m (histUnit a₂) h')
  have hb1 := (shiftedHistProb_unit_l1_le Q₀ hQ₀ m a₁ S').trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hq a₁) (Nat.cast_nonneg _))))
  have hb2 := (shiftedHistProb_unit_l1_le Q₀ hQ₀ m a₂ S').trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hq a₂) (Nat.cast_nonneg _))))
  have h2sum : 1 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin) + 1 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin) =
      2 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin) := by ring
  linarith [htri, hb1, hb2, h2sum]

/-- Telescoping bound: for any two count vectors `a, b : Z → ℕ` of equal total weight,
`∑ h ∈ S, |P(I + a = h) - P(I + b = h)| ≤ (2 / √((m+1) qmin)) * ∑ z, (a z - b z)`. -/
theorem shiftedHistProb_l1_le (Q₀ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (qmin : ℝ) (hqmin : 0 < qmin) (hq : ∀ z, qmin ≤ Q₀.pmf z)
    (m : ℕ) (S : Finset (Z → ℕ)) :
    ∀ d : ℕ, ∀ a b : Z → ℕ, (∑ z, a z) = (∑ z, b z) →
      (∑ z, (a z - b z)) = d →
      ∑ h ∈ S, |shiftedHistProb Q₀ m a h - shiftedHistProb Q₀ m b h| ≤
        (d : ℝ) * (2 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin)) := by
  intro d
  induction d with
  | zero =>
    intro a b hsum hd
    have hle (z : Z) : a z ≤ b z := by
      have hz : a z - b z = 0 :=
        Finset.sum_eq_zero_iff.mp hd z (Finset.mem_univ z)
      omega
    have heq : a = b := by
      funext z
      by_contra hne
      have hlt : a z < b z := lt_of_le_of_ne (hle z) hne
      have hsum_lt : (∑ u, a u) < ∑ u, b u :=
        Finset.sum_lt_sum (fun u _ => hle u) ⟨z, Finset.mem_univ z, hlt⟩
      omega
    subst heq
    simp
  | succ d ih =>
    intro a b hsum hd
    have hex1 : ∃ z₁ : Z, b z₁ < a z₁ := by
      by_contra hall
      push_neg at hall
      have h0 : (∑ z, (a z - b z)) = 0 := Finset.sum_eq_zero fun z _ => Nat.sub_eq_zero_of_le (hall z)
      omega
    obtain ⟨z₁, hz₁⟩ := hex1
    have hex2 : ∃ z₂ : Z, a z₂ < b z₂ := by
      by_contra hall
      push_neg at hall
      have hsum_lt : (∑ z, b z) < ∑ z, a z :=
        Finset.sum_lt_sum (fun z _ => hall z) ⟨z₁, Finset.mem_univ z₁, hz₁⟩
      omega
    obtain ⟨z₂, hz₂⟩ := hex2
    have hne : z₁ ≠ z₂ := by rintro rfl; omega
    let c : Z → ℕ := fun z => if z = z₁ then a z - 1 else a z
    let a' : Z → ℕ := c + histUnit z₂
    have ha_eq : a = c + histUnit z₁ := by
      funext z
      dsimp [c, histUnit, Pi.add_apply]
      split_ifs with h1 <;> [subst h1; skip] <;> omega
    have ha'_sum : (∑ z, a' z) = ∑ z, b z := by
      rw [← hsum, ha_eq]
      have h1 : (∑ z, (c + histUnit z₂) z) = (∑ z, c z) + 1 := by
        simp [Pi.add_apply, histUnit, Finset.sum_add_distrib]
      have h2 : (∑ z, (c + histUnit z₁) z) = (∑ z, c z) + 1 := by
        simp [Pi.add_apply, histUnit, Finset.sum_add_distrib]
      exact h1.trans h2.symm
    have ha'_dist : (∑ z, (a' z - b z)) = d := by
      have hpoint (z : Z) : (a' z - b z) + (if z = z₁ then 1 else 0) = a z - b z := by
        dsimp [a', c, histUnit, Pi.add_apply]
        by_cases h1 : z = z₁
        · subst h1; simp only [↓reduceIte, hne, add_zero]; omega
        · by_cases h2 : z = z₂
          · subst h2; simp only [h1, ↓reduceIte, add_zero]; omega
          · simp [h1, h2]
      have htot := Finset.sum_congr rfl fun z (_ : z ∈ Finset.univ) => hpoint z
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ z₁), hd] at htot
      omega
    have htri :
        (∑ h ∈ S, |shiftedHistProb Q₀ m a h - shiftedHistProb Q₀ m b h|) ≤
        (∑ h ∈ S, |shiftedHistProb Q₀ m a h - shiftedHistProb Q₀ m a' h|) +
        (∑ h ∈ S, |shiftedHistProb Q₀ m a' h - shiftedHistProb Q₀ m b h|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun h _ => abs_sub_le _ _ _
    have hstep1 :
        (∑ h ∈ S, |shiftedHistProb Q₀ m a h - shiftedHistProb Q₀ m a' h|) ≤
        2 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin) := by
      rw [ha_eq]
      exact shiftedHistProb_transfer_le Q₀ hQ₀ qmin hqmin hq m c z₁ z₂ S
    have hstep2 := ih a' b ha'_sum ha'_dist
    rw [Nat.cast_succ]
    have hring : ((d : ℝ) + 1) * (2 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin)) =
        (d : ℝ) * (2 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin)) +
          2 / Real.sqrt (((m + 1 : ℕ) : ℝ) * qmin) := by ring
    linarith [htri, hstep1, hstep2, hring]

/-- Expected `L¹` histogram distance between two i.i.d. `Q₁^w` draws is at most `|Z| √w`. -/
theorem expected_hist_sub_le (Q₁ : ProbDist Z) (w : ℕ) :
    ∑ x : Fin w → Z, ∑ y : Fin w → Z,
      (iidDist Q₁ w).pmf x * (iidDist Q₁ w).pmf y *
        (∑ a : Z, ((seqHist x a - seqHist y a : ℕ) : ℝ)) ≤
      (Fintype.card Z : ℝ) * Real.sqrt w := by
  let P := iidDist Q₁ w
  have hle_abs (a : Z) (x y : Fin w → Z) :
      ((seqHist x a - seqHist y a : ℕ) : ℝ) ≤
        |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| + |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a| := by
    have h1 : ((seqHist x a - seqHist y a : ℕ) : ℝ) ≤ |(seqHist x a : ℝ) - (seqHist y a : ℝ)| := by
      by_cases h : seqHist y a ≤ seqHist x a
      · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
        exact abs_nonneg _
    exact h1.trans (by
      simpa [abs_sub_comm ((seqHist y a : ℝ))] using
        abs_sub_le (seqHist x a : ℝ) ((w : ℝ) * Q₁.pmf a) (seqHist y a : ℝ))
  have hcoord (a : Z) :
      finiteMean P (fun x => |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a|) ≤ Real.sqrt w / 2 := by
    refine (finiteMean_abs_le_sqrt P _).trans ?_
    let ind (z : Z) : ℝ := if z = a then 1 else 0
    have hind_mean : finiteMean Q₁ ind = Q₁.pmf a := by
      unfold finiteMean ind; simp
    have hind_var : finiteVariance Q₁ ind = Q₁.pmf a * (1 - Q₁.pmf a) := by
      unfold finiteVariance
      rw [hind_mean]
      unfold finiteMean
      have hsq (z : Z) : Q₁.pmf z * (ind z - Q₁.pmf a) ^ 2 =
          Q₁.pmf z * ind z - 2 * Q₁.pmf a * (Q₁.pmf z * ind z) + (Q₁.pmf a) ^ 2 * Q₁.pmf z := by
        unfold ind; split_ifs <;> ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Q₁.sum_one]
      have hs : (∑ z, Q₁.pmf z * ind z) = Q₁.pmf a := hind_mean
      rw [hs]; ring
    have hseq_eq (x : Fin w → Z) : (seqHist x a : ℝ) = ∑ j : Fin w, ind (x j) := by
      unfold seqHist ind
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hmean_eq : (w : ℝ) * Q₁.pmf a = finiteMean P (fun x => ∑ j : Fin w, ind (x j)) := by
      rw [finiteMean_iid_sum, hind_mean]
    have hvar_eq : finiteMean P (fun x => ((seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a) ^ 2) =
        (w : ℝ) * (Q₁.pmf a * (1 - Q₁.pmf a)) := by
      simp_rw [hseq_eq, hmean_eq]
      exact (finiteVariance_iid_sum Q₁ ind w).trans (by rw [hind_var])
    rw [hvar_eq]
    have hq4 : Q₁.pmf a * (1 - Q₁.pmf a) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Q₁.pmf a - 1 / 2)]
    have hle : (w : ℝ) * (Q₁.pmf a * (1 - Q₁.pmf a)) ≤ (w : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_left hq4 (Nat.cast_nonneg w)
      linarith
    calc
      Real.sqrt ((w : ℝ) * (Q₁.pmf a * (1 - Q₁.pmf a)))
          ≤ Real.sqrt ((w : ℝ) / 4) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt w / 2 := by rw [Real.sqrt_div (Nat.cast_nonneg w), show Real.sqrt 4 = 2 by norm_num]
  have hbound (x y : Fin w → Z) :
      P.pmf x * P.pmf y * (∑ a : Z, ((seqHist x a - seqHist y a : ℕ) : ℝ)) ≤
      ∑ a : Z, (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
        P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hle_abs a x y) (mul_nonneg (P.nonneg x) (P.nonneg y))
  calc
    ∑ x : Fin w → Z, ∑ y : Fin w → Z,
        P.pmf x * P.pmf y * (∑ a : Z, ((seqHist x a - seqHist y a : ℕ) : ℝ))
        ≤ ∑ x : Fin w → Z, ∑ y : Fin w → Z, ∑ a : Z,
            (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
             P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hbound x y
    _ = ∑ a : Z, ∑ x : Fin w → Z, ∑ y : Fin w → Z,
            (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
             P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|) := by
          have h1 : ∀ x : Fin w → Z,
              (∑ y : Fin w → Z, ∑ a : Z,
                (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
                 P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|)) =
              ∑ a : Z, ∑ y : Fin w → Z,
                (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
                 P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|) :=
            fun x => Finset.sum_comm
          simp_rw [h1]
          exact Finset.sum_comm
    _ ≤ (Fintype.card Z : ℝ) * Real.sqrt w := by
          have hsum_a (a : Z) :
              (∑ x : Fin w → Z, ∑ y : Fin w → Z,
                (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
                 P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|)) ≤ Real.sqrt w := by
            have hsplit :
                (∑ x : Fin w → Z, ∑ y : Fin w → Z,
                  (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
                   P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|)) =
                2 * finiteMean P (fun x => |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a|) := by
              simp_rw [Finset.sum_add_distrib]
              have hA : (∑ x : Fin w → Z, ∑ y : Fin w → Z,
                  P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a|) =
                  finiteMean P (fun x => |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a|) := by
                unfold finiteMean
                refine Finset.sum_congr rfl fun x _ => ?_
                have hrw (y : Fin w → Z) :
                    P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| =
                    P.pmf y * (P.pmf x * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a|) := by ring
                simp_rw [hrw, ← Finset.sum_mul, P.sum_one, one_mul]
              have hB : (∑ x : Fin w → Z, ∑ y : Fin w → Z,
                  P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|) =
                  finiteMean P (fun y => |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|) := by
                unfold finiteMean
                simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, P.sum_one, one_mul]
              rw [hA, hB]; ring
            rw [hsplit]
            linarith [hcoord a]
          calc
            (∑ a : Z, ∑ x : Fin w → Z, ∑ y : Fin w → Z,
                (P.pmf x * P.pmf y * |(seqHist x a : ℝ) - (w : ℝ) * Q₁.pmf a| +
                 P.pmf x * P.pmf y * |(seqHist y a : ℝ) - (w : ℝ) * Q₁.pmf a|))
                ≤ ∑ _ : Z, Real.sqrt w := Finset.sum_le_sum fun a _ => hsum_a a
            _ = (Fintype.card Z : ℝ) * Real.sqrt w := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Decompose the histogram fiber sum of a fixed-support law into `Fin w → Z` and `Fin (n-w) → Z`. -/
theorem shell_fiber_eq_conv (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    {n w : ℕ} (hw : w ≤ n) (S : ShellWord n w) (P : ℝ → Prop) (h : Z → ℕ) :
    (∑ z : Fin n → Z,
      if seqHist z = h ∧ P (wordLikelihood Q₀ Q₁ S z)
      then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0) =
    ∑ x : Fin w → Z,
      (if P (activeWordLikelihood Q₀ Q₁ x) then (iidDist Q₁ w).pmf x else 0) *
        shiftedHistProb Q₀ (n - w) (seqHist x) h := by
  -- Build equivalence `Fin n ≃ Fin w ⊕ Fin (n - w)` mapping `S.val` to `Fin w`
  have hcS : Fintype.card {i : Fin n // i ∈ S.val} = w := by
    rw [Fintype.card_coe]; exact (mem_powersetCard.mp S.property).2
  have hcSc : Fintype.card {i : Fin n // i ∉ S.val} = n - w := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcS]
  let eS : {i : Fin n // i ∈ S.val} ≃ Fin w := Fintype.equivFinOfCardEq hcS
  let eSc : {i : Fin n // i ∉ S.val} ≃ Fin (n - w) := Fintype.equivFinOfCardEq hcSc
  let e : Fin n ≃ Fin w ⊕ Fin (n - w) :=
    (Equiv.sumCompl (· ∈ S.val)).symm.trans (Equiv.sumCongr eS eSc)
  let Φ : (Fin n → Z) ≃ (Fin w → Z) × (Fin (n - w) → Z) :=
    (Equiv.arrowCongr e (Equiv.refl Z)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hΦ_inv (p : (Fin w → Z) × (Fin (n - w) → Z)) (i : Fin n) :
      Φ.symm p i = Sum.elim p.1 p.2 (e i) := rfl
  have hhist (p : (Fin w → Z) × (Fin (n - w) → Z)) :
      seqHist (Φ.symm p) = seqHist p.1 + seqHist p.2 := by
    funext a
    change (Finset.univ.filter fun i : Fin n => Sum.elim p.1 p.2 (e i) = a).card =
      (Finset.univ.filter fun j : Fin w => p.1 j = a).card +
      (Finset.univ.filter fun j : Fin (n - w) => p.2 j = a).card
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    rw [Fintype.sum_equiv e _ (fun s => if Sum.elim p.1 p.2 s = a then (1 : ℕ) else 0) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    rfl
  have hmem (i : Fin n) : i ∈ S.val ↔ (e i).isLeft := by
    change i ∈ S.val ↔ (Equiv.sumCongr eS eSc ((Equiv.sumCompl (· ∈ S.val)).symm i)).isLeft
    by_cases hi : i ∈ S.val
    · simp [hi, Equiv.sumCompl_symm_apply_of_pos hi]
    · simp [hi, Equiv.sumCompl_symm_apply_of_neg hi]
  have hlik (p : (Fin w → Z) × (Fin (n - w) → Z)) :
      wordLikelihood Q₀ Q₁ S (Φ.symm p) = activeWordLikelihood Q₀ Q₁ p.1 := by
    unfold wordLikelihood activeWordLikelihood
    refine Finset.prod_bij (fun i hi => eS ⟨i, hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ h1 i₂ h2 heq
      exact congrArg Subtype.val (eS.injective heq)
    · intro j _
      exact ⟨(eS.symm j).val, (eS.symm j).property, eS.apply_symm_apply j⟩
    · intro i hi
      have hei : e i = Sum.inl (eS ⟨i, hi⟩) := by
        change Equiv.sumCongr eS eSc ((Equiv.sumCompl (· ∈ S.val)).symm i) = _
        rw [Equiv.sumCompl_symm_apply_of_pos hi]; rfl
      simp [hΦ_inv, hei]
  have hprod (p : (Fin w → Z) × (Fin (n - w) → Z)) :
      (∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (Φ.symm p i)) =
        (iidDist Q₁ w).pmf p.1 * (iidDist Q₀ (n - w)).pmf p.2 := by
    have hpt (i : Fin n) : (if i ∈ S.val then Q₁ else Q₀).pmf (Φ.symm p i) =
        (if (e i).isLeft then Q₁ else Q₀).pmf (Sum.elim p.1 p.2 (e i)) := by
      by_cases hi : i ∈ S.val
      · have hl : (e i).isLeft = true := (hmem i).mp hi
        simp [hi, hl, hΦ_inv]
      · have hl : (e i).isLeft = false := by
          cases h : (e i).isLeft
          · rfl
          · exact (hi ((hmem i).mpr h)).elim
        simp [hi, hl, hΦ_inv]
    simp_rw [hpt]
    rw [Fintype.prod_equiv e (fun i => (if (e i).isLeft then Q₁ else Q₀).pmf (Sum.elim p.1 p.2 (e i)))
      (fun s => (if s.isLeft then Q₁ else Q₀).pmf (Sum.elim p.1 p.2 s)) (fun _ => rfl)]
    rw [Fintype.prod_sum_type]
    rfl
  rw [← Fintype.sum_equiv Φ.symm (fun p => if seqHist (Φ.symm p) = h ∧ P (wordLikelihood Q₀ Q₁ S (Φ.symm p))
      then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (Φ.symm p i) else 0)
      (fun z => if seqHist z = h ∧ P (wordLikelihood Q₀ Q₁ S z)
      then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold shiftedHistProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hhist (x, y), hlik (x, y), hprod (x, y)]
  by_cases h1 : seqHist x + seqHist y = h <;> by_cases h2 : P (activeWordLikelihood Q₀ Q₁ x) <;>
    simp [h1, h2]

/-- Substep 2a (Histogram transfer):
`∑ z, |N(z) l_0(z) - p_0 F_w(z)| ≤ (2 |Z| / √qmin) * √(w / (n - w + 1))`. -/
theorem fixedCutoff_l1_shell_le (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (qmin : ℝ) (hqmin : 0 < qmin) (hq : ∀ z, qmin ≤ Q₀.pmf z)
    {n w : ℕ} (hw : w ≤ n) (m₀ : ℝ) :
    ∑ z : Fin n → Z,
      |fixedCutoffMass Q₀ Q₁ w m₀ z - fixedCutoffTotalMass Q₀ Q₁ w m₀ * (binaryShell Q₀ Q₁ hw).pmf z| ≤
    (2 * (Fintype.card Z : ℝ) / Real.sqrt qmin) * Real.sqrt ((w : ℝ) / ((n - w + 1 : ℕ) : ℝ)) := by
  let μ₁ (z : Fin n → Z) := fixedCutoffMass Q₀ Q₁ w m₀ z
  let μ₂ (z : Fin n → Z) := fixedCutoffTotalMass Q₀ Q₁ w m₀ * (binaryShell Q₀ Q₁ hw).pmf z
  have hperm_lik (S : ShellWord n w) (σ : Equiv.Perm (Fin n)) (z : Fin n → Z) :
      wordLikelihood Q₀ Q₁ S (z ∘ σ) = wordLikelihood Q₀ Q₁ (keylessSupport S σ.symm) z := by
    unfold wordLikelihood keylessSupport
    simp only [Equiv.symm_symm, Finset.prod_map, Function.comp_apply, Equiv.coe_toEmbedding]
  have hperm1 (z : Fin n → Z) (σ : Equiv.Perm (Fin n)) : μ₁ (z ∘ σ) = μ₁ z := by
    unfold μ₁ fixedCutoffMass fixedCutoffDensity iidDist
    dsimp only
    have hp : (∏ i : Fin n, Q₀.pmf ((z ∘ σ) i)) = ∏ i : Fin n, Q₀.pmf (z i) :=
      Fintype.prod_equiv σ _ _ fun _ => rfl
    rw [hp]
    congr 2
    let e : ShellWord n w ≃ ShellWord n w :=
      { toFun := fun S => keylessSupport S σ.symm
        invFun := fun S => keylessSupport S σ
        left_inv := fun S => by
          apply Subtype.ext; ext i; simp [keylessSupport, Finset.mem_map_equiv]
        right_inv := fun S => by
          apply Subtype.ext; ext i; simp [keylessSupport, Finset.mem_map_equiv] }
    exact Fintype.sum_equiv e _ _ fun S => by rw [hperm_lik S σ z]; rfl
  have hperm2 (z : Fin n → Z) (σ : Equiv.Perm (Fin n)) : μ₂ (z ∘ σ) = μ₂ z := by
    unfold μ₂ binaryShell
    dsimp only
    congr 2
    let e : ShellWord n w ≃ ShellWord n w :=
      { toFun := fun S => keylessSupport S σ.symm
        invFun := fun S => keylessSupport S σ
        left_inv := fun S => by
          apply Subtype.ext; ext i; simp [keylessSupport, Finset.mem_map_equiv]
        right_inv := fun S => by
          apply Subtype.ext; ext i; simp [keylessSupport, Finset.mem_map_equiv] }
    rw [← Finset.sum_coe_sort (powersetCard w (Finset.univ : Finset (Fin n))),
      ← Finset.sum_coe_sort (powersetCard w (Finset.univ : Finset (Fin n)))]
    refine Fintype.sum_equiv e _ _ fun S => ?_
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    change (if i ∈ S.val then Q₁ else Q₀).pmf (z (σ i)) =
      (if σ i ∈ (keylessSupport S σ.symm).val then Q₁ else Q₀).pmf (z (σ i))
    simp [keylessSupport, Finset.mem_map_equiv]
  -- Group by histogram `h ∈ Finset.univ.image seqHist`
  let Hset : Finset (Z → ℕ) := Finset.univ.image (seqHist (k := n))
  have hgroup :
      (∑ z : Fin n → Z, |μ₁ z - μ₂ z|) =
      ∑ h ∈ Hset, |(∑ z : Fin n → Z, if seqHist z = h then μ₁ z else 0) -
        (∑ z : Fin n → Z, if seqHist z = h then μ₂ z else 0)| := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := seqHist (k := n)) (t := Hset)
      (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ z))]
    refine Finset.sum_congr rfl fun h hh => ?_
    obtain ⟨z₀, _, hz₀⟩ := Finset.mem_image.mp hh
    have hconst (z : Fin n → Z) (hz : seqHist z = h) : μ₁ z - μ₂ z = μ₁ z₀ - μ₂ z₀ := by
      obtain ⟨σ, rfl⟩ := exists_perm_of_seqHist_eq (hz₀.trans hz.symm)
      rw [hperm1, hperm2]
    have h1 : (∑ z ∈ Finset.univ.filter (fun z => seqHist z = h), |μ₁ z - μ₂ z|) =
        ((Finset.univ.filter (fun z : Fin n → Z => seqHist z = h)).card : ℝ) * |μ₁ z₀ - μ₂ z₀| := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hconst z (Finset.mem_filter.mp hz).2]
    have h2 : (∑ z : Fin n → Z, if seqHist z = h then μ₁ z else 0) -
        (∑ z : Fin n → Z, if seqHist z = h then μ₂ z else 0) =
        ((Finset.univ.filter (fun z : Fin n → Z => seqHist z = h)).card : ℝ) * (μ₁ z₀ - μ₂ z₀) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_ite : (∑ z : Fin n → Z, ((if seqHist z = h then μ₁ z else 0) -
            (if seqHist z = h then μ₂ z else 0))) =
          ∑ z : Fin n → Z, if seqHist z = h then μ₁ z - μ₂ z else 0 :=
        Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [hsub_ite, ← Finset.sum_filter]
      have : (∑ z ∈ Finset.univ.filter (fun z : Fin n → Z => seqHist z = h), (μ₁ z - μ₂ z)) =
          ∑ _ ∈ Finset.univ.filter (fun z : Fin n → Z => seqHist z = h), (μ₁ z₀ - μ₂ z₀) :=
        Finset.sum_congr rfl fun z hz => hconst z (Finset.mem_filter.mp hz).2
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [hgroup]
  have hchoose : (0 : ℝ) < (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos hw
  -- Express both histogram fiber sums via `shiftedHistProb`
  have hfib1 (h : Z → ℕ) :
      (∑ z : Fin n → Z, if seqHist z = h then μ₁ z else 0) =
      ∑ x : Fin w → Z, (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
        shiftedHistProb Q₀ (n - w) (seqHist x) h := by
    have hpoint (z : Fin n → Z) :
        μ₁ z = (∑ S : ShellWord n w, if wordLikelihood Q₀ Q₁ S z ≤ Real.exp m₀
          then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0) / (n.choose w : ℝ) := by
      unfold μ₁ fixedCutoffMass fixedCutoffDensity
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · unfold iidDist wordLikelihood
        dsimp only
        rw [← Finset.prod_ite_mem_eq S.val, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S.val
        · simp [hi, mul_div_cancel₀ _ (hQ₀ (z i)).ne']
        · simp [hi]
      · simp
    have hpull : (∑ z : Fin n → Z, if seqHist z = h then μ₁ z else 0) =
        (∑ z : Fin n → Z, if seqHist z = h then
          ∑ S : ShellWord n w, if wordLikelihood Q₀ Q₁ S z ≤ Real.exp m₀
            then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0 else 0) /
          (n.choose w : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hpoint z]; split_ifs <;> simp
    rw [hpull, div_eq_iff hchoose.ne']
    have hswap :
        (∑ z : Fin n → Z, if seqHist z = h then
          ∑ S : ShellWord n w, if wordLikelihood Q₀ Q₁ S z ≤ Real.exp m₀
            then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0 else 0) =
        ∑ S : ShellWord n w, ∑ z : Fin n → Z,
          if seqHist z = h ∧ wordLikelihood Q₀ Q₁ S z ≤ Real.exp m₀
          then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : seqHist z = h <;> simp [hz]
    rw [hswap]
    simp_rw [shell_fiber_eq_conv Q₀ Q₁ hQ₀ hw _ (fun t => t ≤ Real.exp m₀) h]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, binarySupports_card, nsmul_eq_mul, mul_comm]
  have hfib2 (h : Z → ℕ) :
      (∑ z : Fin n → Z, if seqHist z = h then μ₂ z else 0) =
      fixedCutoffTotalMass Q₀ Q₁ w m₀ *
        ∑ y : Fin w → Z, (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist y) h := by
    have hsh :
        (∑ z : Fin n → Z, if seqHist z = h then (binaryShell Q₀ Q₁ hw).pmf z else 0) =
        ∑ y : Fin w → Z, (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist y) h := by
      unfold binaryShell
      dsimp only
      have hpull : (∑ z : Fin n → Z, if seqHist z = h then
            (∑ S ∈ powersetCard w (Finset.univ : Finset (Fin n)),
              ∏ i : Fin n, (if i ∈ S then Q₁ else Q₀).pmf (z i)) / (n.choose w : ℝ) else 0) =
          (∑ z : Fin n → Z, if seqHist z = h then
            ∑ S ∈ powersetCard w (Finset.univ : Finset (Fin n)),
              ∏ i : Fin n, (if i ∈ S then Q₁ else Q₀).pmf (z i) else 0) / (n.choose w : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      rw [hpull, div_eq_iff hchoose.ne']
      have hswap :
          (∑ z : Fin n → Z, if seqHist z = h then
            ∑ S ∈ powersetCard w (Finset.univ : Finset (Fin n)),
              ∏ i : Fin n, (if i ∈ S then Q₁ else Q₀).pmf (z i) else 0) =
          ∑ S : ShellWord n w, ∑ z : Fin n → Z,
            if seqHist z = h ∧ True
            then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0 := by
        have hstep (z : Fin n → Z) :
            (if seqHist z = h then
              ∑ S ∈ powersetCard w (Finset.univ : Finset (Fin n)),
                ∏ i : Fin n, (if i ∈ S then Q₁ else Q₀).pmf (z i) else 0) =
            ∑ S : ShellWord n w,
              if seqHist z = h ∧ True
              then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0 := by
          by_cases hz : seqHist z = h
          · simp only [hz, ite_true, true_and]
            exact (Finset.sum_coe_sort (powersetCard w (Finset.univ : Finset (Fin n)))
              (fun S => ∏ i : Fin n, (if i ∈ S then Q₁ else Q₀).pmf (z i))).symm
          · simp [hz]
        simp_rw [hstep]
        rw [Finset.sum_comm]
      rw [hswap]
      have hconv (S : ShellWord n w) :
          (∑ z : Fin n → Z, if seqHist z = h ∧ True
            then ∏ i : Fin n, (if i ∈ S.val then Q₁ else Q₀).pmf (z i) else 0) =
          ∑ y : Fin w → Z, (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist y) h := by
        simpa using shell_fiber_eq_conv Q₀ Q₁ hQ₀ hw S (fun _ => True) h
      simp_rw [hconv]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, binarySupports_card, nsmul_eq_mul, mul_comm]
    unfold μ₂
    have hmul : (∑ z : Fin n → Z, if seqHist z = h then
          fixedCutoffTotalMass Q₀ Q₁ w m₀ * (binaryShell Q₀ Q₁ hw).pmf z else 0) =
        fixedCutoffTotalMass Q₀ Q₁ w m₀ *
          ∑ z : Fin n → Z, if seqHist z = h then (binaryShell Q₀ Q₁ hw).pmf z else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [hmul, hsh]
  simp_rw [hfib1, hfib2]
  -- Combine via triangle inequality into `∑ x, ∑ y, Q₁^w(x) Q₁^w(y) * ∑ h, |shiftedHistProb x h - shiftedHistProb y h|`
  have hdiff (h : Z → ℕ) :
      |(∑ x : Fin w → Z, (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
          shiftedHistProb Q₀ (n - w) (seqHist x) h) -
        fixedCutoffTotalMass Q₀ Q₁ w m₀ *
          ∑ y : Fin w → Z, (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist y) h| ≤
      ∑ x : Fin w → Z, ∑ y : Fin w → Z, (iidDist Q₁ w).pmf x * (iidDist Q₁ w).pmf y *
        |shiftedHistProb Q₀ (n - w) (seqHist x) h - shiftedHistProb Q₀ (n - w) (seqHist y) h| := by
    have heq :
        (∑ x : Fin w → Z, (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
          shiftedHistProb Q₀ (n - w) (seqHist x) h) -
        fixedCutoffTotalMass Q₀ Q₁ w m₀ *
          ∑ y : Fin w → Z, (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist y) h =
        ∑ x : Fin w → Z, ∑ y : Fin w → Z,
          (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
            (iidDist Q₁ w).pmf y *
            (shiftedHistProb Q₀ (n - w) (seqHist x) h - shiftedHistProb Q₀ (n - w) (seqHist y) h) := by
      unfold fixedCutoffTotalMass
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hs1 : (∑ x : Fin w → Z, ∑ y : Fin w → Z,
            (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
              (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist x) h) =
          ∑ x : Fin w → Z, (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
            shiftedHistProb Q₀ (n - w) (seqHist x) h := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : (∑ y : Fin w → Z,
            (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
              (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist x) h) =
            (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
              shiftedHistProb Q₀ (n - w) (seqHist x) h * ∑ y : Fin w → Z, (iidDist Q₁ w).pmf y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [this, (iidDist Q₁ w).sum_one, mul_one]
      have hs2 : (∑ x : Fin w → Z, ∑ y : Fin w → Z,
            (if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
              (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist y) h) =
          (∑ x : Fin w → Z, if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0) *
            ∑ y : Fin w → Z, (iidDist Q₁ w).pmf y * shiftedHistProb Q₀ (n - w) (seqHist y) h := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hs1, hs2]
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (ProbDist.nonneg _ y)]
    have hite : |if activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ then (iidDist Q₁ w).pmf x else 0| ≤
        (iidDist Q₁ w).pmf x := by
      split_ifs
      · rw [abs_of_nonneg (ProbDist.nonneg _ x)]
      · rw [abs_zero]; exact ProbDist.nonneg _ x
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hite (ProbDist.nonneg _ y)) (abs_nonneg _)
  calc
    ∑ h ∈ Hset, _ ≤ ∑ h ∈ Hset, ∑ x : Fin w → Z, ∑ y : Fin w → Z,
        (iidDist Q₁ w).pmf x * (iidDist Q₁ w).pmf y *
          |shiftedHistProb Q₀ (n - w) (seqHist x) h - shiftedHistProb Q₀ (n - w) (seqHist y) h| :=
      Finset.sum_le_sum fun h _ => hdiff h
    _ = ∑ x : Fin w → Z, ∑ y : Fin w → Z,
        (iidDist Q₁ w).pmf x * (iidDist Q₁ w).pmf y *
          ∑ h ∈ Hset, |shiftedHistProb Q₀ (n - w) (seqHist x) h - shiftedHistProb Q₀ (n - w) (seqHist y) h| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ x : Fin w → Z, ∑ y : Fin w → Z,
        (iidDist Q₁ w).pmf x * (iidDist Q₁ w).pmf y *
          ((∑ a : Z, ((seqHist x a - seqHist y a : ℕ) : ℝ)) *
            (2 / Real.sqrt (((n - w + 1 : ℕ) : ℝ) * qmin))) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ProbDist.nonneg _ x) (ProbDist.nonneg _ y))
      have htel := shiftedHistProb_l1_le Q₀ hQ₀ qmin hqmin hq (n - w) Hset
        (∑ a : Z, (seqHist x a - seqHist y a)) (seqHist x) (seqHist y)
        ((seqHist_sum x).trans (seqHist_sum y).symm) rfl
      simpa only [Nat.cast_sum] using htel
    _ = (∑ x : Fin w → Z, ∑ y : Fin w → Z,
          (iidDist Q₁ w).pmf x * (iidDist Q₁ w).pmf y *
            (∑ a : Z, ((seqHist x a - seqHist y a : ℕ) : ℝ))) *
          (2 / Real.sqrt (((n - w + 1 : ℕ) : ℝ) * qmin)) := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ ≤ ((Fintype.card Z : ℝ) * Real.sqrt w) *
          (2 / Real.sqrt (((n - w + 1 : ℕ) : ℝ) * qmin)) :=
      mul_le_mul_of_nonneg_right (expected_hist_sub_le Q₁ w) (by positivity)
    _ = (2 * (Fintype.card Z : ℝ) / Real.sqrt qmin) *
          Real.sqrt ((w : ℝ) / ((n - w + 1 : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
      ring

end

open Lean in
run_cmd do
  for decl in [``seqHist_sum, ``seqHist_comp_perm, ``exists_perm_of_seqHist_eq,
      ``shiftedHistProb_unit_identity, ``shiftedHistProb_unit_l1_le,
      ``shiftedHistProb_transfer_le, ``shiftedHistProb_l1_le,
      ``expected_hist_sub_le, ``shell_fiber_eq_conv, ``fixedCutoff_l1_shell_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
