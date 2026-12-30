import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageDV

/-! Exact finite KL comparison with a padded shell. The same mixture as in
the coding construction is least detectable under the weight-tail constraint. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

variable {Z : Type*} [Fintype Z] {n w : ℕ} {μ a : ℝ}

def paddedLaw (N F : ProbDist Z) (hm : μ ∈ Set.Icc (0:ℝ) 1) : ProbDist Z where
  pmf z := (1-μ)*N.pmf z + μ*F.pmf z
  nonneg z := add_nonneg (mul_nonneg (sub_nonneg.mpr hm.2) (N.nonneg z))
    (mul_nonneg hm.1 (F.nonneg z))
  sum_one := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, N.sum_one, F.sum_one]; ring

def paddedShell (W : DMC Bool Z) (hw : w ≤ n) (hm : μ ∈ Set.Ioo (0:ℝ) 1) :=
  paddedLaw (iidDist (dmcRow W false) n) (binaryShell (dmcRow W false) (dmcRow W true) hw)
    ⟨hm.1.le, hm.2.le⟩

def paddedRatio (W : DMC Bool Z) (hw : w ≤ n) (μ : ℝ) (z : Fin n → Z) : ℝ :=
  1 - μ + μ * ((binaryShell (dmcRow W false) (dmcRow W true) hw).pmf z /
    (iidDist (dmcRow W false) n).pmf z)

theorem paddedRatio_pos (W : DMC Bool Z) (hw : w ≤ n)
    (hm : μ ∈ Set.Ioo (0:ℝ) 1) (z : Fin n → Z) :
    0 < paddedRatio W hw μ z :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hm.2)
    (mul_nonneg hm.1.le (div_nonneg ((binaryShell _ _ hw).nonneg z) ((iidDist _ n).nonneg z)))

theorem paddedLog_symmetric (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (hw : w ≤ n) (μ : ℝ) (σ : Equiv.Perm (Fin n)) (y : Fin n → Z) :
    log (paddedRatio W hw μ (y ∘ σ)) = log (paddedRatio W hw μ y) := by
  unfold paddedRatio
  simp only [binaryShell_density (dmcRow W false) (dmcRow W true) h₀ hw]
  have hp := powersetCard_map σ.toEmbedding w univ
  rw [map_univ_equiv] at hp
  have he (f : Fin n → ℝ) :
      (∑ S ∈ powersetCard w univ, ∏ i ∈ S, f (σ i)) =
      ∑ S ∈ powersetCard w univ, ∏ i ∈ S, f i := by
    conv_rhs => rw [hp, sum_map]
    exact sum_congr rfl fun S _ => (prod_map S σ.toEmbedding f).symm
  simp only [Function.comp_apply]
  rw [he (fun i => (dmcRow W true).pmf (y i) / (dmcRow W false).pmf (y i))]

theorem paddedLog_shell_mono (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (hw : w ≤ n) (hm : μ ∈ Set.Ioo (0:ℝ) 1) {j k : ℕ} (hwk : j ≤ k) (hk : k ≤ n) :
    let T := fun z => log (paddedRatio W hw μ z)
    shellPower W T j ≤ shellPower W T k := by
  intro T
  have hmono (i : Fin n) (z : Fin n → Z) (x y : Z)
      (h : W.trans true x / W.trans false x ≤ W.trans true y / W.trans false y) :
      T (Function.update z i x) ≤ T (Function.update z i y) := by
    apply log_le_log (paddedRatio_pos W hw hm _)
    unfold paddedRatio
    simp only [binaryShell_density (dmcRow W false) (dmcRow W true) h₀ hw]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hm.1.le
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun S _ => Finset.prod_le_prod₀ (fun l _ =>
      div_nonneg ((dmcRow W true).nonneg _) ((dmcRow W false).nonneg _)) ?_
    intro l _
    by_cases hl : l = i
    · subst l; simpa only [Function.update_self, dmcRow] using h
    · simp [Function.update, hl]
  have hsym := paddedLog_symmetric W h₀ hw μ
  induction k, hwk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    obtain ⟨S, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
      (by simpa using (show k ≤ n by omega))
    have hc : 0 < Sᶜ.card := by rw [card_compl, Fintype.card_fin, hs]; omega
    obtain ⟨i, hi⟩ := card_pos.mp hc
    have h := flip_power_mono W h₀ T hmono S i
    rw [shellPower_word W T hsym S hs, shellPower_word W T hsym (insert i S)
      (show (insert i S).card = k+1 by rw [card_insert_of_notMem (mem_compl.mp hi), hs])] at h
    exact (ih (by omega)).trans h

/-- Exact KL lower bound for any (possibly nonuniform) encoder distribution. -/
theorem paddedShell_kl_le {A : Type*} [Fintype A] (W : DMC Bool Z)
    (h₀ : ∀ z, 0 < W.trans false z) (hm : μ ∈ Set.Ioo (0:ℝ) 1)
    (ρ : ProbDist A) (enc : A → Fin n → Bool) (J : Finset A)
    (hw : w ≤ n) (hmass : μ ≤ ∑ i ∈ J, ρ.pmf i)
    (hweight : ∀ i ∈ J, w ≤ binaryWeight (enc i)) :
    klNats (paddedShell W hw hm) (iidDist (dmcRow W false) n) ≤
      klNats (codebookWardenLaw W ρ enc) (iidDist (dmcRow W false) n) := by
  classical
  let N := iidDist (dmcRow W false) n
  let F := binaryShell (dmcRow W false) (dmcRow W true) hw
  let P := paddedShell W hw hm
  let T := fun z => log (paddedRatio W hw μ z)
  have hn (z : Fin n → Z) : 0 < N.pmf z := Finset.prod_pos (s := univ) fun i _ => h₀ (z i)
  have heq (z : Fin n → Z) : N.pmf z * paddedRatio W hw μ z = P.pmf z := by
    change N.pmf z * (1-μ+μ*(F.pmf z/N.pmf z)) = (1-μ)*N.pmf z + μ*F.pmf z
    field_simp [(hn z).ne']
    <;> ring
  have hdv := average_dv (codebookWardenLaw W ρ enc) N hn (paddedRatio W hw μ)
    (paddedRatio_pos W hw hm)
  have hnorm : finiteMean N (paddedRatio W hw μ) = 1 := by
    unfold finiteMean
    simp_rw [heq, P.sum_one]
  rw [hnorm, log_one, sub_zero] at hdv
  have hkl : klNats P N = finiteMean P T := by
    rw [klNats_eq_sum]
    apply sum_congr rfl
    intro z _
    have hp : 0 < P.pmf z := heq z ▸ mul_pos (hn z) (paddedRatio_pos W hw hm z)
    rw [ite_eq_right (not_le.mpr hp), ← heq z, mul_div_cancel_left₀ _ (hn z).ne']
  have hzero : shellPower W T 0 = finiteMean N T := by
    rw [← shellPower_word W T (paddedLog_symmetric W h₀ hw μ) ∅ card_empty]
    simp only [wordMass, notMem_empty, decide_false]
    rfl
  have hmassKL : klNats P N = (1-μ)*shellPower W T 0 + μ*shellPower W T w := by
    rw [hkl, hzero, shellPower, dite_eq_left hw]
    change (∑ z, ((1-μ)*N.pmf z + μ*F.pmf z)*T z) =
      (1-μ)*(∑ z, N.pmf z*T z) + μ*(∑ z, F.pmf z*T z)
    simp only [add_mul, mul_assoc, sum_add_distrib, mul_sum]
  rw [hmassKL]
  refine le_trans ?_ hdv
  let b := shellPower W T 0
  let d := shellPower W T w - b
  have hd : 0 ≤ d := sub_nonneg.mpr (paddedLog_shell_mono W h₀ hw hm (Nat.zero_le _) hw)
  have hpoint (i : A) : ρ.pmf i * b + (if i ∈ J then ρ.pmf i * d else 0) ≤
      ρ.pmf i * ∑ y, (W.power n).trans (enc i) y * T y := by
    let S := univ.filter fun j => enc i j = true
    have hcard : S.card = binaryWeight (enc i) := by rw [binaryWeight, Fintype.card_subtype]
    have hk : binaryWeight (enc i) ≤ n := by simpa [hcard] using card_le_univ S
    have he : (fun j => decide (j ∈ S)) = enc i := by funext j; simp [S]
    have hword := shellPower_word W T (paddedLog_symmetric W h₀ hw μ) S hcard
    simp only [wordMass, he] at hword
    rw [hword]
    split
    · rename_i hi
      rw [← mul_add, show b+d = shellPower W T w by unfold d; ring]
      exact mul_le_mul_of_nonneg_left
        (paddedLog_shell_mono W h₀ hw hm (hweight i hi) hk) (ρ.nonneg _)
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left
        (paddedLog_shell_mono W h₀ hw hm (Nat.zero_le _) hk) (ρ.nonneg _)
  have he : finiteMean (codebookWardenLaw W ρ enc) T =
      ∑ i, ρ.pmf i * ∑ y, (W.power n).trans (enc i) y * T y := by
    simp only [finiteMean, codebookWardenLaw, mixtureDist, dmcRow, sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum]
  have hs := sum_le_sum (s := univ) (fun i _ => hpoint i)
  rw [sum_add_distrib, ← sum_mul, ρ.sum_one, one_mul, ← sum_filter,
    show (univ.filter fun i => i ∈ J) = J by ext; simp, ← sum_mul, ← he] at hs
  calc
    _ = b + μ * d := by unfold d b; ring
    _ ≤ b + (∑ i ∈ J, ρ.pmf i) * d := add_le_add_right (mul_le_mul_of_nonneg_right hmass hd) _
    _ ≤ _ := hs

theorem average_code_paddedShell {Y : Type*} [Fintype Y] [DecidableEq Y]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∀ y, 0 < B.trans false y) (h₀ : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {L χ η ε κ : ℝ} (hχdef : χ = chiSqDivergence (dmcRow W true) (dmcRow W false))
    (hχ : 0 < χ) (ha : 0 < a) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ)
    (hm : μ ∈ Set.Ioo (0:ℝ) 1) (hμ : μ = 1 - ε/(1-η) - κ)
    (hgap : a < √χ * L / klNats (dmcRow B true) (dmcRow B false)) :
    ∀ᶠ n : ℕ in atTop, ∀ {M K w : ℕ} (hM : 0 < M) (hK : 0 < K)
      (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
      ∀ (hw : w ≤ n), (w : ℝ) * √(χ / n) ≤ a →
      (∑ k, dmcAvgError B n M (enc k) (dec k)) / K ≤ ε →
      L * √n ≤ log M →
      letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
      let R := codebookWardenLaw W ProbDist.uniform (fun i : Fin K × Fin M => enc i.1 i.2)
      klNats (paddedShell W hw hm) (iidDist (dmcRow W false) n) ≤
        klNats R (iidDist (dmcRow W false) n) := by
  subst χ
  filter_upwards [eventually_gt_atTop 0,
    average_many_shifted_pairs B hB hD hχ ha hη hη1 (ε := ε) hκ hgap] with n hn hp
  intro M K w hM hK enc dec hw hshift herr hL
  let : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  let J := univ.filter fun p => pairError B enc dec p ≤ 1-η ∧
    a ≤ (pairWeight enc p).val * √(χ / n)
  have hj : ((K : ℝ)*M) * μ ≤ J.card := by rw [hμ]; exact hp hM hK enc dec herr hL
  have ht : 0 < √(χ / n) := sqrt_pos.mpr (div_pos hχ (Nat.cast_pos.mpr hn))
  refine paddedShell_kl_le W h₀ hm ProbDist.uniform
    (fun i : Fin K × Fin M => enc i.1 i.2) J hw ?_ ?_
  · simp only [ProbDist.uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rw [le_div_iff₀ (by positivity), mul_comm μ]
    exact hj
  · intro i hi
    have h := le_of_mul_le_mul_right (hshift.trans (mem_filter.mp hi).2.2) ht
    exact Nat.cast_le.mp h

end
open Lean in
run_cmd do
  for decl in #[``paddedRatio_pos, ``paddedLog_symmetric, ``paddedLog_shell_mono,
    ``paddedShell_kl_le, ``average_code_paddedShell] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
