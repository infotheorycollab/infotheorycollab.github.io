import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskCost
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem fair_append {m : ℕ} (x : Word n) (z : Word m) :
    ProbDist.uniform.pmf (Fin.append x z) = ProbDist.uniform.pmf x * ProbDist.uniform.pmf z := by
  simp [ProbDist.uniform,Word,pow_add,mul_comm]

theorem fair_survivors (u : Word n) (g : List Bool → ℝ) :
    ∑ x, ProbDist.uniform.pmf x * g (survivors x u) =
      ∑ y : Word (count u), ProbDist.uniform.pmf y * g (List.ofFn y) := by
  induction n generalizing g with
  | zero =>
    have hz : count u = 0 := Nat.eq_zero_of_le_zero (count_le u)
    rw [hz]
    simp [survivors]
  | succ n ih =>
    obtain ⟨⟨v,a⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) n 1).surjective u
    obtain ⟨b,rfl⟩ : ∃ b, bit b = a := ⟨a 0, by funext i; rw [Subsingleton.elim i 0]; rfl⟩
    rw [show Fin.appendEquiv n 1 (v,bit b) = Fin.append v (bit b) by rfl,word_sum,count_append]
    simp only [fair_append,survivors_append,mul_assoc,← Finset.mul_sum]
    cases b
    · have hz (z : Word 1) : survivors z (bit false) = [] := rfl
      rw [show count (bit false) = 0 by rfl]
      simp only [hz,List.append_nil,← Finset.sum_mul,ProbDist.sum_one,one_mul]
      exact ih v g
    have hz (z : Word 1) : survivors z (bit true) = List.ofFn z := by
      simp [survivors,bit,List.ofFn_succ]; rfl
    rw [show count (bit true) = 1 by rfl,word_sum]
    simp only [hz,fair_append,ofFn_append,mul_assoc,← Finset.mul_sum]
    exact ih v (fun w => ∑ z : Word 1, ProbDist.uniform.pmf z * g (w++List.ofFn z))

theorem fair_flip (g : Word n → ℝ) :
    ∑ x, ProbDist.uniform.pmf x * ∑ y, (row hr x).pmf y * g y =
      ∑ y, ProbDist.uniform.pmf y * g y := by
  have h (x y : Word n) : ProbDist.uniform.pmf x * ((row hr x).pmf y * g y) =
      (row hr y).pmf x * (ProbDist.uniform.pmf y * g y) := by
    have hxy : (row hr x).pmf y = (row hr y).pmf x := by
      simp only [row,InfoTheory.Bridge.dmcRow,DMC.power,symm,bsc]
      exact Finset.prod_congr rfl fun i _ => by cases x i <;> cases y i <;> simp
    rw [hxy,mul_left_comm]
    rfl
  simp only [Finset.mul_sum,h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,ProbDist.sum_one,one_mul]

theorem fair_channel (g : Output n → ℝ) :
    ∑ z, ((channel hr hq n).joint ProbDist.uniform).snd.pmf z * g z =
      ∑ u, (masks hq n).pmf u *
        ∑ y : Word (count u), ProbDist.uniform.pmf y * g (emit n y) := by
  rw [← marginal_test]
  simp_rw [output_expectation]
  rw [show (∑ x : Word n, ProbDist.uniform.pmf x *
    ∑ z, ((symm ρ ⟨hr.1.le,hr.2.le⟩).power n).trans x z *
      ∑ u, (masks hq n).pmf u * g (pack z u)) = _ from
      fair_flip hr (fun z : Word n => ∑ u, (masks hq n).pmf u * g (pack z u))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [mul_left_comm (ProbDist.uniform.pmf _) ((masks hq n).pmf u),← Finset.mul_sum]
  rw [show ∑ y : Word (count u), ProbDist.uniform.pmf y * g (emit n y) = _ from
    (fair_survivors u (fun l => g (padded n l))).symm] ; rfl

theorem fair_marginal (hk : k ≤ n) (y : Word k) :
    (marginal hr hq (ProbDist.uniform (α := Word n)) k).pmf y = ProbDist.uniform.pmf y := by
  let g (z : Output n) : ℝ := if z = emit n y then 1 else 0
  have e := fair_channel hr hq g
  have hl : ∑ z, ((channel hr hq n).joint ProbDist.uniform).snd.pmf z * g z =
      ((channel hr hq n).joint ProbDist.uniform).snd.pmf (emit n y) := by simp [g]
  rw [hl,marginal_emit hr hq _ hk] at e
  apply mul_left_cancel₀ (slice_positive hq hk).ne'
  rw [e,sliceMass,Finset.sum_mul]
  have h (m : ℕ) (hm : m ≤ n) :
      ∑ z : Word m, ProbDist.uniform.pmf z * g (emit n z) =
        if m = k then ProbDist.uniform.pmf y else 0 := by
    by_cases he : m = k
    · subst m; simp [g,(emit_inj hk).eq_iff]
    have hn (v : Word m) : emit n v ≠ emit n y := fun hc => he (emit_length hm hk v y hc)
    simp [g,hn,he]
  apply Finset.sum_congr rfl
  intro u _
  rw [h _ (count_le u)]
  split <;> simp

theorem fair_loss (n : ℕ) :
    blockLoss hr hq (ProbDist.uniform (α := Word n)) ≤ n * binEntropy (1-q) := by
  rw [loss_split]
  have h : outputCost hr hq (ProbDist.uniform (α := Word n)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have he := fair_marginal hr hq (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    simp only [cost,he,fun y => div_self (uniform_pos y).ne',log_one,mul_zero,Finset.sum_const_zero]
  rw [h,zero_add]
  exact le_trans (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (alignment_mask hr hq x) (uniform_pos x).le)
    (by rw [← Finset.sum_mul,ProbDist.sum_one,one_mul])

include hr hq in
theorem mask_benchmark : revealed ρ - capacity ρ q ≤ binEntropy (1-q)/q := by
  rw [sub_le_comm,capacity]
  refine le_csInf ⟨_,1,by simp,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  rw [rate,dite_eq_left (show ρ ∈ Interior ∧ q ∈ Interior from ⟨hr,hq⟩)]
  have hn' : 0 < n := hn
  have hq' := hq.1
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)*q)).mpr
  have h := fair_loss hr hq n
  rw [blockLoss,DMC.mutualInfo] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (InfoTheory.Bridge.dmc_mutualInfo_le_capacity _ ProbDist.uniform) (log_pos (by norm_num)).le)
  rw [sub_mul,mul_comm (n:ℝ) q,← mul_assoc (binEntropy (1-q)/q),div_mul_cancel₀ _ hq'.ne']
  linarith


run_cmd do
  for result in #[``fair_append, ``fair_survivors, ``fair_flip, ``fair_channel, ``fair_marginal, ``fair_loss, ``mask_benchmark] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
