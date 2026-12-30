import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CapacityConverse

/-! Block loss as relative entropy in nats, for arbitrary input laws.
The erasure divergence is on the retained coordinates only. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

lemma uniform_word_KL (Q : ProbDist (I → Bool)) :
    klDivergence Q ProbDist.uniform = (Fintype.card I : ℝ) - shannonEntropy Q := by
  rw [klDivergence_uniform, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  unfold log2
  rw [Real.log_pow, mul_div_assoc, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one]

theorem bsc_block_loss (P : ProbDist (Words n)) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    n*(Real.log 2-Real.binEntropy p) - blockNats (bsc p hp hu) P =
      Real.log 2 * klDivergence (noisy P p hp hu) ProbDist.uniform := by
  let W := bsc p hp hu
  have hrow (b : Bool) : shannonEntropy (dmcRow W b) = binaryEntropy p := by
    cases b <;> simp [shannonEntropy, dmcRow, W, bsc, binaryEntropy, add_comm]
  have hpow (x : Words n) : shannonEntropy (dmcRow ((bsc p hp hu).power n) x) =
      n * binaryEntropy p := by
    change shannonEntropy (piProdDist (fun i => dmcRow W (x i))) = _
    rw [shannonEntropy_piProdDist]
    simp [hrow]
  rw [uniform_word_KL, Fintype.card_fin, blockNats, channel_info_difference]
  simp only [hpow, av_const, binaryEntropy_eq_binEntropy hp hu, noisy]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  <;> ring

abbrev Kept (m : Words n) := {i : Fin n // m i = true}

def retain (m : Words n) (x : Words n) : Kept m → Bool := fun i => x i.val

lemma kept_entropy (P : ProbDist (Words n)) (m : Words n) :
    shannonEntropy (P.map (observed bitAt n (maskOf n m))) =
      shannonEntropy (P.map (retain m)) := by
  let pad := fun (z : Kept m → Bool) (i : Fin n) =>
    if h : m i = true then z ⟨i,h⟩ else false
  have hi : Function.Injective pad := by
    intro z z' h
    funext i
    simpa [pad,i.property] using congrFun h i.val
  have e : observed bitAt n (maskOf n m) = pad ∘ retain m := by
    funext x i
    cases h : m i <;> simp [observed, maskOf_mem, h, bitAt, i.isLt, pad, retain]
  rw [e, ← map_comp_eq, shannonEntropy_map_of_injective pad hi]

lemma kept_mean (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    av (iidDist (ProbDist.bernoulli t ht hu) n)
      (fun m => (Fintype.card (Kept m) : ℝ)) = n*t := by
  let f := fun b : Bool => if b then (1:ℝ) else 0
  have h (m : Words n) : (Fintype.card (Kept m) : ℝ) = ∑ i, f (m i) := by
    unfold Kept f
    rw [Fintype.card_subtype, sum_boole]
  simp only [h, av_sum]
  have hi (i : Fin n) :
      av (iidDist (ProbDist.bernoulli t ht hu) n) (fun m => f (m i)) = t := by
    unfold av
    rw [iidDist_sum_coord _ f i]
    simp [f,ProbDist.bernoulli]
  simp [hi]

theorem bec_block_loss (P : ProbDist (Words n)) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    n*(t*Real.log 2) - blockNats (erasureDmc t ht hu) P =
      av (iidDist (ProbDist.bernoulli t ht hu) n)
        (fun m => Real.log 2 * klDivergence (P.map (retain m)) ProbDist.uniform) := by
  rw [blockNats, erasureDmc, ← bec_power_info t ht hu, bec_mi, maskAvg_iid t ht hu]
  change _ - av (iidDist (ProbDist.bernoulli t ht hu) n)
    (fun m => Real.log 2 * shannonEntropy (P.map (observed bitAt n (maskOf n m)))) = _
  simp only [uniform_word_KL, kept_entropy, av_scale, av_sub, kept_mean]
  ring

end
run_cmd do
  for result in #[``uniform_word_KL, ``bsc_block_loss, ``kept_entropy, ``kept_mean,
      ``bec_block_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
