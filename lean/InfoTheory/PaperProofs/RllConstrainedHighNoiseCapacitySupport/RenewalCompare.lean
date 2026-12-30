import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRisk
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalCorrelation
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalScale

/-! Transferring the same-cell sign moment to the physical chain. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section
variable {X : Type} [Fintype X] (H : HiddenBinary X)

lemma HiddenBinary.pair_sign (k : ℕ) :
    av H.stat (fun x => spin (H.emit x) * H.act k (fun y => spin (H.emit y)) x) =
      (-1:ℝ)^k * H.source.r k := by
  have he := H.pair_law k (fun a b => spin a*spin b)
  simp only [HiddenBinary.act,av_scale] at he
  have hs (a b : Bool) : spin a*spin b = spin (b ^^ a) := by
    cases a <;> cases b <;> norm_num [spin]
  unfold HiddenBinary.act
  rw [← he]
  simp only [hs]
  rw [av_sign,StationaryInput.r,← mul_assoc,← mul_pow]
  norm_num

lemma HiddenBinary.product_diff (k : ℕ) {f g : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |av H.stat (fun z => f z * H.act k f z) - av H.stat (fun z => g z * H.act k g z)| ≤
      2 * av H.stat (fun z => |f z-g z|) := by
  let d := fun z => |f z-g z|
  rw [← av_sub,two_mul]
  conv => rhs; rhs; rw [← H.act_stat k]
  rw [← av_add]
  apply av_abs_bound
  intro z
  have ha : |H.act k f z| ≤ 1 := (av_abs_bound (p := H.evolve k z) hf).trans_eq (av_const _ _)
  have hb : |H.act k f z-H.act k g z| ≤ H.act k d z := by
    unfold HiddenBinary.act
    rw [← av_sub]
    exact av_abs_bound fun _ => le_rfl
  have he : f z*H.act k f z-g z*H.act k g z =
      (f z-g z)*H.act k f z + g z*(H.act k f z-H.act k g z) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ha)
    ((mul_le_of_le_one_left (abs_nonneg _) (hg z)).trans hb)

variable {n L : ℕ}

lemma raw_sign_bound (z : (renewalBlocks n L).State) : |rawSign z| ≤ 1 := by
  unfold rawSign rawBlock
  split
  · rw [rawData_sign]
    cases alternateBit _ _ <;> norm_num [spin]
  simp

theorem renewal_corr (n k : ℕ) (hL : 0 < L) :
    |(renewalSource n L).r k-overlap n L k| ≤
      2*((renewalSource n L).bias + 4/(renewalBlocks n L).mean) := by
  let B := renewalBlocks n L
  let f := fun z : B.State => spin (B.chain.emit z)
  have hf : ∀ z, |f z| ≤ 1 := by
    intro z
    unfold f
    cases B.chain.emit z <;> norm_num [spin]
  have hh := (B.chain.product_diff k hf (raw_sign_bound (n := n) (L := L))).trans
    (mul_le_mul_of_nonneg_left (renewal_discrepancy n L) (by norm_num))
  unfold f B at hh
  rw [HiddenBinary.pair_sign,show (renewalBlocks n L).chain.stat = (renewalBlocks n L).stationary from rfl,raw_corr hL,← mul_sub,abs_mul,abs_pow] at hh
  simpa [renewalSource,renewalBlocks,Blocks.chain] using hh

def renewalDelta (n L : ℕ) := 2*((n:ℝ)+1+7)/(renewalBlocks n L).mean

end
run_cmd do
  for result in #[``HiddenBinary.pair_sign, ``HiddenBinary.product_diff, ``raw_sign_bound, ``renewal_corr] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
