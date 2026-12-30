import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MixingChoices
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenEvolution

/-! Mixing through exact countdown to fresh blocks. The recursion
conditions on every length without conditioning on a zero-probability event. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n L : ℕ} (f : (renewalBlocks n L).State → ℝ)

def freshAt (t : ℕ) :=
  av (renewalBlocks n L).fresh (fun x =>
    (renewalBlocks n L).chain.act t f ((renewalBlocks n L).start x))

def freshOne (t : ℕ) (u : Fin (L+1)) :=
  av (iidDist fairSeed (n+1)) (fun x =>
    (renewalBlocks n L).chain.act t f ((renewalBlocks n L).start (u,x)))

lemma freshOne_nonneg (hf : ∀ z, 0 ≤ f z) (t : ℕ) (u : Fin (L+1)) :
    0 ≤ freshOne f t u := by
  apply sum_nonneg
  intro x _
  exact mul_nonneg ((iidDist fairSeed (n+1)).nonneg _)
    (sum_nonneg fun z _ => mul_nonneg ((HiddenBinary.evolve _ _ _).nonneg _) (hf _))

lemma freshOne_next (t : ℕ) (u : Fin (L+1)) :
    freshOne f (blockBase n L + u.val + t) u = freshAt f t := by
  unfold freshOne
  conv => rhs; rw [← av_const (iidDist fairSeed (n+1)) (freshAt f t)]
  congr 1
  funext x
  rw [Blocks.start,Blocks.beyond_act _ _ _ _ _ (by simp [renewalBlocks,blockBase]; omega)]
  rw [show (0:Fin ((renewalBlocks n L).last (u,x)+1)).val +
    (blockBase n L + u.val + t) - ((renewalBlocks n L).last (u,x)+1) = t by
      simp [renewalBlocks,blockBase]; omega]
  rfl

lemma freshAt_nonneg (hf : ∀ z, 0 ≤ f z) (t : ℕ) :
    0 ≤ freshAt f t := by
  unfold freshAt
  rw [renewal_average]
  exact sum_nonneg fun u _ => mul_nonneg (ProbDist.uniform.nonneg _) (freshOne_nonneg f hf t u)

lemma fresh_sum (hf : ∀ z, 0 ≤ f z) {q v : ℕ} (hq : 1 ≤ q) (hL : 8*q ≤ L)
    (hv : q*L ≤ 4*v) (hu : 4*v ≤ 3*(q*L)) (a j : ℕ) {i s : ℕ}
    (hs : PartialTotal L q v i s) (hj : i+j+1 = q) :
    (1/(8*(q:ℝ)))^j * (freshAt f a/((L:ℝ)+1)) ≤
      freshAt f ((j+1)*blockBase n L+(v-s)+a) := by
  induction j generalizing i s with
  | zero =>
    have he := hs.last hv hu
    let u : Fin (L+1) := ⟨v-s,Nat.lt_succ_of_le (he.2 (by omega))⟩
    rw [pow_zero,one_mul,zero_add,one_mul]
    conv => rhs; unfold freshAt; rw [renewal_average]
    exact le_trans
      (le_of_eq (congrArg (fun x => x/((L:ℝ)+1)) (freshOne_next f a u).symm))
      (uniform_single _ (freshOne_nonneg f hf _ ) u)
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    conv => rhs; unfold freshAt; rw [renewal_average]
    let t := (j+1+1)*blockBase n L+(v-s)+a
    refine uniform_portion (freshOne f t) (freshOne_nonneg f hf t)
      (by have := freshAt_nonneg f hf a; positivity) hq hL hu ?_
    intro u h1 h2
    have h' := hs.step (show i+1 < q by omega) h1 h2
    have hx := (h'.last hv hu).1
    have he : t = blockBase n L+u.val+((j+1)*blockBase n L+(v-(s+u.val))+a) := by
      unfold t
      rw [Nat.succ_mul (j+1)]
      omega
    rw [he,freshOne_next]
    exact ih h' (by omega)

theorem fresh_minorize (hf : ∀ z, 0 ≤ f z) {q v : ℕ} (hq : 1 ≤ q) (hL : 8*q ≤ L)
    (hv : q*L ≤ 4*v) (hu : 4*v ≤ 3*(q*L)) (a : ℕ) :
    (1/(8*(q:ℝ)))^(q-1) * (freshAt f a/((L:ℝ)+1)) ≤
      freshAt f (q*blockBase n L+v+a) := by
  have hh := fresh_sum f hf hq hL hv hu a (q-1) (i := 0) (s := 0)
    ⟨hq,by simp,by simp⟩ (by omega)
  simpa [Nat.sub_add_cancel hq] using hh

end
run_cmd do
  for result in #[``freshOne_nonneg, ``freshOne_next, ``freshAt_nonneg, ``fresh_sum,
      ``fresh_minorize] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
