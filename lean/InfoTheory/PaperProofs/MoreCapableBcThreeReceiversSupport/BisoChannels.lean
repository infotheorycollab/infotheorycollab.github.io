import InfoTheory.Known.Channels
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoTower

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

variable {L M : Law} {Y Z : Type} [Fintype Y] [Fintype Z] {A : DMC Bool Y} {B : DMC Bool Z}

lemma Ratio.compare_cap (h : Ratio L M) (hc : M.cap ≤ L.cap) : Compare L M := by
  by_cases hl : L.live
  · exact h.compare hl
  have hh : L.cap = 0 := Law.dead hl _
  refine ⟨fun _ => 0,convexOn_const _ (convex_Icc _ _),?_⟩
  intro q hq
  exact (M.range hq).1.antisymm ((M.range hq).2.trans (hc.trans_eq hh))

lemma Ratio.less (h : Ratio L M) (ha : Rep A L) (hb : Rep B M)
    (hc : M.cap ≤ L.cap) (hm : M.m 0 ≤ L.m 0) : LN A B := by
  by_cases hl : L.live
  · exact (criterion ha hb hl h).2.2.mpr hm
  have hh : L.cap = 0 := Law.dead hl _
  intro l
  unfold Layer.info
  linarith [(ha.bounds l.mix).1,(ha.avg l).2,(hb.bounds l.mix).2,(hb.avg l).1]

lemma prob_other (P : ProbDist Bool) : P.pmf false = 1 - P.pmf true := by
  have h := P.sum_one
  rw [Fintype.sum_bool] at h
  linarith

lemma bool_entropy (P : ProbDist Bool) : shannonEntropy P = binaryEntropy (P.pmf true) := by
  simp [shannonEntropy,binaryEntropy,prob_other]

variable {p r ε : ℝ}
def erasure (he : ε ∈ Icc (0:ℝ) 1) : Law where
  I := Bool
  w := ProbDist.bernoulli (1-ε) (by linarith [he.2]) (by linarith [he.1])
  D i := if i then 1 else 0
  mem i := by cases i <;> simp

def crossover (hp : p ∈ Half) : Law where
  I := Unit
  w := ProbDist.uniform
  D _ := 1-2*p
  mem _ := ⟨by linarith [hp.2],by linarith [hp.1]⟩

variable (he : ε ∈ Icc (0:ℝ) 1) (hp : p ∈ Half) (hr : r ∈ Half)

lemma erasure_f (q : ℝ) : (erasure he).f q = (1-ε)*binaryEntropy q := by
  have hz : binaryEntropy 0 = 0 := by simp [binaryEntropy,negPLogP,log2]
  have ho (a : ℝ) : out 1 a = a := by unfold out; ring
  have hn (a : ℝ) : out 0 a = 1/2 := by unfold out; ring
  unfold Law.f
  change (∑ i : Bool, (erasure he).w.pmf i *
    (binaryEntropy (out ((erasure he).D i) q) - binaryEntropy (out ((erasure he).D i) 0))) = _
  rw [Fintype.sum_bool]
  simp [erasure,ProbDist.bernoulli,ho,hn,hz]

lemma crossover_f (q : ℝ) : (crossover hp).f q =
    binaryEntropy (binaryConv p q) - binaryEntropy p := by
  have ho (a : ℝ) : out (1-2*p) a = binaryConv p a := by unfold out binaryConv; ring
  unfold Law.f
  change (∑ i : Unit, (crossover hp).w.pmf i *
    (binaryEntropy (out ((crossover hp).D i) q) - binaryEntropy (out ((crossover hp).D i) 0))) = _
  rw [Fintype.sum_unique]
  simp [crossover,ProbDist.uniform,ho,binaryConv_zero_right]

lemma erasure_cap : (erasure he).cap = 1-ε := by
  rw [Law.cap,erasure_f,binaryEntropy_half,mul_one]

lemma crossover_cap : (crossover hp).cap = 1-binaryEntropy p := by
  rw [Law.cap,crossover_f,binaryConv_half_right,binaryEntropy_half]

lemma crossover_m : (crossover hp).m 0 = (1-2*p)^2 := by
  unfold Law.m
  change (∑ i : Unit, (crossover hp).w.pmf i * ((crossover hp).D i ^ 2) ^ (0+1:ℕ)) = _
  rw [Fintype.sum_unique]
  simp [crossover,ProbDist.uniform]

lemma rep_bec : Rep (bec ε he.1 he.2) (erasure he) := by
  intro P
  rw [bec_mutualInfo,bool_entropy,erasure_f]

lemma rep_bsc : Rep (bsc p hp.1 (half_sub hp).2) (crossover hp) := by
  intro P
  rw [bsc_mutualInfo,bool_entropy,crossover_f]
  have ho : ((bsc p hp.1 (half_sub hp).2).joint P).snd.pmf true = binaryConv p (P.pmf true) := by
    simp [DMC.joint,ProbDist.snd,bsc,prob_other,binaryConv]
    ring
  rw [ho]

lemma ordered₁ : Ratio (erasure he) (crossover hp) := by
  apply Separated.ratio
  intro i j _ _ hi _
  change Bool at i
  change 0 < (if i then (1:ℝ) else 0) at hi
  change 1-2*p ≤ if i then 1 else 0
  cases i
  · simp at hi
  simp; linarith [hp.1]

lemma ordered₂ (hpr : p ≤ r) : Ratio (crossover hp) (crossover hr) := by
  apply Separated.ratio
  intro i j _ _ _ _
  change 1-2*r ≤ 1-2*p
  linarith

def erasureRegion (ε p r : ℝ) : Set Rate :=
  {z | Positive z ∧ ∃ x y, x ∈ Half ∧ y ∈ Half ∧ x ≤ y ∧
    z.2.2 ≤ 1 - binaryEntropy (binaryConv r y) ∧
    z.2.1 ≤ binaryEntropy (binaryConv p y) - binaryEntropy (binaryConv p x) ∧
    z.1 + z.2.1 ≤ (1-ε)*binaryEntropy y ∧
    z.1 + z.2.1 ≤ binaryEntropy (binaryConv p y) - binaryEntropy (binaryConv p x)
      + (1-ε)*binaryEntropy x ∧
    z.1 + z.2.1 + z.2.2 ≤ 1-ε}

lemma region_eq : region (erasure he) (crossover hp) (crossover hr) = erasureRegion ε p r := by
  simp only [region,erasureRegion,inequalities,erasure_f,crossover_f,erasure_cap,crossover_cap,
    sub_sub_sub_cancel_right]

/-- The explicit BEC–BSC–BSC formula includes both useless and noiseless endpoints. -/
theorem bec_bsc_bsc (hpr : p ≤ r) (he' : ε ≤ binaryEntropy p)
    (h : MC (bec ε he.1 he.2) (bsc p hp.1 (half_sub hp).2) →
      MC (bsc p hp.1 (half_sub hp).2) (bsc r hr.1 (half_sub hr).2) →
      LN (bsc p hp.1 (half_sub hp).2) (bsc r hr.1 (half_sub hr).2) →
      Inputs (bec ε he.1 he.2) (bsc p hp.1 (half_sub hp).2) (bsc r hr.1 (half_sub hr).2)) :
    let A := bec ε he.1 he.2
    let B := bsc p hp.1 (half_sub hp).2
    let C := bsc r hr.1 (half_sub hr).2
    capacity A B C = supMC A B C ∧ capacity A B C = erasureRegion ε p r := by
  have hab : (crossover hp).cap ≤ (erasure he).cap := by
    rw [crossover_cap,erasure_cap]; linarith
  have hbc : (crossover hr).cap ≤ (crossover hp).cap := by
    rw [crossover_cap,crossover_cap]
    exact sub_le_sub_left (binaryEntropy_strictMonoOn.monotoneOn hp hr hpr) _
  have u := (ordered₁ he hp).compare_cap hab
  have v := (ordered₂ hp hr hpr).compare_cap hbc
  have mc := (u.mc (rep_bec he) (rep_bsc hp)).mpr hab
  have mc' := (v.mc (rep_bsc hp) (rep_bsc hr)).mpr hbc
  have ln := (ordered₂ hp hr hpr).less (rep_bsc hp) (rep_bsc hr) hbc (by
    rw [crossover_m,crossover_m]
    exact pow_le_pow_left₀ (by linarith [hr.2]) (by linarith) _)
  have heq := exact_region (rep_bec he) (rep_bsc hp) (rep_bsc hr) u v mc' (h mc mc' ln)
  rwa [region_eq] at heq

open Lean in
run_cmd do
  for n in #[``bec_bsc_bsc] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
