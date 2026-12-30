import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoChannels

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

/-- Binary-input output symmetry, including fixed points of the output permutation. -/
def Symmetric {Y : Type} [Fintype Y] (W : DMC Bool Y) :=
  ∃ σ : Y ≃ Y, ∀ y, W.trans false (σ y) = W.trans true y ∧ W.trans true (σ y) = W.trans false y

private lemma split_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a*b) = a * negPLogP b + b * negPLogP a := by
  rcases ha.eq_or_lt with e|h
  · simp [←e,negPLogP]
  rcases hb.eq_or_lt with e|k
  · simp [←e,negPLogP]
  simp only [negPLogP,if_neg (not_le.mpr h),if_neg (not_le.mpr k),if_neg (not_le.mpr (mul_pos h k)),
    log2,Real.log_mul h.ne' k.ne']
  ring

private lemma pair_entropy {s p : ℝ} (hs : 0 ≤ s) (hp : p ∈ Icc (0:ℝ) 1) :
    negPLogP (s*p) + negPLogP (s*(1-p)) = s*binaryEntropy p + negPLogP s := by
  rw [split_mass hs hp.1,split_mass hs (sub_nonneg.mpr hp.2)]
  unfold binaryEntropy
  ring

def reliability (a b : ℝ) := |a-b|/(a+b)

lemma reliability_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    reliability a b ∈ Icc (0:ℝ) 1 := by
  unfold reliability
  refine ⟨by positivity,?_⟩
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · simp [←e]
  rw [div_le_iff₀ e,one_mul,abs_le]
  constructor <;> linarith

private lemma pair_info {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : q ∈ Icc (0:ℝ) 1) :
    negPLogP (q*b+(1-q)*a) + negPLogP (q*a+(1-q)*b) =
      (a+b) * binaryEntropy (out (reliability a b) q) + negPLogP (a+b) := by
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · have h : a = 0 := by linarith
    have k : b = 0 := by linarith
    simp [h,k,negPLogP]
  rw [← pair_entropy e.le (out_mem (reliability_mem ha hb) hq)]
  unfold out reliability
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    congr 2 <;> field_simp <;> ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),add_comm (negPLogP (q*b+(1-q)*a))]
  congr 2 <;> field_simp <;> ring

variable {Y : Type} [Fintype Y] (W : DMC Bool Y)

def canonical : Law where
  I := Y
  w := {
    pmf := fun y => (W.trans false y + W.trans true y)/2
    nonneg := fun y => div_nonneg (add_nonneg (W.nonneg _ _) (W.nonneg _ _)) (by norm_num)
    sum_one := by rw [← Finset.sum_div,Finset.sum_add_distrib,W.sum_one,W.sum_one]; norm_num }
  D y := reliability (W.trans false y) (W.trans true y)
  mem y := reliability_mem (W.nonneg _ _) (W.nonneg _ _)

/-- Output pairing constructs a finite tagged reliability law without a full-support restriction. -/
theorem canonical_rep (h : Symmetric W) : Rep W (canonical W) := by
  obtain ⟨σ,hs⟩ := h
  intro P
  let a := W.trans false
  let b := W.trans true
  let m := (W.joint P).snd.pmf
  let q := P.pmf true
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨P.nonneg _,pmf_le_one _ _⟩
  have hm (y : Y) : m y = q*b y + (1-q)*a y := by
    simp [m,DMC.joint,ProbDist.snd,q,a,b,prob_other]
  have ht (y : Y) : m (σ y) = q*a y + (1-q)*b y := by
    rw [hm]
    unfold a b
    rw [(hs y).1,(hs y).2]
  have hrow : (∑ y, negPLogP (b y)) = ∑ y, negPLogP (a y) := by
    rw [← Equiv.sum_comp σ (fun y => negPLogP (a y))]
    exact Finset.sum_congr rfl fun i _ => congrArg negPLogP (hs i).1.symm
  have hcond : (∑ x, P.pmf x * ∑ y, negPLogP (W.trans x y)) = ∑ y, negPLogP (a y) := by
    rw [Fintype.sum_bool,prob_other]
    change q * (∑ y, negPLogP (b y)) + (1-q) * (∑ y, negPLogP (a y)) = _
    rw [hrow]
    ring
  have hm' : (∑ y, negPLogP (m (σ y))) = ∑ y, negPLogP (m y) :=
    Equiv.sum_comp σ (fun y => negPLogP (m y))
  rw [mutualInfo_eq_entropy_output_sub,hcond]
  change (∑ y, negPLogP (m y)) - (∑ y, negPLogP (a y)) = _
  calc
    _ = ∑ y, ((negPLogP (m y) + negPLogP (m (σ y))) -
        (negPLogP (a y) + negPLogP (b y))) / 2 := by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        hm', hrow]
      ring
    _ = _ := by
      unfold Law.f
      change _ = ∑ y : Y, (a y+b y)/2 * (binaryEntropy (out (reliability (a y) (b y)) q) -
        binaryEntropy (out (reliability (a y) (b y)) 0))
      apply Finset.sum_congr rfl
      intro i _
      have h0 := pair_info (W.nonneg false i) (W.nonneg true i)
        (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
      simp only [zero_mul,sub_zero,one_mul,zero_add] at h0
      rw [ht,hm]
      unfold a b
      rw [pair_info (W.nonneg _ _) (W.nonneg _ _) hq,h0]
      ring

lemma canonical_live (h : ∃ y, W.trans false y ≠ W.trans true y) : (canonical W).live := by
  obtain ⟨y,hy⟩ := h
  have hs : 0 < W.trans false y + W.trans true y := by
    rcases hy.lt_or_gt with h|h <;> linarith [W.nonneg false y,W.nonneg true y]
  exact ⟨y,div_pos hs (by norm_num),div_pos (abs_pos.mpr (sub_ne_zero.mpr hy)) hs⟩

variable {L M : Law}
lemma Law.F_strict (hl : L.live) : StrictMonoOn L.F (Icc (0:ℝ) 1) :=
  fun _ hx _ hy h => Law.strict hl (invBinaryEntropy_mem_Icc hx.1 hx.2)
    (invBinaryEntropy_mem_Icc hy.1 hy.2) (invBinaryEntropy_strictMonoOn hx hy h)

lemma Law.F_cont (L : Law) : ContinuousOn L.F (Icc (0:ℝ) 1) :=
  L.cont.comp invBinaryEntropy_continuousOn
    fun _ h => half_sub (invBinaryEntropy_mem_Icc h.1 h.2)

lemma Law.F_pre (L : Law) {x : ℝ} (hx : x ∈ Icc (0:ℝ) L.cap) :
    ∃ v ∈ Icc (0:ℝ) 1, L.F v = x := by
  obtain ⟨q,hq,rfl⟩ := L.pre hx
  refine ⟨binaryEntropy q,⟨binaryEntropy_nonneg hq.1 (half_sub hq).2,
    binaryEntropy_le_one hq.1 (half_sub hq).2⟩,?_⟩
  rw [Law.F, invBinaryEntropy_binaryEntropy hq.1 hq.2]

def composition (L M : Law) (x : ℝ) := M.F (Function.invFunOn L.F (Icc (0:ℝ) 1) x)

/-- The comparison condition in the paper's entropy coordinates. -/
theorem compare_iff (hl : L.live) :
    Compare L M ↔ ConvexOn ℝ (Icc 0 L.cap) (composition L M) := by
  constructor
  · rintro ⟨H,hH,he⟩
    apply hH.congr
    intro x hx
    obtain ⟨ha,hb⟩ := Function.invFunOn_pos (L.F_pre hx)
    unfold composition
    exact (congrArg H hb.symm).trans (he _ (invBinaryEntropy_mem_Icc ha.1 ha.2))
  intro h
  refine ⟨_,h,?_⟩
  intro q hq
  have he : binaryEntropy q ∈ Icc (0:ℝ) 1 :=
    ⟨binaryEntropy_nonneg hq.1 (half_sub hq).2,binaryEntropy_le_one hq.1 (half_sub hq).2⟩
  have hi := (Law.F_strict hl).injOn.leftInvOn_invFunOn he
  have e : L.F (binaryEntropy q) = L.f q := by
    rw [Law.F, invBinaryEntropy_binaryEntropy hq.1 hq.2]
  rw [composition, ←e, hi, Law.F, invBinaryEntropy_binaryEntropy hq.1 hq.2]

theorem symmetric_capacity {Z T : Type} [Fintype Z] [Fintype T]
    (B : DMC Bool Z) (C : DMC Bool T)
    (hw : Symmetric W) (hb : Symmetric B) (hc : Symmetric C)
    (nw : ∃ y, W.trans false y ≠ W.trans true y) (nb : ∃ y, B.trans false y ≠ B.trans true y)
    (hwb : ConvexOn ℝ (Icc 0 (canonical W).cap) (composition (canonical W) (canonical B)))
    (hbc : ConvexOn ℝ (Icc 0 (canonical B).cap) (composition (canonical B) (canonical C)))
    (hm : MC W B) (hn : MC B C) (hl : LN B C)
    (h : MC W B → MC B C → LN B C → Inputs W B C) :
    capacity W B C = supMC W B C ∧
    capacity W B C = entropyRegion (canonical W) (canonical B) (canonical C) :=
  exact_capacity (canonical_rep W hw) (canonical_rep B hb) (canonical_rep C hc)
    ((compare_iff (canonical_live W nw)).mpr hwb)
    ((compare_iff (canonical_live B nb)).mpr hbc) hm hn hl h

open Lean in
run_cmd do
  for n in #[``canonical_rep, ``Law.F_cont, ``compare_iff, ``symmetric_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
