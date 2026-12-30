import InfoTheory.Bridge.MrsGerber
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

/-- The finite distribution of a tagged BSC's reliability, allowing atoms at zero. -/
structure Law where
  I : Type
  [fi : Fintype I]
  w : ProbDist I
  D : I → ℝ
  mem : ∀ i, D i ∈ Icc (0 : ℝ) 1

attribute [instance] Law.fi

def out (d q : ℝ) := (1 - d * (1 - 2*q)) / 2
def Law.f (L : Law) (q : ℝ) :=
  ∑ i, L.w.pmf i * (binaryEntropy (out (L.D i) q) - binaryEntropy (out (L.D i) 0))
def Law.cap (L : Law) := L.f (1/2)
def Law.live (L : Law) := ∃ i, 0 < L.w.pmf i ∧ 0 < L.D i
def Rep {Y : Type} [Fintype Y] (W : DMC Bool Y) (L : Law) :=
  ∀ P, W.mutualInfo P = L.f (P.pmf true)

def Half := Icc (0 : ℝ) (1/2)
lemma half_mem : (1:ℝ)/2 ∈ Half := ⟨by norm_num, le_rfl⟩
lemma zero_mem : 0 ∈ Half := ⟨le_rfl, by norm_num⟩
lemma half_sub : Half ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (by norm_num)

lemma out_mem {d q : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    out d q ∈ Icc (0:ℝ) 1 := by
  unfold out
  constructor <;> nlinarith [hd.1,hd.2,hq.1,hq.2]

lemma out_open {d q : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    out d q ∈ Ioo (0:ℝ) 1 := by
  unfold out
  have ha := mul_nonneg (sub_nonneg.mpr hd.2) hq.1.le
  have hb := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hq.2.le)
  rcases eq_or_lt_of_le hd.1 with h|h
  · subst d; constructor <;> norm_num
  constructor <;> nlinarith [mul_pos h hq.1, mul_pos h (sub_pos.mpr hq.2),hd.2]

variable {L M : Law} {q : ℝ}
lemma Law.cont (L : Law) : ContinuousOn L.f (Icc (0:ℝ) 1) := by
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.mul ((binaryEntropy_continuousOn.comp
    (show ContinuousOn (out (L.D i)) (Icc 0 1) by unfold out; fun_prop)
    (fun _ h => out_mem (L.mem i) h)).sub continuousOn_const)

@[simp] lemma Law.zero (L : Law) : L.f 0 = 0 := by simp [Law.f]

lemma Law.symm (L : Law) (q : ℝ) : L.f (1-q) = L.f q := by
  apply Finset.sum_congr rfl
  intro i _
  rw [show out (L.D i) (1-q) = 1 - out (L.D i) q by unfold out; ring,
    ← binaryEntropy_symm]

lemma Law.mono (L : Law) : MonotoneOn L.f Half := by
  intro x hx y hy h
  have H : ∀ i q, q ∈ Half → out (L.D i) q ∈ Half := by
    intro i q hq
    exact ⟨(out_mem (L.mem i) (half_sub hq)).1, by
      unfold out; nlinarith [(L.mem i).1,hq.2]⟩
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (binaryEntropy_strictMonoOn.monotoneOn (H i _ hx) (H i _ hy)
      (by unfold out; nlinarith [(L.mem i).1])) le_rfl) (L.w.nonneg i)

lemma Law.range (L : Law) (hq : q ∈ Half) : L.f q ∈ Icc 0 L.cap :=
  ⟨L.zero ▸ L.mono zero_mem hq hq.1, L.mono hq half_mem hq.2⟩

lemma Law.pre (L : Law) {a : ℝ} (ha : a ∈ Icc 0 L.cap) : ∃ q ∈ Half, L.f q = a :=
  intermediate_value_Icc half_mem.1 (L.cont.mono half_sub)
    (show a ∈ Icc (L.f 0) (L.f (1/2)) by rw [L.zero]; exact ha)

lemma Law.dead (h : ¬L.live) (q : ℝ) : L.f q = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases (L.w.nonneg i).eq_or_lt with hw|hw
  · rw [← hw, zero_mul]
  have hd := (L.mem i).1.antisymm (le_of_not_gt (fun a => h ⟨i,hw,a⟩))
  simp [out, ← hd]

/-- Representation of the second information as a convex function of the first. -/
def Compare (L M : Law) := ∃ H : ℝ → ℝ, ConvexOn ℝ (Icc 0 L.cap) H ∧
  ∀ q ∈ Half, H (L.f q) = M.f q

variable {Y : Type} [Fintype Y] {W : DMC Bool Y}

lemma Rep.value (h : Rep W L) (P : ProbDist Bool) : ∃ q ∈ Half, W.mutualInfo P = L.f q := by
  rw [h]
  by_cases b : P.pmf true ≤ 1/2
  · exact ⟨_,⟨P.nonneg _,b⟩,rfl⟩
  exact ⟨1-P.pmf true,⟨sub_nonneg.mpr (pmf_le_one P _),by linarith⟩,(L.symm _).symm⟩

lemma Rep.bounds (h : Rep W L) (P : ProbDist Bool) :
    W.mutualInfo P ∈ Icc 0 L.cap := by
  obtain ⟨q,hq,e⟩ := h.value P
  rw [e]; exact L.range hq

open Lean in
run_cmd do
  for n in #[``Law.cont, ``Law.mono, ``Law.pre, ``Law.dead, ``Rep.bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
