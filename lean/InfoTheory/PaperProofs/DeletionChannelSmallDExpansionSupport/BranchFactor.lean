import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LocalEntropy
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BranchTransfer

/-! Uniformly control the analytic factors after removing a nearby simple real zero. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Gevrey

def disk2 := {z : ℂ | ‖z‖ ≤ 2}

structure NearUnit (H : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ H disk2
  value : H 0 = 1
  close : ∀ z ∈ disk2, ‖H z - 1‖ ≤ 1/4

structure NearScale (G : ℂ → ℂ) (c : ℝ) : Prop where
  pos : 0 < c
  analytic : AnalyticOnNhd ℂ G disk2
  close : ∀ z ∈ disk2, ‖G z - c‖ ≤ c/8

def capFactor (c : ℝ) := (2*c)*3*((2+π)*2)

def background (G H : ℂ → ℂ) := fun z => G z * H z * (z+1) * Complex.log (H z)

variable {G H : ℂ → ℂ} {c : ℝ}

theorem NearUnit.control (h : NearUnit H) (z) (hz : z ∈ disk2) :
    ‖H z‖ ≤ 5/4 ∧ 3/4 ≤ (H z).re := by
  have hh := h.close z hz
  have he := norm_sub_norm_le (H z) 1
  have hr := Complex.re_le_norm (1-H z)
  rw [norm_one] at he
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hr
  constructor <;> linarith

theorem NearScale.control (g : NearScale G c) (h : NearUnit H) (z) (hz : z ∈ disk2) :
    ‖G z*H z‖ ≤ 2*c ∧ c/2 ≤ (G z*H z).re := by
  have hp := g.pos
  have hh : ‖G z*H z-c‖ ≤ c/2 := by
    rw [show G z*H z-c = (G z-c)*H z + c*(H z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine (add_le_add (mul_le_mul (g.close z hz) (h.control z hz).1
      (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left (h.close z hz) hp.le)).trans ?_
    linarith
  have he := norm_sub_norm_le (G z*H z) c
  have hr := Complex.re_le_norm (c-G z*H z)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he
  rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at hr
  constructor <;> linarith

theorem NearScale.bounds (g : NearScale G c) (h : NearUnit H) :
    DiskBound (G*H) 2 (capFactor c) ∧ DiskBound (background G H) 2 (capFactor c) ∧
    c/2 ≤ ((G*H) (-1)).re := by
  have hc := g.pos
  have hp : 2*c ≤ capFactor c := by unfold capFactor; nlinarith [Real.pi_pos]
  have hh : 0 ≤ capFactor c := by linarith
  refine ⟨⟨by norm_num,hh,fun z hz => (g.analytic z hz).mul (h.analytic z hz),
    fun z hz => (g.control h z hz).1.trans hp⟩,⟨by norm_num,hh,?_,?_⟩,
    (g.control h (-1) (by norm_num [disk2])).2⟩
  · intro z hz
    have hs : H z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (.inl (by linarith [(h.control z hz).2]))
    exact (((g.analytic z hz).mul (h.analytic z hz)).mul
      (analyticAt_id.add analyticAt_const)).mul ((h.analytic z hz).clog hs)
  intro z hz
  have hv := h.control z hz
  have hu : ‖z+1‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  rw [background,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (g.control h z hz).1 hu (norm_nonneg _) (by positivity))
    (log_bound (a:=2) (by norm_num) (by linarith : ‖H z‖ ≤ 2) (by linarith))
    (norm_nonneg _) (by positivity)

open Lean in
run_cmd do
  for nm in #[``NearUnit.control,``NearScale.control,``NearScale.bounds] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
