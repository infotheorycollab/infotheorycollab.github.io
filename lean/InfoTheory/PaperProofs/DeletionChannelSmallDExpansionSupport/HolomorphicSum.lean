import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.NormalSeries
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TermBound

/-! Joint holomorphy of the expected mixed log count series under a complex family of cylinder weights with a uniform spatial bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Mask

def domain (τ : ℝ) := {p : ℂ × ℂ | ‖p.1‖ < τ ∧ ‖p.2‖ < 1/10000}

def extension (W : ℂ → List Bool → ℂ) (p : ℂ × ℂ) :=
  ∑' k : ℕ, term (W p.1) p.2 (k+2)

structure Family (W : ℂ → List Bool → ℂ) (τ B : ℝ) : Prop where
  rad : 0 < τ
  nonneg : 0 ≤ B
  diff : ∀ x, DifferentiableOn ℂ (fun t => W t x) {t | ‖t‖ < τ}
  bound : ∀ t, ‖t‖ < τ → ∀ x, ‖W t x‖ ≤ B * exp ((x.length:ℝ)/10000) / 2^x.length

variable {W : ℂ → List Bool → ℂ} {τ B : ℝ}

theorem open_domain (τ : ℝ) : IsOpen (domain τ) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

theorem Family.term_diff (h : Family W τ B) (k : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => term (W p.1) p.2 (k+2)) (domain τ) := by
  have hh (w) : DifferentiableOn ℂ (fun p : ℂ × ℂ => W p.1 w) (domain τ) :=
    (h.diff w).comp differentiableOn_fst (fun _ hp => hp.1)
  have hw {m : ℕ} (D : Word m) :
      DifferentiableOn ℂ (fun p : ℂ × ℂ => weightC p.2 D) (domain τ) := by
    have hd : DifferentiableOn ℂ (fun z : ℂ => weightC z D) Set.univ := by
      unfold weightC
      apply DifferentiableOn.fun_finsetProd
      intro i _
      by_cases hi : D i = true <;> simp [hi] <;> fun_prop
    exact hd.comp differentiableOn_snd (fun _ _ => Set.mem_univ _)
  have ha {m : ℕ} (x : Word m) :
      DifferentiableOn ℂ (fun p : ℂ × ℂ => average p.2 x) (domain τ) := by
    unfold average
    exact DifferentiableOn.fun_sum fun i _ => (hw i).mul_const _
  unfold term
  apply DifferentiableOn.fun_sum
  intro x _
  exact (hh _).mul ((((ha x).add (ha _)).sub (ha _)).sub (ha _))

def majorant (B : ℝ) (n : ℕ) := B * (36*n) * exp (-(n:ℝ)/2000)

theorem majorant_sum (B : ℝ) : Summable (fun k => majorant B (k+2)) := by
  apply (summable_nat_add_iff 2 (f := majorant B)).mpr
  have ht : ‖exp (-1/2000)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    norm_num
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 ht).mul_left (36*B)).congr ?_
  intro k
  rw [pow_one,← exp_nat_mul,majorant,show (k:ℝ)*(-1/2000) = -k/2000 by ring]
  ring

theorem Family.holomorphic (h : Family W τ B) : DifferentiableOn ℂ (extension W) (domain τ) := by
  apply normal_series (open_domain τ) h.term_diff (majorant_sum B)
  intro k p hp
  exact term_bound h.nonneg (h.bound _ hp.1) hp.2.le (by omega)

open Lean in
run_cmd do
  for nm in #[``open_domain,``Family.term_diff,``majorant_sum,``Family.holomorphic] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
