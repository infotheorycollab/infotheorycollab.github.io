import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertTest
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

open Real

lemma mult_pos [DecidableEq Y] (f : X → Y) (x : X) : 0 < multiplicity f x :=
  Finset.card_pos.mpr ⟨x,by simp⟩

lemma weight_pos [DecidableEq Y] (f : X → Y) : 0 < weight f :=
  Finset.prod_pos fun x _ => mult_pos f x

variable [Nonempty X] [DecidableEq Y] [DecidableEq Z]

lemma pmf_count (f : X → Y) (x : X) :
    (ProbDist.uniform.map f).pmf (f x) = (multiplicity f x : ℝ) / Fintype.card X := by
  rw [map_indicator]
  simp only [avg, multiplicity]
  have he (y : X) : (if f y = f x then (1:ℝ) else 0) =
      @ite ℝ (f y = f x) (Classical.propDecidable _) 1 0 := by split_ifs <;> rfl
  simp_rw [← he]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun y => f y = f x) (f := fun _ => (1:ℝ))]
  simp
  ring

lemma entropy_count (f : X → Y) :
    (Fintype.card X:ℝ) * log 2 * shannonEntropy (ProbDist.uniform.map f) =
      Fintype.card X * log (Fintype.card X) - log (weight f) := by
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have hm (x : X) : 0 < (multiplicity f x : ℝ) := by exact_mod_cast mult_pos f x
  let P := ProbDist.uniform.map f
  have he : shannonEntropy P = ∑ y, P.pmf y * (-log (P.pmf y) / log 2) := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold negPLogP log2
    split
    · rename_i h
      simp [le_antisymm h (P.nonneg y)]
    ring
  rw [he]
  unfold P
  rw [map_avg f (fun y => -log ((ProbDist.uniform.map f).pmf y) / log 2)]
  simp only [avg,pmf_count,log_div (hm _).ne' hx.ne',← Finset.sum_div,Finset.sum_neg_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,weight,
    Nat.cast_prod,log_prod (fun x _ => (hm x).ne')]
  field_simp
  ring

def info (f : X → Y) (g : X → Z) :=
  mutualInfo (ProbDist.uniform.map (fun x => (f x,g x)))

lemma info_count (f : X → Y) (g : X → Z) :
    (Fintype.card X:ℝ) * log 2 * info f g =
      (Fintype.card X:ℝ)*log (Fintype.card X) + log (weight (fun x => (f x,g x))) -
        (log (weight f) + log (weight g)) := by
  unfold info mutualInfo
  rw [fst_pair,snd_pair,mul_sub,mul_add,entropy_count,entropy_count,entropy_count]
  ring

/-- Each strict information query is decidable by integer arithmetic,
including equality cases and absent output symbols. -/
theorem strict_iff (f : X → Y) (g : X → Z) (a b : ℕ) :
    strict f g a b = true ↔ (a:ℝ) < (b:ℝ) * info f g := by
  let h := fun x => (f x,g x)
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  have hf : 0 < (weight f:ℝ) := by exact_mod_cast weight_pos f
  have hg : 0 < (weight g:ℝ) := by exact_mod_cast weight_pos g
  have hh : 0 < (weight h:ℝ) := by exact_mod_cast weight_pos h
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have hn := info_count f g
  unfold strict
  rw [decide_eq_true_eq]
  have swap (x y : ℕ) : x < y ↔ (x:ℝ) < y := by norm_cast
  rw [swap]
  push_cast
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul hf.ne' hg.ne',log_pow,log_mul (by positivity) hh.ne',log_pow]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (mul_pos hx hl)]
  push_cast
  constructor <;> intro e <;> linarith only [e,congrArg ((b:ℝ) * ·) hn]

open Lean in
run_cmd do
  for n in #[``mult_pos, ``weight_pos, ``pmf_count, ``entropy_count, ``info, ``info_count, ``strict_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
