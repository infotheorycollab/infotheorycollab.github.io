import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertCounts
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

open Bridge

abbrev Demand (net : MultiSourceDAG V K) :=
  {d : Fin V × Fin K // net.dem d.1 d.2 = true}

def Hit (net : MultiSourceDAG V K) (r : ℝ) :=
  ∃ t M : ℕ, ∃ ht : 0 < t, ∃ hm : 0 < M,
    letI : NeZero M := ⟨hm.ne'⟩
    ∃ F : Edge V K t M, valid net F ∧
      ∀ d : Demand net, t*r < info (fun x : Msg K M => x d.val.2) (view net F d.val.1)

def size (s : ℕ) (r : ℝ) := Nat.max 1 (Nat.floor ((2:ℝ)^((s:ℝ)*r)))

lemma size_pos (s : ℕ) (r : ℝ) : 0 < size s r :=
  one_pos.trans_le (le_max_left ..)

lemma size_lower (t : ℕ) (r : ℝ) : t*r - 1 ≤ log2 (size t r) := by
  have hp : 1 ≤ (size t r : ℝ) := by exact_mod_cast size_pos t r
  have hf : (Nat.floor ((2:ℝ)^((t:ℝ)*r)) : ℝ) ≤ (size t r : ℝ) :=
    Nat.cast_le.mpr (le_max_right ..)
  have h : (2:ℝ)^((t:ℝ)*r) ≤ 2 * (size t r : ℝ) := by
    linarith [Nat.lt_floor_add_one ((2:ℝ)^((t:ℝ)*r))]
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2),
    Real.log_mul (by norm_num) (by linarith)] at e
  unfold log2
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  linarith

lemma error_count [Nonempty X] (p : X → Prop) [DecidablePred p] :
    avg (fun x => if p x then 1 else 0) =
      ((Finset.univ.filter p).card:ℝ) / Fintype.card X := by
  simp only [avg]
  rw [← Finset.sum_filter (s := Finset.univ) (p := p) (f := fun _ => (1:ℝ))]
  simp
  ring

lemma fano [NeZero M] (i : Fin K) (f : Msg K M → Y) (g : Y → Fin M) (p : Msg K M → Prop)
    [DecidablePred p] (h : ∀ x, g (f x) ≠ x i → p x) {ε : ℝ}
    (he : ((Finset.univ.filter p).card:ℝ) / ((M^K:ℕ):ℝ) ≤ ε) :
    (1-ε)*log2 M - 1 ≤ info (fun x => x i) f := by
  let P := ProbDist.uniform.map (fun x : Msg K M => (x i,f x))
  have h₁ : estErrorProb P g ≤ ε := by
    have k := map_avg (fun x : Msg K M => (x i,f x))
      (fun y => if g y.2 ≠ y.1 then 1 else 0)
    have e : estErrorProb P g = avg (fun x => if g (f x) ≠ x i then 1 else 0) := by
      simpa [P,estErrorProb,mul_ite] using k
    rw [e]
    refine (avg_mono (g:=fun x => if p x then 1 else 0) ?_).trans ?_
    · intro x
      by_cases a : g (f x) ≠ x i
      · simp [a,h x a]
      simp [a] <;> split <;> norm_num
    rw [error_count]
    simpa only [Msg,Fintype.card_fun,Fintype.card_fin] using he
  have h₂ := fano_inequality_card P g
  have h₃ := Known.binaryEntropy_le_one (estErrorProb_nonneg P g) (estErrorProb_le_one P g)
  have h₄ : shannonEntropy P.fst = log2 M := by
    have he' : P.fst = ProbDist.uniform := by
      unfold P
      rw [fst_pair]
      exact map_eval (X := Fin M) i
    rw [he',Known.shannonEntropy_uniform,Fintype.card_fin]
  have h₅ : 0 ≤ log2 M := div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by norm_num)).le
  rw [Fintype.card_fin] at h₂
  unfold condEntropy at h₂
  change _ ≤ mutualInfo P
  unfold mutualInfo
  linarith [mul_le_mul_of_nonneg_right h₁ h₅]

open Lean in
run_cmd do
  for n in #[``Demand, ``Hit, ``size, ``size_pos, ``size_lower, ``error_count, ``fano] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
