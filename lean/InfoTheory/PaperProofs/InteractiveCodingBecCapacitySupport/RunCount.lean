import InfoTheory.Bridge.CoverThomas
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- The schedule restricted in order to the delivered slots. -/
def deliveredSpeakers {n : ℕ} (speaks erased : Fin n → Bool) : List Bool :=
  (List.ofFn fun i => if erased i then none else some (speaks i)).filterMap id

/-- Keep the number of runs and the last speaker, if present. -/
def appendSpeaker (a : ℕ × Option Bool) (s : Bool) : ℕ × Option Bool :=
  (a.1 + if a.2 = some s then 0 else 1, some s)

def runState (speakers : List Bool) : ℕ × Option Bool :=
  speakers.foldl appendSpeaker (0, none)

def runCount (speakers : List Bool) : ℕ := (runState speakers).1

noncomputable def maskExpect {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ e : Fin n → Bool, (Bridge.iidDist (ProbDist.bernoulli ε hε hε') n).pmf e * f e

theorem maskExpect_snoc {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    maskExpect ε hε hε' f = maskExpect ε hε hε' (fun e =>
      ε * f (Fin.snoc e true) + (1 - ε) * f (Fin.snoc e false)) := by
  classical
  unfold maskExpect
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp
    (fun e => (Bridge.iidDist (ProbDist.bernoulli ε hε hε') (n + 1)).pmf e * f e)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, Bridge.iidDist, Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, ProbDist.bernoulli, Fintype.sum_bool,
    Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem delivered_snoc {n : ℕ} (s e : Fin n → Bool) (b a : Bool) :
    deliveredSpeakers (Fin.snoc s b) (Fin.snoc e a) =
      deliveredSpeakers s e ++ if a then [] else [b] := by
  unfold deliveredSpeakers
  rw [List.ofFn_succ_last]
  simp [Fin.snoc_castSucc, Fin.snoc_last]
  cases a <;> rfl

noncomputable def speakerSign (s : Bool) : ℝ := if s then 1 else -1

private noncomputable def lastSign (a : Option Bool) : ℝ :=
  a.elim 0 speakerSign

private noncomputable def present (a : Option Bool) : ℝ :=
  a.elim 0 (fun _ => 1)

private theorem cast_appendSpeaker (a : ℕ × Option Bool) (b : Bool) :
    ((appendSpeaker a b).1 : ℝ) =
      a.1 + 1 - (present a.2 + speakerSign b * lastSign a.2) / 2 := by
  rcases a with ⟨count, previous⟩
  rcases previous with _ | previous
  · simp [appendSpeaker, present, lastSign]
  · cases previous <;> cases b <;>
      norm_num [appendSpeaker, present, speakerSign, lastSign] <;> ring

noncomputable def meanState {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (s : Fin n → Bool) (f : ℕ × Option Bool → ℝ) : ℝ :=
  maskExpect ε hε hε' (fun e => f (runState (deliveredSpeakers s e)))

private theorem meanState_snoc {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (s : Fin n → Bool) (b : Bool) (f : ℕ × Option Bool → ℝ) :
    meanState ε hε hε' (Fin.snoc s b) f =
      meanState ε hε hε' s (fun a => ε * f a + (1 - ε) * f (appendSpeaker a b)) := by
  unfold meanState
  rw [maskExpect_snoc]
  simp [delivered_snoc, runState, List.foldl_append]

variable {n : ℕ} {ε : ℝ} {hε : 0 ≤ ε} {hε' : ε ≤ 1} (s : Fin n → Bool)

private theorem mean_add (f g : ℕ × Option Bool → ℝ) :
    meanState ε hε hε' s (fun a => f a + g a) =
      meanState ε hε hε' s f + meanState ε hε hε' s g := by
  simp only [meanState, maskExpect, mul_add, Finset.sum_add_distrib]

private theorem mean_scale (c : ℝ) (f : ℕ × Option Bool → ℝ) :
    meanState ε hε hε' s (fun a => c * f a) =
      c * meanState ε hε hε' s f := by
  simp only [meanState, maskExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mean_const (c : ℝ) : meanState ε hε hε' s (fun _ => c) = c := by
  unfold meanState maskExpect
  rw [← Finset.sum_mul, (Bridge.iidDist (ProbDist.bernoulli ε hε hε') n).sum_one, one_mul]

private theorem meanState_present :
    meanState ε hε hε' s (fun a => present a.2) = 1 - ε ^ n := by
  induction n with
  | zero => simp [meanState, maskExpect, deliveredSpeakers, runState, present, Bridge.iidDist]
  | succ n ih =>
    rw [← Fin.snoc_init_self s, meanState_snoc]
    change meanState ε hε hε' (Fin.init s)
      (fun a => ε * present a.2 + (1 - ε) * 1) = _
    rw [mean_add, mean_scale, ih, mean_const, pow_succ]
    ring

noncomputable def meanLast := meanState ε hε hε' s (fun a => lastSign a.2)

theorem meanLast_snoc (b : Bool) :
    meanLast (hε := hε) (hε' := hε') (Fin.snoc s b) =
      ε * meanLast (hε := hε) (hε' := hε') s + (1 - ε) * speakerSign b := by
  simp only [meanLast, meanState_snoc, appendSpeaker, lastSign, Option.elim_some,
    mean_add, mean_scale, mean_const]

noncomputable def meanRuns := meanState ε hε hε' s (fun a => (a.1 : ℝ))

theorem meanRuns_snoc (b : Bool) :
    meanRuns (hε := hε) (hε' := hε') (Fin.snoc s b) =
      meanRuns (hε := hε) (hε' := hε') s +
        (1 - ε) * (1 + ε ^ n - speakerSign b * meanLast (hε := hε) (hε' := hε') s) / 2 := by
  unfold meanRuns meanLast
  rw [meanState_snoc]
  have changeExpr (a : ℕ × Option Bool) :
      ε * a.1 + (1 - ε) * ((appendSpeaker a b).1 : ℝ) =
        a.1 + (1 - ε) + ((ε - 1) / 2) * present a.2 +
          (((ε - 1) / 2) * speakerSign b) * lastSign a.2 := by
    rw [cast_appendSpeaker]
    ring
  simp only [changeExpr, mean_add, mean_scale, mean_const, meanState_present]
  ring

@[simp] theorem meanLast_zero (s : Fin 0 → Bool) :
    meanLast (hε := hε) (hε' := hε') s = 0 := by
  simp [meanLast, meanState, maskExpect, deliveredSpeakers, runState, lastSign, Bridge.iidDist]

@[simp] theorem meanRuns_zero (s : Fin 0 → Bool) :
    meanRuns (hε := hε) (hε' := hε') s = 0 := by
  simp [meanRuns, meanState, maskExpect, deliveredSpeakers, runState, Bridge.iidDist]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
