import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileStatistic
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixLabels
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileFrame
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real MeasureTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Profile (Space cells width starts signal alignment bridge atomLaw)
open Quadratic (profileCurve profile_statistic modeTest RankMoments timeMesh lagMesh meanStat labelError)
variable {n k b m h : ℕ} {δ s T B ε ρ q : ℝ}
variable {ι α : Type} [Fintype ι] [Fintype α]
noncomputable section

def maskLaw (q : ℝ) (n : ℕ) : ProbDist (Word n) := by
  classical
  exact if hq : q ∈ Interior then masks hq n else ProbDist.uniform

theorem maskLaw_eq (hq : q ∈ Interior) (n : ℕ) : maskLaw q n = masks hq n := by
  unfold maskLaw
  rw [dif_pos hq]

abbrev Input (p : Path) (T : ℝ) := ∀ j, ProbDist (Word (sites p T j))

def RankInput (p : Path) (T B : ℝ) (Q : Input p T) (r : Quadratic.Test) :=
  RankMoments p T B (fun n => (maskLaw (p.q n) (sites p T n)).prod (Q n))
    (fun _ z => extract z.1 z.2) r

def singleAlignment (T : ℕ) (a : Space (cells T) (width T)) :=
  Profile.alignment (bridge T (starts T)) id (cell T) (lag T) a

/-- A single conditional encoder for one deterministic profile, with a
shape condition on its sampled rank pairs and separate cost bounds. -/
def SingleFrame (p : Path) (T : ℕ) (a : Space (cells T) (width T)) (Q : Input p T) : Prop :=
  RankInput p T ((T:ℝ)^2) Q (profileCurve (cell T) (lag T) a) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior),
    let h := frameSize p (roundMesh T) j
    avgEnergy hr hq (Q j) id ≤ ‖signal (cell T) (lag T) a‖^2/2 + ε ∧
    ∃ G : ∀ k, Guess (Word (sites p T j)) (h*k-h),
      avgPenalty hr hq (Q j) G id ≤ singleAlignment T a + T*frameSlack T + ε

def SingleFrames : Prop :=
  ∀ (p : Path) (T : ℕ), 2 ≤ T → ∀ a : Space (cells T) (width T),
    ∃ Q : Input p T, SingleFrame p T a Q

theorem profile_rank_error (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (a : ι → Space b m) (P : ProbDist ι) (Q : ι → Input p T)
    (h : ∀ i, RankInput p T B (Q i) (profileCurve δ s (a i))) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ hq : p.q j ∈ Interior,
      labelError (modeTest δ s) (timeMesh p T j) (lagMesh p j) (p.ρ j) hq P (signal δ s ∘ a)
        (fun i => Q i j) (fun _ => id) ≤ ε := by
  have hi := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    (profile_statistic p hT hd hs ht hB _ _ (a i) (h i)).const_mul (P.pmf i)
  simp only [mul_zero,Finset.sum_const_zero,Fintype.sum_prod_type,ProbDist.prod,mul_assoc,
    ← Finset.mul_sum] at hi
  filter_upwards [hi.eventually (gt_mem_nhds he)] with j hj hq
  simp only [maskLaw_eq hq] at hj
  exact hj.le

def selectGuess (G : ι → Guess α k) : Guess (ι × α) k where
  law z := (G z.1).law z.2
  pos z := (G z.1).pos z.2

theorem select_penalty (hr : ρ ∈ Interior) (hq : q ∈ Interior)
    (P : ProbDist ι) (Q : ι → ProbDist α) (G : ∀ i : ι, ∀ k, Guess α (h*k-h))
    (f : ι → α → Word n) :
    avgPenalty hr hq (coupled P Q) (fun k => selectGuess (fun i => G i k)) (Function.uncurry f) =
      ∑ i, P.pmf i * avgPenalty hr hq (Q i) (G i) (f i) := by
  simp only [avgPenalty,← mul_div_assoc,← Finset.sum_div]
  congr 1
  rw [show (∑ i, P.pmf i * ∑ r : Fin h, ∑ u, (masks hq n).pmf u *
      penaltyAt hr (Q i) (G i) r (retained u (f i))) =
    ∑ r : Fin h, ∑ i, P.pmf i * ∑ u, (masks hq n).pmf u *
      penaltyAt hr (Q i) (G i) r (retained u (f i)) by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]]
  apply Finset.sum_congr rfl
  intro r _
  rw [Quadratic.weighted_swap P (masks hq n)
    (fun i u => penaltyAt hr (Q i) (G i) r (retained u (f i)))]
  simp only [penaltyAt,coupled,selectGuess,retained,Function.uncurry,
    Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

end

run_cmd do
  for result in #[``maskLaw_eq, ``profile_rank_error, ``select_penalty] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
