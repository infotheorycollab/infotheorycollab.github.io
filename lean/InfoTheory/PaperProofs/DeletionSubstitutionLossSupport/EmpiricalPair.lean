import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridAverage
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputComparison
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology
open Profile (plainSignal signal taperMap)
open Quadratic (idealStat boxTest meanStat Bins)
variable {ι : Type} [Fintype ι]
variable {n b m k R L : ℕ} [NeZero R] {δ s T B q u H h ρ ε : ℝ}
noncomputable section

theorem expected_sqrt (P : ProbDist ι) (hT : 0 < T) (hB : 0 < B) (hu : 0 < u)
    {f g : ι → ℝ} (hf : ∀ i, f i ^ 2 ≤ g i)
    (hg : ∑ i, P.pmf i * g i ≤ 400000*T*B*u^2) :
    √(T*B) * ∑ i, P.pmf i * f i ≤ 1000*T*B*u := by
  let a := 1000*√(T*B)*u
  have hh (i : ι) : 2*a*f i ≤ g i + a^2 := by nlinarith [hf i,sq_nonneg (f i-a)]
  have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hh i) (P.nonneg i)
  simp only [mul_add,mul_left_comm (P.pmf _) (2*a),Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,P.sum_one,one_mul] at hv
  unfold a at hv
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)] at hv
  apply le_of_mul_le_mul_left _ hu
  nlinarith [show 0 ≤ T*B*u^2 by positivity]

abbrev hidden (n : ℕ) := Word n × Word n

def empiricalCell (b m R L : ℕ) [NeZero R] (i : hidden n) :=
  micro b m R L (extract i.2 i.1)

theorem empirical_pair (P : ProbDist (hidden n)) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B) (hu : 0 < u) (hT : 0 < T)
    (hm : 1 ≤ m) (hL : 0 < L)
    (hg : ∑ i, P.pmf i * gridCharge δ s b m R L (extract i.2 i.1)
      ≤ 400000*T*B*u^2) :
    Shift.divergence P (signal δ s ∘ empiricalCell b m R L) ≤
      Shift.divergence P (plainSignal δ s ∘ empiricalCell b m R L) + 1000*T*B*u ∧
    √(T*B) * (∑ i, P.pmf i *
      ‖plainSignal δ s (empiricalCell b m R L i)-idealStat (b := b) (m := m) δ s R L (extract i.2 i.1)‖)
      ≤ 1000*T*B*u := by
  have hB' : 0 < B := by rw [← hB]; positivity
  let x : hidden n → Profile.Flat b m := plainSignal δ s ∘ empiricalCell b m R L
  let z : hidden n → Profile.Plane b m := signal δ s ∘ empiricalCell b m R L
  have hx (i : hidden n) : ‖x i‖ ≤ √(T*B) := by
    rw [← ht,← hB]
    exact Profile.plain_bound hd.le hs.le _
  have hz (i : hidden n) : ‖z i‖ ≤ √(T*B) := by
    rw [← ht,← hB]
    exact Profile.signal_bound hd.le hs.le _
  have htaper (i) : ‖(taperMap ∘ x) i‖ ≤ √(T*B) :=
    (Profile.taper_norm _).trans (hx i)
  have hh := Profile.finite_divergence_diff P hz htaper
  have h1 := expected_sqrt P hT hB' hu
    (f := fun i => ‖z i-(taperMap ∘ x) i‖)
    (fun i => taper_charge (extract i.2 i.1) hd hs hm) hg
  constructor
  · exact (sub_le_iff_le_add'.mp (hh.trans h1)).trans
      (add_le_add (Profile.taper_divergence P x) le_rfl)
  exact expected_sqrt P hT hB' hu (fun i => plain_charge (extract i.2 i.1) hd hs hL) hg

end

run_cmd do
  for result in #[``expected_sqrt, ``empirical_pair] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
