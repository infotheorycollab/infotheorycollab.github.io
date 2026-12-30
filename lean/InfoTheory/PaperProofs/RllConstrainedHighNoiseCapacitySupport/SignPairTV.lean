import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenWindow

/-! The law of an ordered pair of binary signs is determined by
the marginal means and the product moment. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

def fairPair (c : ℝ) (hc : |c| ≤ 1) : ProbDist (Bool × Bool) where
  pmf z := (1+spin z.1*spin z.2*c)/4
  nonneg z := by
    rw [abs_le] at hc
    rcases z with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [spin] <;> linarith
  sum_one := by
    simp [Fintype.sum_prod_type,spin]
    ring

lemma fairPair_means (c : ℝ) (hc : |c| ≤ 1) :
    av (fairPair c hc) (fun z => spin z.1) = 0 ∧
    av (fairPair c hc) (fun z => spin z.2) = 0 ∧
    av (fairPair c hc) (fun z => spin z.1*spin z.2) = c := by
  simp [av,fairPair,Fintype.sum_prod_type,spin]
  constructor
  · ring
  ring

def lagPair (S : StationaryInput) (k : ℕ) :=
  (S.law (k+1)).map (fun x => (bitAt 0 x,bitAt k x))

theorem lagPair_means (S : StationaryInput) (k : ℕ) :
    av (lagPair S k) (fun z => spin z.1) = S.bias ∧
    av (lagPair S k) (fun z => spin z.2) = S.bias ∧
    av (lagPair S k) (fun z => spin z.1*spin z.2) = (-1:ℝ)^k*S.r k := by
  have he (f : Bool × Bool → ℝ) : av (lagPair S k) f =
      av (S.law (k+1)) (fun x => f (bitAt 0 x, bitAt k x)) := by
    unfold av lagPair
    rw [← sum_pmf_mul_comp]
  have hx (a b : Bool) : spin a * spin b = spin (b ^^ a) := by
    cases a <;> cases b <;> norm_num [spin]
  simp only [he,hx,av_sign]
  refine ⟨S.moments.single _ _ (by omega), S.moments.single _ _ (by omega),?_⟩
  rw [StationaryInput.r,← mul_assoc,← mul_pow]
  norm_num

lemma pair_tv_bound {P Q : ProbDist (Bool × Bool)} {d c e : ℝ}
    (hf : av P (fun z => spin z.1) = d) (hs : av P (fun z => spin z.2) = d)
    (ht : av P (fun z => spin z.1*spin z.2) = c)
    (hf' : av Q (fun z => spin z.1) = 0) (hs' : av Q (fun z => spin z.2) = 0)
    (ht' : av Q (fun z => spin z.1*spin z.2) = e) (hd : 0 ≤ d) :
    tvDistance P Q ≤ d + |c-e|/2 := by
  have hp := P.sum_one
  have hq := Q.sum_one
  simp [Fintype.sum_prod_type,av,spin] at hp hq hf hs ht hf' hs' ht'
  have ha := abs_le.mp (le_refl |c-e|)
  have hb (z : Bool × Bool) : |P.pmf z-Q.pmf z| ≤ (2*d+|c-e|)/4 := by
    rcases z with ⟨u,v⟩
    rw [abs_le]
    cases u <;> cases v <;> constructor <;> linarith
  unfold tvDistance
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => hb z)) (by norm_num : 0 ≤ (1/2:ℝ))).trans ?_
  simp [Fintype.sum_prod_type]
  linarith

end
run_cmd do
  for result in #[``fairPair_means, ``lagPair_means, ``pair_tv_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
