import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.CentralInformation

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.MultipleDescriptionsGeneral
open InfoTheory.Problems.MultiterminalSourceCoding

/-- A finite-alphabet message constrained by an exponential cardinality bound. -/
theorem entropy_cap {m : ℕ} (Q : ProbDist (Fin m)) (hm : 0 < m) {r : ℝ}
    (h : (m : ℝ) ≤ (2 : ℝ) ^ r) : shannonEntropy Q ≤ r := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hc := shannonEntropy_le_log2_card Q
  rw [Fintype.card_fin] at hc
  refine hc.trans ?_
  unfold log2
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_rpow (by norm_num)]
  exact Real.log_le_log (by exact_mod_cast hm) h

/-- Theorem 1(b), finite-block converse. The central budget applies to the
joint message and the side-information cost applies to the reconstruction pair. -/
theorem message_budget (P : ProbDist Bool) (hp : ∀ b, P.pmf b = 1 / 2)
    {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 0 < k)
    (e₁ : (Fin n → Bool) → Fin m) (e₂ : (Fin n → Bool) → Fin k)
    (d₀ : Fin m × Fin k → Fin n → Bool) (d₁ : Fin m → Fin n → Bool)
    (d₂ : Fin k → Fin n → Bool) {D r₁ r₂ : ℝ}
    (hr₁ : (m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ)*r₁))
    (hr₂ : (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ)*r₂))
    (hD : 0 ≤ D)
    (hd : ∑ x, (iidDist P n).pmf x * blockDist binHamming x (d₀ (e₁ x, e₂ x)) ≤ D) :
    mutualInfo ((iidDist P n).map (fun x => (d₁ (e₁ x), d₂ (e₂ x)))) ≤
      (n : ℝ) * (r₁ + r₂ - 1 + binaryEntropy (min D (1 / 2))) := by
  let M := (iidDist P n).map (fun x => (e₁ x, e₂ x))
  have hc : (n : ℝ) * (1 - binaryEntropy (min D (1 / 2))) ≤ shannonEntropy M := by
    rcases le_total D (1 / 2) with h | h
    · rw [min_eq_left h]
      have hb := Known.Certificates.MultiterminalSourceCoding.one_sub_binaryEntropy_le_rateDistortion hp hD h
      exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans
        (rd_le_message_entropy P binHamming hn (fun x => (e₁ x, e₂ x)) d₀ hd)
    · rw [min_eq_right h, Known.binaryEntropy_half, sub_self, mul_zero]
      exact shannonEntropy_nonneg _
  have h₁ := entropy_cap M.fst hm hr₁
  have h₂ := entropy_cap M.snd hk hr₂
  have hinfo : mutualInfo M ≤ (n : ℝ) * (r₁ + r₂ - 1 + binaryEntropy (min D (1 / 2))) := by
    unfold mutualInfo
    linarith
  have hi := mutualInfo_map_prodMap_le M d₁ d₂
  unfold M at hi
  rw [map_comp_eq] at hi
  exact hi.trans hinfo

run_cmd do
  for result in [``entropy_cap, ``message_budget] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
