import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryObjective
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointMain
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthExpansion

/-!
# Agreement of the signed objective with endpoint binary signaling
-/

open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The divergence on the binary face is the actual endpoint-mixture
divergence, independent of the proposed middle location. -/
theorem centeredPoissonTernaryDiv_binary_eq {b a p t s : ℝ} :
    centeredPoissonTernaryDiv b ((a, p, 0, t), s) =
      poissonKL ((b + (a + s) / 2) ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p) := by
  let L := b ^ 2
  let U := (b + a) ^ 2
  let M := (b + (a + t) / 2) ^ 2
  change poissonKL ((b + (a + s) / 2) ^ 2)
    (fun y => (1 - p - 0) * poissonPmf L y + 0 * poissonPmf M y + p * poissonPmf U y) = _
  have hU : b ^ 2 + (2 * b * a + a ^ 2) = U := by dsimp [U]; ring
  congr 1
  funext y
  rw [twoPointQ, hU]
  simp [L]

/-- The smooth signed ternary objective equals the endpoint binary
mutual information along its binary face. -/
theorem centeredPoissonTernaryMI_binary_eq {b a p t : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    centeredPoissonTernaryMI b (a, p, 0, t) = binaryMI (b ^ 2) (2 * b * a + a ^ 2) p := by
  have hleft : (b + (a + -a) / 2) ^ 2 = b ^ 2 := by ring
  have hright : (b + (a + a) / 2) ^ 2 = b ^ 2 + (2 * b * a + a ^ 2) := by ring
  have hA : 0 < 2 * b * a + a ^ 2 := by positivity
  rw [binaryMI_eq_avg_KL (sq_pos_of_pos hb) hA hp₀ hp₁]
  change (1 - p - 0) * centeredPoissonTernaryDiv b ((a, p, 0, t), -a) +
      0 * centeredPoissonTernaryDiv b ((a, p, 0, t), t) +
      p * centeredPoissonTernaryDiv b ((a, p, 0, t), a) = _
  simp only [sub_zero, zero_mul, add_zero, centeredPoissonTernaryDiv_binary_eq, hleft, hright]

/-- Equal endpoint divergences certify optimal binary endpoint weights. -/
theorem binaryMI_le_of_equal_endpoint_divergences {lam A p q : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (htie : poissonKL (lam + A) (twoPointQ lam A p) = poissonKL lam (twoPointQ lam A p)) :
    binaryMI lam A q ≤ binaryMI lam A p := by
  let C := poissonKL lam (twoPointQ lam A p)
  let w := binaryProbDist hq₀ hq₁
  have hn (i : Fin 2) : 0 ≤ binaryPts A i := by fin_cases i <;> simp [binaryPts, hA.le]
  have hrow (i : Fin 2) : poissonKL (binaryPts A i + lam) (twoPointQ lam A p) = C := by
    fin_cases i
    · simp [binaryPts, C]
    · simpa [binaryPts, add_comm A lam, C] using htie
  have hq : binaryMI lam A q = dtpcMINats lam (binaryPts A) w := by
    unfold binaryMI
    rw [dif_pos ⟨hq₀, hq₁⟩]
  rw [hq, dtpcMINats_eq_avg_poissonKL_sub_twoPointQ hlam hA hp₀ hp₁ (binaryPts A) hn w,
    binaryMI_eq_avg_KL hlam hA hp₀ hp₁, htie]
  simp only [hrow, ← Finset.sum_mul, w.sum_one, one_mul]
  exact (sub_le_self C (countableRelativeEntropy_twoPointQ_nonneg hlam hA hp₀ hp₁ _ hn w)).trans
    (le_of_eq (by dsimp [C]; ring))

/-- On a balanced endpoint prior, the actual binary profile contrast is
exactly the middle equation of the ternary KKT system. -/
theorem centeredBinary_midContrast_eq_ternaryKKT {b a p t : ℝ}
    (hbal : poissonKL ((b + a) ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p) =
      poissonKL (b ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p)) :
    (poissonTernaryKKTSystem b (a, p, 0, t)).1 = 0 ∧
      (poissonTernaryKKTSystem b (a, p, 0, t)).2.1 =
        let Q := twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p
        poissonKL ((b + a / 2 + t / 2) ^ 2) Q -
          (poissonKL (b ^ 2) Q + poissonKL ((b + a) ^ 2) Q) / 2 := by
  let A := 2 * b * a + a ^ 2
  let Q := twoPointQ (b ^ 2) A p
  let D := fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)
  have hleft : D (-a) = poissonKL (b ^ 2) Q := by
    change centeredPoissonTernaryDiv b ((a, p, 0, t), -a) = _
    rw [centeredPoissonTernaryDiv_binary_eq, show b + (a + -a) / 2 = b by ring]
  have hright : D a = poissonKL ((b + a) ^ 2) Q := by
    change centeredPoissonTernaryDiv b ((a, p, 0, t), a) = _
    rw [centeredPoissonTernaryDiv_binary_eq, show b + (a + a) / 2 = b + a by ring]
  have hmid : D t = poissonKL ((b + a / 2 + t / 2) ^ 2) Q := by
    change centeredPoissonTernaryDiv b ((a, p, 0, t), t) = _
    rw [centeredPoissonTernaryDiv_binary_eq, show b + (a + t) / 2 = b + a / 2 + t / 2 by ring]
  change (D a - D (-a) = 0) ∧
    (D t - D (-a) = poissonKL ((b + a / 2 + t / 2) ^ 2) Q -
      (poissonKL (b ^ 2) Q + poissonKL ((b + a) ^ 2) Q) / 2)
  refine ⟨sub_eq_zero.mpr (hright.trans (hbal.trans hleft.symm)), ?_⟩
  rw [hmid, hleft, hbal]
  change _ - poissonKL (b ^ 2) Q = _ - (poissonKL (b ^ 2) Q + poissonKL (b ^ 2) Q) / 2
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonTernaryDiv_binary_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonTernaryMI_binary_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binaryMI_le_of_equal_endpoint_divergences,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinary_midContrast_eq_ternaryKKT] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
