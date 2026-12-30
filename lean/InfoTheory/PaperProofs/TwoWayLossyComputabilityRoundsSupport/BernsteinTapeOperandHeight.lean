import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinMatrixIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPGeneration
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPComputedCertificate

/-! # Register bounds for the objective, right-hand side, and source slope -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

theorem rationalBernsteinDistortionMax_height {k B : ℕ} (hk : 0 < k)
    (d : Fin k → Fin k → ℚ) (hd : ∀ x y, BernsteinRatHeight (d x y) B) :
    BernsteinRatHeight (rationalBernsteinDistortionMax hk d) B := by
  obtain ⟨⟨x, y⟩, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin k × Fin k)))
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩ (fun ij => d ij.1 ij.2)
  unfold rationalBernsteinDistortionMax
  rw [h]
  exact hd x y

theorem rationalBernsteinSourceSlope_height {k l B : ℕ} (hk : 0 < k) (hl : 0 < l)
    (d₁ : Fin k → Fin k → ℚ) (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
    (d₂ : Fin l → Fin l → ℚ) (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
    (lam : ℚ × ℚ) (hlam₁ : BernsteinRatHeight lam.1 B) (hlam₂ : BernsteinRatHeight lam.2 B) :
    BernsteinRatHeight
      (rationalBernsteinSlope k l (rationalBernsteinDistortionMax hk d₁)
        (rationalBernsteinDistortionMax hl d₂) lam) (k * l + 4 * B + 2) := by
  have hM : BernsteinRatHeight (Nat.clog 2 (k * l) : ℚ) (k * l) := by
    apply BernsteinRatHeight.natCast
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k * l)).le).trans
      (Nat.lt_two_pow_self (n := k * l)).le
  exact ((hM.add (hlam₁.mul (rationalBernsteinDistortionMax_height hk d₁ hd₁))).add
    (hlam₂.mul (rationalBernsteinDistortionMax_height hl d₂ hd₂))).mono (by omega)

namespace ArithmeticHeightTrace

def bernsteinObjectiveTrace {k l n : ℕ}
    (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) : ArithmeticHeightTrace ℚ :=
  tensorWeight (fun _ => n) (bernsteinUniformPoint k l)
    (fun j => rational (bernsteinUnitColumn col j : ℚ))

@[simp] theorem bernsteinObjectiveTrace_result {k l n : ℕ}
    (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (bernsteinObjectiveTrace col).result = (ArithmeticWork.bernsteinObjectiveWork col).result := by
  simp [bernsteinObjectiveTrace, rational, exact]

theorem bernsteinObjectiveTrace_bounded {k l n : ℕ}
    (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (bernsteinObjectiveTrace col).bounded (tensorTraceWidth ((k - 1) + (l - 1)) n (k + l) 0) := by
  have hX (i) : BernsteinRatHeight (bernsteinUniformPoint k l i) (k + l) := by
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i
    · simpa [bernsteinUniformPoint] using BernsteinRatHeight.one.div
        (BernsteinRatHeight.natCast ((Nat.le_add_right k l).trans (Nat.lt_two_pow_self (n := k + l)).le))
    · simpa [bernsteinUniformPoint] using BernsteinRatHeight.one.div
        (BernsteinRatHeight.natCast ((Nat.le_add_left l k).trans (Nat.lt_two_pow_self (n := k + l)).le))
  have hc (j) : (rational (bernsteinUnitColumn col j : ℚ)).bounded 0 := by
    apply rational_bounded
    by_cases he : j = col
    · simpa [bernsteinUnitColumn, he] using BernsteinRatHeight.one
    · simpa [bernsteinUnitColumn, he] using BernsteinRatHeight.zero
  exact tensorWeight_bounded _ (fun _ => le_refl n) _ hX _ hc (fun _ => rational_mem _)

/-- The rhs arithmetic following the supplied reward evaluation. -/
def bernsteinRhsTrace {k l n N J : ℕ} (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ℚ) (row : BernsteinLPRow k l n N J) :
    ArithmeticHeightTrace ℚ :=
  match row with
  | .inl _ => binary id (· + ·) (rational M) (rational 1)
  | .inr (m, .inl _) =>
      neg (binary id (· + ·) (rational (F m)) (binary id (· / ·) (rational ε) (rational 8)))
  | .inr (_, .inr _) =>
      let d : ℚ := ((k - 1) + (l - 1) : ℕ)
      neg (binary id (· / ·) (rational ε)
        (binary id (· * ·) (rational 16) (binary id (· + ·) (rational d) (rational 1))))

@[simp] theorem bernsteinRhsTrace_result {k l n N J : ℕ} (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ℚ) (row : BernsteinLPRow k l n N J) :
    (bernsteinRhsTrace M ε F row).result =
      (ArithmeticWork.bernsteinRhsWork M ε (fun m => ArithmeticWork.exact (F m)) row).result := by
  rcases row with p | ⟨m, u | w⟩ <;> rfl

theorem bernsteinRhsTrace_bounded {k l n N J B : ℕ} {M ε : ℚ}
    (hM : BernsteinRatHeight M B) (hε : BernsteinRatHeight ε B)
    (F : BernsteinSimplexNumerators k l N → ℚ) (hF : ∀ m, BernsteinRatHeight (F m) B)
    (row : BernsteinLPRow k l n N J) :
    (bernsteinRhsTrace M ε F row).bounded (2 * B + k + l + 6) := by
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  have hd : BernsteinRatHeight d (k + l) :=
    BernsteinRatHeight.natCast ((by omega : (k - 1) + (l - 1) ≤ k + l).trans
      Nat.lt_two_pow_self.le)
  have h8 : BernsteinRatHeight (8 : ℚ) 3 := BernsteinRatHeight.natCast (by decide)
  have h16 : BernsteinRatHeight (16 : ℚ) 4 := BernsteinRatHeight.natCast (by decide)
  rcases row with p | ⟨m, u | w⟩
  · have hAdd := binary_bounded (encode := id) (f := (· + ·))
      ((rational_bounded hM).mono (Nat.le_succ B))
      ((rational_bounded BernsteinRatHeight.one).mono (Nat.zero_le (B + 1)))
      (by simpa [rational, exact] using hM.add BernsteinRatHeight.one)
    exact hAdd.mono (by omega)
  · let divε := binary id (· / ·) (rational ε) (rational 8)
    have hDiv : divε.bounded (B + 3) :=
      binary_bounded ((rational_bounded hε).mono (Nat.le_add_right _ _))
        ((rational_bounded h8).mono (Nat.le_add_left _ _)) (hε.div h8)
    let a := binary id (· + ·) (rational (F m)) divε
    have hAdd : a.bounded (B + (B + 3) + 1) :=
      binary_bounded ((rational_bounded (hF m)).mono (by omega)) (hDiv.mono (by omega))
        ((hF m).add (hε.div h8))
    exact (neg_bounded hAdd (Set.mem_insert _ _)).mono (by omega)
  · let a := binary id (· + ·) (rational d) (rational 1)
    let b := binary id (· * ·) (rational 16) a
    have ha : a.bounded (k + l + 1) :=
      binary_bounded ((rational_bounded hd).mono (Nat.le_succ _))
        ((rational_bounded BernsteinRatHeight.one).mono (Nat.zero_le _))
        (by simpa [rational, exact] using hd.add BernsteinRatHeight.one)
    have hB : b.bounded (4 + (k + l + 1)) :=
      binary_bounded ((rational_bounded h16).mono (Nat.le_add_right _ _))
        (ha.mono (Nat.le_add_left _ _)) (h16.mul (ha _ (Set.mem_insert _ _)))
    let c := binary id (· / ·) (rational ε) b
    have hc : c.bounded (B + (4 + (k + l + 1))) :=
      binary_bounded ((rational_bounded hε).mono (Nat.le_add_right _ _))
        (hB.mono (Nat.le_add_left _ _)) (hε.div (hB _ (Set.mem_insert _ _)))
    exact (neg_bounded hc (Set.mem_insert _ _)).mono (by omega)

end ArithmeticHeightTrace

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
