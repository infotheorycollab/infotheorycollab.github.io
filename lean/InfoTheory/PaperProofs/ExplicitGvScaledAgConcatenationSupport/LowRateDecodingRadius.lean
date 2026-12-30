import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateJoint
import Lean.Util.CollectAxioms

/-! Binary distance and uniqueness within half the post-erasure distance. -/

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- View the block encoder as one binary word indexed by its outer and inner coordinates. -/
def flatScaledEncoder {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) (f : C.code) :
    Fin n × Fin m → ZMod 2 :=
  fun ij => scaledEncoder iso G C α f ij.1 ij.2

/-- The distance between two binary images is the weight of their encoded difference. -/
theorem flatScaledEncoder_hammingDist
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) (f v : C.code) :
    hammingDist (flatScaledEncoder iso G C α f) (flatScaledEncoder iso G C α v) =
      concatWt (fun a => innerEncode G (iso a)) α (f - v).val := by
  let differs := fun ij : Fin n × Fin m =>
    flatScaledEncoder iso G C α f ij ≠ flatScaledEncoder iso G C α v ij
  let nonzeroBit := fun i : Fin n => fun j : Fin m =>
    innerEncode G (iso (α i * (f - v).val i)) j ≠ 0
  change (univ.filter differs).card = ∑ i : Fin n, (univ.filter (nonzeroBit i)).card
  have hCard : (univ.filter differs).card =
      ∑ ij : Fin n × Fin m, if differs ij then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) differs univ)
  rw [hCard, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hBlock : (univ.filter (nonzeroBit i)).card =
      ∑ j : Fin m, if nonzeroBit i j then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) (nonzeroBit i) univ)
  rw [hBlock]
  refine sum_congr rfl fun j _ => ?_
  have h := congrFun (congrFun (map_sub (scaledEncoder iso G C α) f v) i) j
  change innerEncode G (iso (α i * (f - v).val i)) j =
    scaledEncoder iso G C α f i j - scaledEncoder iso G C α v i j at h
  simp only [differs, nonzeroBit, flatScaledEncoder, h, sub_ne_zero]
  split_ifs with hBit
  · apply ite_eq_left
    exact hBit
  · apply ite_eq_right
    exact hBit

/-- The post-erasure distance certifies that any received word within the
specified radius belongs to at most one decoding ball. -/
theorem scaledEncoder_unique_within_radius
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g din erasures radius : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → din ≤ hammingWt (innerEncode G a))
    (α : Fin n → F) (hZeros : n - hammingWt α ≤ erasures)
    (hRadius : 2 * radius < din * (n - (K + g - 1) - erasures))
    (y : Fin n × Fin m → ZMod 2) (f v : C.code)
    (hf : hammingDist (flatScaledEncoder iso G C α f) y ≤ radius)
    (hv : hammingDist (flatScaledEncoder iso G C α v) y ≤ radius) :
    f = v := by
  by_contra hne
  have hSub : (f - v).val ≠ 0 := by
    change f.val - v.val ≠ 0
    exact sub_ne_zero.mpr fun heq => hne (Subtype.ext heq)
  have hWeight :=
    theorem1_injective_and_gmd_dist iso G C hInner α hZeros (f - v).val (f - v).property hSub
  rw [← flatScaledEncoder_hammingDist iso G C α f v] at hWeight
  have hUpper : hammingDist (flatScaledEncoder iso G C α f) (flatScaledEncoder iso G C α v) ≤
      radius + radius := by
    refine (hammingDist_triangle _ y _).trans (add_le_add hf ?_)
    rw [hammingDist_comm]
    exact hv
  omega

/-- Express the post-erasure distance in binary symbols and bound half that
distance by the low-rate quarter-length guarantee. -/
theorem scaledEncoder_lowRate_normalized_halfDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g erasures : ℕ} {x Cr Ce Cp : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 →
      (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ))
    (hZeros : n - hammingWt α ≤ erasures) (hCutoff : (K + g - 1) + erasures ≤ n)
    (hCr : 0 ≤ Cr) (hRate : (k : ℝ) / (m : ℝ) ≤ Cr * x)
    (hPole : ((K + g - 1 : ℕ) : ℝ) / n ≤ Cp * Real.sqrt x)
    (hErase : (erasures : ℝ) / n ≤ Ce * Real.sqrt x)
    (f : Fin n → F) (hf : f ∈ C.code) (hf0 : f ≠ 0) :
    1 / 4 - (Real.sqrt Cr / 2 + (Ce + Cp) / 4) * Real.sqrt x ≤
      (concatWt (fun a => innerEncode G (iso a)) α f : ℝ) / (2 * ((n : ℝ) * (m : ℝ))) := by
  let μ := K + g - 1
  let r := (k : ℝ) / (m : ℝ)
  have hμ : μ ≤ n := by omega
  have hE : erasures ≤ n - μ := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hD := scaledEncoder_weight_of_real_inner_bound iso G C hInner α hZeros f hf hf0
  have hHalf := lowRate_halfDistance_ge hCr hRate
    (show 0 ≤ (erasures : ℝ) / n by positivity)
    (show 0 ≤ (μ : ℝ) / n by positivity) hErase hPole
  refine hHalf.trans ?_
  have hDen : 0 < 2 * ((n : ℝ) * (m : ℝ)) := by positivity
  have hNormalized :
      (1 / 2 - Real.sqrt r) * (1 - (μ : ℝ) / n - (erasures : ℝ) / n) / 2 =
        ((m : ℝ) * (1 / 2 - Real.sqrt r) * ((n - μ - erasures : ℕ) : ℝ)) /
          (2 * ((n : ℝ) * (m : ℝ))) := by
    rw [Nat.cast_sub hE, Nat.cast_sub hμ]
    field_simp [hnR.ne', hmR.ne'] <;> ring
  rw [hNormalized]
  exact div_le_div_of_nonneg_right hD hDen.le

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``flatScaledEncoder, ``flatScaledEncoder_hammingDist,
      ``scaledEncoder_unique_within_radius, ``scaledEncoder_lowRate_normalized_halfDistance] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
