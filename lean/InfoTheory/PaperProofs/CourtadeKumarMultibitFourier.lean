import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Corollaries
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Lemma8
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.FangHuang

/-!
# A density-free level-one inequality (paper module)

Paper: *A Density-Free Level-One Inequality on the Boolean Cube, with Applications to Average
Distance and Three-Bit Quantization* (`paper/courtade-kumar-multibit-fourier`).

Formalized results: every numbered result of the paper, all over the cube
`Cube n = Fin n → Fin 2` with the uniform measure, with no hypotheses beyond those printed.
Lemma numbers follow the current paper; identifier names (`lemma3`, `lemma4`, `lemma8_sign`,
module `Lemma8`) keep the numbering of an earlier draft.

* Lemma 1 (`lemma1` = `fangHuangMajorant_holds`, `FangHuang.lean`): the Fang–Huang two-cosine
  majorant (arXiv:2610.40486v1, Lemma 2.3, inequality part), proved here.  The support lemmas
  carry it as a hypothesis `hFH : FangHuangMajorant`; the theorems below discharge it.
* Lemma 2 (`lemma3`; parts `W_le_half`, `fwy_eq`): `W(A) ≤ a/2`, equality iff codimension one
  or two.
* Lemma 3 (`lemma4`; general threshold `stoploss`): variable-threshold stop-loss.
* Lemma 4 (`free_coords`): `∑_{i∈U} Ĥ(i)² ≤ 2d² ln(2/d)`.
* Lemma 5 (`rounding`): Fourier rounding to a codimension-two subcube.
* Lemma 6 (`localW`): local level-one comparison.
* Lemma 7 (`lemma7_rescaled`, `lemma8_sign`): the rescaled two-cosine bound and its sign
  statements; the box certificate is checked by kernel evaluation.
* Theorem 1 (`theorem1`): `W(A) ≤ a² + a/4`, equality iff codimension two or three.
* Corollary 1 (`corollary1`) and Corollary 2 (`corollary2`, `corollary2_three`, `Bcoef_two`).
-/

open InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- **Lemma 1** (Fang–Huang majorant), proved. -/
theorem lemma1 : FangHuangMajorant := fangHuangMajorant_holds

/-- **Theorem 1.** For every nonempty `A`, `W(A) ≤ a² + a/4`, with equality if and only if `A`
is a subcube of codimension two or three. -/
theorem theorem1 {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) :
    W A ≤ mass A ^ 2 + mass A / 4 ∧
      (W A = mass A ^ 2 + mass A / 4 ↔
        ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 2 ∨ I.card = 3) ∧ A = subcube I σ) :=
  levelone fangHuangMajorant_holds hA

/-- **Corollary 1 (average distance).** -/
theorem corollary1 {n : ℕ} {C : Finset (Cube n)} (hC : C.Nonempty) :
    ((n : ℝ) - 1) / 2 - 2 ^ n / (8 * C.card) ≤ avgDist C ∧
      (avgDist C = ((n : ℝ) - 1) / 2 - 2 ^ n / (8 * C.card) ↔
        ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 2 ∨ I.card = 3) ∧ C = subcube I σ) :=
  avg_distance fangHuangMajorant_holds hC

/-- **Corollary 2, general bound** `B(f) ≤ 1 + M/4`. -/
theorem corollary2 {n K : ℕ} (f : Cube n → Fin K) : Bcoef f ≤ 1 + K / 4 :=
  Bcoef_le fangHuangMajorant_holds f

/-- **Corollary 2, three bits.** `B(f) ≤ 3`, with equality iff every cell is a codimension-three
subcube.  (The two-bit part is `Bcoef_two`.) -/
theorem corollary2_three {n : ℕ} (f : Cube n → Fin 8) :
    Bcoef f ≤ 3 ∧ (Bcoef f = 3 ↔
      ∀ u, ∃ (I : Finset (Fin n)) (σ : Cube n), I.card = 3 ∧ cell f u = subcube I σ) :=
  Bcoef_three fangHuangMajorant_holds f

/-- **Lemma 7, inequality (rescaled two-cosine bound).** -/
theorem lemma7_rescaled {n : ℕ} (m : Fin n → ℝ) {v : ℝ}
    (hv : ∑ i, m i ^ 2 = v) (hv0 : 0 < v) :
    avg (fun x => max (|rsum m x| - (v + 1) / 2) 0) ≤
      1 / 4 - Mvw v (fun i => αv v * m i) :=
  rescaled_bound fangHuangMajorant_holds m hv hv0

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.fangHuangMajorant_at_zero,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.W_le_half,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.fwy_eq,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.stoploss,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.lemma3,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.lemma4,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.free_coords,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.rounding,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.localW,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.rescaled_bound,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.lemma8_sign,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.holder_case,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.subcube_attains,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.levelone,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.theorem1,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.avg_distance,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.Bcoef_le,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.Bcoef_three,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.Bcoef_two,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.fangHuangMajorant_holds,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.lemma1,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.corollary1,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.corollary2,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.corollary2_three,
      ``InfoTheory.PaperProofs.CourtadeKumarMultibitFourier.lemma7_rescaled] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
