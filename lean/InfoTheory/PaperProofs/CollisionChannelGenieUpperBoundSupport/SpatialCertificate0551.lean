import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Lean.Util.CollectAxioms

/-! Exact coefficients and polynomial positivity for the 551/1000 certificate. -/

open scoped BigOperators unitInterval

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

def certificate0551CoefficientsOne : Fin 13 → ℝ :=
  ![208046, 1327287, -4721640, 13254743, -20487310, 23535318, -19859705,
    13865768, -7026116, 3146124, -428456, 546119, 449000]

def certificate0551CoefficientsTwo : Fin 13 → ℝ :=
  ![550429, 507553, 572088, 903789, -824382, 2463843, -1999893, 2774238,
    -1202521, 1480203, 243576, 721813, 655813]

private def certificateBernstein (coeff : Fin 13 → ℝ) (z : ℝ) : ℝ :=
  ∑ k : Fin 13, coeff k * ((12 : ℕ).choose k : ℝ) * z ^ (k : ℕ) * (1 - z) ^ (12 - (k : ℕ))

def certificate0551PsiOne (x : ℝ) : ℝ :=
  certificateBernstein certificate0551CoefficientsOne (Real.exp (-(7 / 20 : ℝ) * x)) / 1000000

def certificate0551PsiTwo (x : ℝ) : ℝ :=
  certificateBernstein certificate0551CoefficientsTwo (Real.exp (-(7 / 20 : ℝ) * x)) / 1000000

private def certificate0551Gap (k : Fin 13) : ℝ :=
  551000 - certificate0551CoefficientsOne k

private theorem certificateBernstein_nonneg (coeff : Fin 13 → ℝ) (z : ℝ)
    (hc : ∀ i, 0 ≤ coeff i) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein coeff z := by
  unfold certificateBernstein
  apply Finset.sum_nonneg
  intro i _
  have hz₁ : 0 ≤ z := hz.1
  have hz₂ : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hci := hc i
  positivity

-- These exact changes of variable are the dyadic Bernstein subdivision
-- identities. The arithmetic proof checks the listed coefficients.

private def certificate_one_piece0 : Fin 13 → ℝ :=
  ![208046, (1951425 / 4), 319656, (6106987 / 32), (5474971 / 32), (222416151 / 1024), (1145607769 / 4096), (5395288763 / 16384), (11661544997 / 32768), (94578358161 / 262144), (183617644643 / 524288), (1388674305095 / 4194304), (324010539599 / 1048576)]

private theorem certificate_one_piece0_eq (z : ℝ) :
    certificateBernstein certificate0551CoefficientsOne (z / 4) =
      certificateBernstein certificate_one_piece0 z := by
  norm_num [certificateBernstein, certificate0551CoefficientsOne, certificate0551CoefficientsOne,
    certificate_one_piece0, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_one_piece0_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_one_piece0 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_one_piece0]

private def certificate_one_piece1 : Fin 13 → ℝ :=
  ![(324010539599 / 1048576), (1203410011697 / 4194304), (274603142587 / 1048576), (251159704579 / 1048576), (29385389305 / 131072), (56883230149 / 262144), (14155519281 / 65536), (14305869143 / 65536), (453710937 / 2048), (3678051737 / 16384), (928980999 / 4096), (936520299 / 4096), (117946143 / 512)]

private theorem certificate_one_piece1_eq (z : ℝ) :
    certificateBernstein certificate0551CoefficientsOne ((z + 1) / 4) =
      certificateBernstein certificate_one_piece1 z := by
  norm_num [certificateBernstein, certificate0551CoefficientsOne, certificate0551CoefficientsOne,
    certificate_one_piece1, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_one_piece1_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_one_piece1 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_one_piece1]

private def certificate_one_piece2 : Fin 13 → ℝ :=
  ![(117946143 / 512), (478833417 / 2048), (60612669 / 256), (30983851 / 128), (32691255 / 128), (4396631 / 16), (18164517 / 64), (9091463 / 32), 351320, (3948113 / 8), (556391 / 2), (995119 / 2), 449000]

private theorem certificate_one_piece2_eq (z : ℝ) :
    certificateBernstein certificate0551CoefficientsOne ((z + 1) / 2) =
      certificateBernstein certificate_one_piece2 z := by
  norm_num [certificateBernstein, certificate0551CoefficientsOne, certificate0551CoefficientsOne,
    certificate_one_piece2, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_one_piece2_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_one_piece2 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_one_piece2]

private def certificate_two_piece0 : Fin 13 → ℝ :=
  ![550429, 528991, (2137623 / 4), (4693141 / 8), (8803943 / 16), (16188897 / 32), (15335141 / 32), (59412083 / 128), (29126087 / 64), (115371503 / 256), (230728003 / 512), (465458633 / 1024), (1891612733 / 4096)]

private theorem certificate_two_piece0_eq (z : ℝ) :
    certificateBernstein certificate0551CoefficientsTwo (z / 2) =
      certificateBernstein certificate_two_piece0 z := by
  norm_num [certificateBernstein, certificate0551CoefficientsTwo, certificate0551CoefficientsOne,
    certificate_two_piece0, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_two_piece0_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_two_piece0 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_two_piece0]

private def certificate_two_piece1 : Fin 13 → ℝ :=
  ![(1891612733 / 4096), (960695467 / 2048), (491234207 / 1024), (252485947 / 512), (130212029 / 256), (16816515 / 32), (34852111 / 64), (18264301 / 32), (2430703 / 4), (5032183 / 8), (2343015 / 4), 688813, 655813]

private theorem certificate_two_piece1_eq (z : ℝ) :
    certificateBernstein certificate0551CoefficientsTwo ((z + 1) / 2) =
      certificateBernstein certificate_two_piece1 z := by
  norm_num [certificateBernstein, certificate0551CoefficientsTwo, certificate0551CoefficientsOne,
    certificate_two_piece1, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_two_piece1_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_two_piece1 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_two_piece1]

private def certificate_gap_piece0 : Fin 13 → ℝ :=
  ![342954, (252575 / 4), 231344, (11525013 / 32), (12157029 / 32), (341807849 / 1024), (1111288231 / 4096), (3632295237 / 16384), (6393623003 / 32768), (49862985839 / 262144), (105265043357 / 524288), (922387198905 / 4194304), (253754836401 / 1048576)]

private theorem certificate_gap_piece0_eq (z : ℝ) :
    certificateBernstein certificate0551Gap (z / 4) =
      certificateBernstein certificate_gap_piece0 z := by
  norm_num [certificateBernstein, certificate0551Gap, certificate0551CoefficientsOne,
    certificate_gap_piece0, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_gap_piece0_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_gap_piece0 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_gap_piece0]

private def certificate_gap_piece1 : Fin 13 → ℝ :=
  ![(253754836401 / 1048576), (1107651492303 / 4194304), (303162233413 / 1048576), (326605671421 / 1048576), (42835282695 / 131072), (87558113851 / 262144), (21954816719 / 65536), (21804466857 / 65536), (674737063 / 2048), (5349532263 / 16384), (1327915001 / 4096), (1320375701 / 4096), (164165857 / 512)]

private theorem certificate_gap_piece1_eq (z : ℝ) :
    certificateBernstein certificate0551Gap ((z + 1) / 4) =
      certificateBernstein certificate_gap_piece1 z := by
  norm_num [certificateBernstein, certificate0551Gap, certificate0551CoefficientsOne,
    certificate_gap_piece1, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_gap_piece1_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_gap_piece1 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_gap_piece1]

private def certificate_gap_piece2 : Fin 13 → ℝ :=
  ![(164165857 / 512), (649614583 / 2048), (80443331 / 256), (39544149 / 128), (37836745 / 128), (4419369 / 16), (17099483 / 64), (8540537 / 32), 199680, (459887 / 8), (545609 / 2), (106881 / 2), 102000]

private theorem certificate_gap_piece2_eq (z : ℝ) :
    certificateBernstein certificate0551Gap ((z + 1) / 2) =
      certificateBernstein certificate_gap_piece2 z := by
  norm_num [certificateBernstein, certificate0551Gap, certificate0551CoefficientsOne,
    certificate_gap_piece2, Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_gap_piece2_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate_gap_piece2 z := by
  refine certificateBernstein_nonneg _ _ (fun j => ?_) hz
  fin_cases j <;> norm_num [certificate_gap_piece2]

private theorem certificate_one_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate0551CoefficientsOne z := by
  by_cases h : z ≤ (1 / 2 : ℝ)
  · by_cases h' : z ≤ (1 / 4 : ℝ)
    · have hu : 4 * z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hp := certificate_one_piece0_nonneg (4 * z) hu
      rw [← certificate_one_piece0_eq] at hp
      convert hp using 2 <;> ring
    · have hz' : (1 / 4 : ℝ) ≤ z := le_of_not_ge h'
      have hu : 4 * z - 1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hp := certificate_one_piece1_nonneg (4 * z - 1) hu
      rw [← certificate_one_piece1_eq] at hp
      convert hp using 2 <;> ring
  · have hz' : (1 / 2 : ℝ) ≤ z := le_of_not_ge h
    have hu : 2 * z - 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hp := certificate_one_piece2_nonneg (2 * z - 1) hu
    rw [← certificate_one_piece2_eq] at hp
    convert hp using 2 <;> ring

private theorem certificate_two_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate0551CoefficientsTwo z := by
  by_cases h : z ≤ (1 / 2 : ℝ)
  · have hu : 2 * z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hp := certificate_two_piece0_nonneg (2 * z) hu
    rw [← certificate_two_piece0_eq] at hp
    convert hp using 2 <;> ring
  · have hz' : (1 / 2 : ℝ) ≤ z := le_of_not_ge h
    have hu : 2 * z - 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hp := certificate_two_piece1_nonneg (2 * z - 1) hu
    rw [← certificate_two_piece1_eq] at hp
    convert hp using 2 <;> ring

private theorem certificate_gap_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ certificateBernstein certificate0551Gap z := by
  by_cases h : z ≤ (1 / 2 : ℝ)
  · by_cases h' : z ≤ (1 / 4 : ℝ)
    · have hu : 4 * z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hp := certificate_gap_piece0_nonneg (4 * z) hu
      rw [← certificate_gap_piece0_eq] at hp
      convert hp using 2 <;> ring
    · have hz' : (1 / 4 : ℝ) ≤ z := le_of_not_ge h'
      have hu : 4 * z - 1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hp := certificate_gap_piece1_nonneg (4 * z - 1) hu
      rw [← certificate_gap_piece1_eq] at hp
      convert hp using 2 <;> ring
  · have hz' : (1 / 2 : ℝ) ≤ z := le_of_not_ge h
    have hu : 2 * z - 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hp := certificate_gap_piece2_nonneg (2 * z - 1) hu
    rw [← certificate_gap_piece2_eq] at hp
    convert hp using 2 <;> ring

private theorem certificate_gap_eq (z : ℝ) :
    certificateBernstein certificate0551Gap z + certificateBernstein certificate0551CoefficientsOne z = 551000 := by
  norm_num [certificateBernstein, certificate0551Gap, certificate0551CoefficientsOne,
    Fin.sum_univ_succ, Nat.choose]
  <;> ring

private theorem certificate_exp_mem (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-(7 / 20 : ℝ) * x) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩

/-- The polynomial parts of condition (P) for the exact printed certificate. -/
theorem certificate0551_P (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ certificate0551PsiOne x ∧ 0 ≤ certificate0551PsiTwo x ∧
      certificate0551PsiOne x ≤ 551 / 1000 := by
  let z := Real.exp (-(7 / 20 : ℝ) * x)
  have hz := certificate_exp_mem x hx
  have hg := certificate_gap_nonneg z hz
  have he := certificate_gap_eq z
  refine ⟨div_nonneg (certificate_one_nonneg z hz) (by norm_num),
    div_nonneg (certificate_two_nonneg z hz) (by norm_num), ?_⟩
  change certificateBernstein certificate0551CoefficientsOne z / 1000000 ≤ _
  linarith only [hg, he]

theorem certificate0551PsiOne_zero : certificate0551PsiOne 0 = 1 - 551 / 1000 := by
  norm_num [certificate0551PsiOne, certificateBernstein, certificate0551CoefficientsOne,
    Fin.sum_univ_succ, Nat.choose]

open Lean Elab Command in
run_cmd do
  for n in [``certificate0551_P, ``certificate0551PsiOne_zero] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
