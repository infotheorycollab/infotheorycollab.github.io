import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.BasicTools
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.GraphTK33

/-!
# Proposition 1: 13-Vertex Separation `Θ(G₁₃) = 4 < 6029/1501 ≤ ϑ(G₁₃)`

Certifies `n_ϑ ≤ 13` via exact integer-scaled `LDLᵀ` factorization of the integer primal matrix `Z₁₃`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known
open WitsenhausenForestSubadditivity (haemersMinrank)

private def Z13_z : Fin 13 → Fin 13 → ℤ :=
![  ![116, 0, 21, 19, 19, 0, 0, 95, 0, 98, 98, 0, 0],
  ![0, 116, 21, 19, 19, 0, 0, 0, 95, 0, 0, 98, 98],
  ![21, 21, 31, 0, 0, 0, 0, 26, 26, 0, 0, 0, 0],
  ![19, 19, 0, 100, 0, 78, 0, 0, 0, 92, 0, 92, 0],
  ![19, 19, 0, 0, 100, 0, 78, 0, 0, 0, 92, 0, 92],
  ![0, 0, 0, 78, 0, 80, 18, 0, 0, 72, 0, 72, 0],
  ![0, 0, 0, 0, 78, 18, 80, 0, 0, 0, 72, 0, 72],
  ![95, 0, 26, 0, 0, 0, 0, 101, 22, 81, 81, 0, 0],
  ![0, 95, 26, 0, 0, 0, 0, 22, 101, 0, 0, 81, 81],
  ![98, 0, 0, 92, 0, 72, 0, 81, 0, 169, 83, 85, 0],
  ![98, 0, 0, 0, 92, 0, 72, 81, 0, 83, 169, 0, 85],
  ![0, 98, 0, 92, 0, 72, 0, 0, 81, 85, 0, 169, 83],
  ![0, 98, 0, 0, 92, 0, 72, 0, 81, 0, 85, 83, 169]]

private def L13_z : Fin 13 → Fin 13 → ℤ :=
![  ![116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![21, 21, 2714, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![19, 19, (-798 : ℤ), 249018, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![19, 19, (-798 : ℤ), (-22382 : ℤ), 5665900, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 211692, 436449, 37257811, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 4855851, 33971589, 82626104, 0, 0, 0, 0, 0, 0],
  ![95, 0, 1021, (-35207 : ℤ), (-880175 : ℤ), 34326825, 39819117, 172599973, 0, 0, 0, 0, 0],
  ![0, 95, 1021, (-35207 : ℤ), (-880175 : ℤ), 34326825, 39819117, 123095540, 1417299183, 0, 0, 0, 0],
  ![98, 0, (-2058 : ℤ), 191966, (-928264 : ℤ), 36882204, 33841482, 110183500, 16272718, 33774021667, 0, 0, 0],
  ![98, 0, (-2058 : ℤ), (-57722 : ℤ), 4284364, 36202296, 50936538, 110183500, 16272718, (-20083347287 : ℤ), 17939504360, 0, 0],
  ![0, 98, (-2058 : ℤ), 191966, (-928264 : ℤ), 36882204, 33841482, 79554858, 893162860, 3021688315, (-6522139277 : ℤ), 13363734973, 0],
  ![0, 98, (-2058 : ℤ), (-57722 : ℤ), 4284364, 36202296, 50936538, 79554858, 893162860, (-9734004332 : ℤ), (-2273309297 : ℤ), (-8824599367 : ℤ), 1]]

private def d13_z : Fin 13 → ℤ :=
  ![1361499508391238339694064174946901475219923820325441964054236290940852450, 1361499508391238339694064174946901475219923820325441964054236290940852450, 501657888132364900403118708528703564929964561652705218885127594303925, 233687183349614599935594094359964394268189003010681177226846255850, 447750236051362730881379743442661089001828450322800412992577164, 1496301920166998599550298606547289896621373126865707612862516, 51302776235668798841054135112290238356555199549941340352425, 22148660947517524418349868534245639515059301149473523033950, 161403603492933213171575975033292227273318708226451335950, 113771416629869001124198023424283745739139311072901800, 260664723253798552103376297724766919964760633135875035, 658775112555230934898356989678870426474648144011773765, 66349100980254557231594237502824226266493192376496524262335391365481100600]

private def S13_z : ℤ := 157933942973383647404511444293840571125511163157751267830291409749138884200

private theorem d13_nonneg : ∀ k : Fin 13, 0 ≤ d13_z k := by decide
private theorem Z13_zero_edges : ∀ i j : Fin 13, G13.Adj i j → Z13_z i j = 0 := by decide
private theorem Z13_tr : ∑ i : Fin 13, Z13_z i i = 1501 := by decide
private theorem Z13_sum : ∑ i : Fin 13, ∑ j : Fin 13, Z13_z i j = 6029 := by decide

private theorem Z13_ldlt :
    ∀ i j : Fin 13, S13_z * Z13_z i j = ∑ k : Fin 13, d13_z k * (L13_z i k * L13_z j k) := by
  decide

theorem lovaszTheta_G13_ge : (6029 : ℝ) / 1501 ≤ lovaszTheta G13 := by
  let X : Matrix (Fin 13) (Fin 13) ℝ := fun i j => (Z13_z i j : ℝ)
  have hSpos : (0 : ℝ) < (S13_z : ℝ) := by norm_num [S13_z]
  have hpsd : X.PosSemidef := by
    refine posSemidef_of_sum_outer X
      (fun k => (d13_z k : ℝ) / (S13_z : ℝ))
      (fun k => div_nonneg (by exact_mod_cast d13_nonneg k) hSpos.le)
      (fun k i => (L13_z i k : ℝ)) ?_
    intro i j
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Z13_ldlt i j)
    push_cast at h
    have hsum : (∑ k : Fin 13, (d13_z k : ℝ) / (S13_z : ℝ) * ((L13_z i k : ℝ) * (L13_z j k : ℝ))) =
        (∑ k : Fin 13, (d13_z k : ℝ) * ((L13_z i k : ℝ) * (L13_z j k : ℝ))) / (S13_z : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, ← h]
    field_simp
    rfl
  have htr : ∑ i : Fin 13, X i i = 1501 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) Z13_tr
    simpa [X] using h
  have hsum : ∑ i : Fin 13, ∑ j : Fin 13, X i j = 6029 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) Z13_sum
    simpa [X] using h
  have hzero : ∀ i j : Fin 13, G13.Adj i j → X i j = 0 := by
    intro i j hadj
    dsimp [X]
    exact_mod_cast Z13_zero_edges i j hadj
  have hge := lovaszTheta_ge_of_primal_psd G13 X hpsd (by linarith) hzero
  rw [htr, hsum] at hge
  exact hge

/-- Proposition 1 (`prop:G13`): `α(G₁₃) = Θ(G₁₃) = minrk_{𝔽₃}(G₁₃) = 4 < 6029/1501 ≤ ϑ(G₁₃)`. -/
theorem proposition_G13 :
    indepNumber G13 = 4 ∧
    shannonCapacity G13 = 4 ∧
    haemersMinrank (ZMod 3) G13 = 4 ∧
    (4 : ℝ) < (6029 : ℝ) / 1501 ∧
    (6029 : ℝ) / 1501 ≤ lovaszTheta G13 := by
  obtain ⟨hα, hΘ, hmr⟩ := G13_alpha_capacity_minrank
  exact ⟨hα, hΘ, hmr, by norm_num, lovaszTheta_G13_ge⟩

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
