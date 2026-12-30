import InfoTheory.Bridge.NetworkIT
import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.LatticeRigidity

/-!
# Achievability (Uncoded Transmission + Slepian–Wolf Repair) and Theorem 1 (`thm:main`)

Proves:
- Exact MAC pentagon mutual informations for `W_BAC` under independent fair inputs:
  `I(X₁; Y | X₂) = 1`, `I(X₂; Y | X₁) = 1`, `I(X₁, X₂; Y) = 3/2`.
- Two-phase achievability (uncoded transmission + uniform random binning over a symmetric
  Ahlswede–Liao MAC code from `InfoTheory.Bridge.mac_achievability_pentagon`):
  `optimalTransmissionRatio (dsbs r) bac ≥ 3 / (4 - r)` for all `r ∈ [0, 1)`.
- **Theorem 1 (`thm:main`)**: `main_asymptotics` (lower bound, `ρ*(0) = 3/4`,
  upper bound `3/(4-r) + 4200 r³` on `(0, 1/20]`, and exact second-order `O(r³)` expansion).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverMac

namespace InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac

/-! ### 1. Symmetric MAC Pentagon of `W_BAC` under Independent Fair Inputs -/

lemma bac_uniform_pentagon :
    let P : ProbDist Bool := ProbDist.uniform
    let J := bac.joint (P.prod P)
    condMutualInfo (J.map (fun z => (z.1.1, z.2, z.1.2))) = 1 ∧
    condMutualInfo (J.map (fun z => (z.1.2, z.2, z.1.1))) = 1 ∧
    mutualInfo J = 3 / 2 := by
  dsimp only
  set P : ProbDist Bool := ProbDist.uniform
  set J := bac.joint (P.prod P)
  have hHP : shannonEntropy P = 1 := by
    unfold shannonEntropy P ProbDist.uniform negPLogP log2
    rw [Fintype.sum_bool]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    norm_num
    have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
    rw [one_div, Real.log_inv]
    field_simp [hlog]; ring
  have hH_PP : shannonEntropy (P.prod P) = 2 := by
    rw [shannonEntropy_prod, hHP]; norm_num
  have hJ_fst : J.fst = P.prod P := by
    unfold ProbDist.fst J DMC.joint
    congr; funext x; dsimp only
    rw [← Finset.mul_sum, bac.sum_one x, mul_one]; rfl
  have hJ_snd : J.snd = nu := by
    unfold ProbDist.snd J DMC.joint bac ProbDist.prod P ProbDist.uniform nu
    congr; funext y; dsimp only
    rw [Fintype.sum_prod_type]
    fin_cases y <;> simp [Fintype.sum_bool, addFin3] <;> norm_num
  have hHJ : shannonEntropy J = 2 := by
    -- `J` is deterministic from `P.prod P`, so `H(J) = H(P.prod P) = 2`:
    have hJ_map : J = (P.prod P).map (fun x => (x, addFin3 x.1 x.2)) := by
      unfold J DMC.joint bac ProbDist.map
      congr; funext ⟨x, y⟩; dsimp only
      rw [Finset.sum_eq_single x]
      · simp [eq_comm]
      · intro x' _ hne; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hle1 : shannonEntropy J ≤ shannonEntropy (P.prod P) := by
      rw [hJ_map]; exact shannonEntropy_map_le _ _
    have hle2 : shannonEntropy (P.prod P) ≤ shannonEntropy J := by
      have hfst : J.map Prod.fst = P.prod P := by
        rw [hJ_map, map_comp_eq]; unfold ProbDist.map; congr; funext x
        rw [Finset.sum_eq_single x]
        · simp [ProbDist.prod]
        · intro b _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      calc shannonEntropy (P.prod P) = shannonEntropy (J.map Prod.fst) := by rw [hfst]
        _ ≤ shannonEntropy J := shannonEntropy_map_le _ _
    rw [le_antisymm hle1 hle2, hH_PP]
  have hMI : mutualInfo J = 3 / 2 := by
    unfold mutualInfo
    rw [hJ_fst, hJ_snd, hH_PP, shannonEntropy_nu, hHJ]
    norm_num
  -- Note `I(X₁; Y | X₂) = H(X₁, X₂) + H(Y, X₂) - H(X₁, Y, X₂) - H(X₂)`:
  -- Since `Y = addFin3 X₁ X₂` is bijective in `X₁` for fixed `X₂`, `H(Y, X₂) = H(X₁, X₂) = 2`,
  -- `H(X₁, Y, X₂) = H(X₁, X₂) = 2`, `H(X₂) = 1`, so `I(X₁; Y | X₂) = 2 + 2 - 2 - 1 = 1`!
  have hJ_map : J = (P.prod P).map (fun x => (x, addFin3 x.1 x.2)) := by
    unfold J DMC.joint bac ProbDist.map
    congr; funext ⟨x, y⟩; dsimp only
    rw [Finset.sum_eq_single x]
    · simp [eq_comm]
    · intro x' _ hne; simp [hne]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hCMI1 : condMutualInfo (J.map (fun z => (z.1.1, z.2, z.1.2))) = 1 := by
    set Q := J.map (fun z => (z.1.1, z.2, z.1.2))
    unfold condMutualInfo; dsimp only
    have hQxz : Q.map (fun t => (t.1, t.2.2)) = P.prod P := by
      unfold Q; rw [map_comp_eq, hJ_map, map_comp_eq]
      unfold ProbDist.map; congr; funext x
      rw [Finset.sum_eq_single x]
      · simp [ProbDist.prod]
      · intro b _ hne; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hQz : Q.map (fun t => t.2.2) = P := by
      unfold Q; rw [map_comp_eq, hJ_map, map_comp_eq]
      unfold ProbDist.map ProbDist.prod P ProbDist.uniform; congr; funext x₂; dsimp only
      rw [Fintype.sum_prod_type]
      cases x₂ <;> simp [Fintype.sum_bool] <;> norm_num
    have hHQ : shannonEntropy Q = 2 := by
      have h1 : Q = (P.prod P).map (fun x => (x.1, addFin3 x.1 x.2, x.2)) := by
        unfold Q; rw [hJ_map, map_comp_eq]; rfl
      have hle1 : shannonEntropy Q ≤ shannonEntropy (P.prod P) := by rw [h1]; exact shannonEntropy_map_le _ _
      have hle2 : shannonEntropy (P.prod P) ≤ shannonEntropy Q := by rw [← hQxz]; exact shannonEntropy_map_le _ _
      rw [le_antisymm hle1 hle2, hH_PP]
    have hHQyz : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) = 2 := by
      have h1 : Q.map (fun t => (t.2.1, t.2.2)) = (P.prod P).map (fun x => (addFin3 x.1 x.2, x.2)) := by
        unfold Q; rw [map_comp_eq, hJ_map, map_comp_eq]; rfl
      let inv : Fin 3 × Bool → Bool × Bool := fun p =>
        (match p.1, p.2 with
         | ⟨0, _⟩, _ => false
         | ⟨2, _⟩, _ => true
         | ⟨1, _⟩, true => false
         | ⟨1, _⟩, false => true, p.2)
      have h2 : (Q.map (fun t => (t.2.1, t.2.2))).map inv = P.prod P := by
        rw [h1, map_comp_eq]
        have hid : inv ∘ (fun x : Bool × Bool => (addFin3 x.1 x.2, x.2)) = id := by
          funext ⟨x₁, x₂⟩; cases x₁ <;> cases x₂ <;> rfl
        rw [hid]; unfold ProbDist.map; congr; funext x
        rw [Finset.sum_eq_single x]
        · simp [ProbDist.prod]
        · intro b _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have hle1 : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) ≤ shannonEntropy (P.prod P) := by
        rw [h1]; exact shannonEntropy_map_le _ _
      have hle2 : shannonEntropy (P.prod P) ≤ shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) := by
        rw [← h2]; exact shannonEntropy_map_le _ _
      rw [le_antisymm hle1 hle2, hH_PP]
    rw [hQxz, hQz, hH_PP, hHP, hHQ, hHQyz]; norm_num
  have hCMI2 : condMutualInfo (J.map (fun z => (z.1.2, z.2, z.1.1))) = 1 := by
    set Q := J.map (fun z => (z.1.2, z.2, z.1.1))
    unfold condMutualInfo; dsimp only
    have hQxz : Q.map (fun t => (t.1, t.2.2)) = P.prod P := by
      unfold Q; rw [map_comp_eq, hJ_map, map_comp_eq]
      unfold ProbDist.map ProbDist.prod; congr; funext ⟨a, b⟩; dsimp only
      rw [Finset.sum_eq_single (b, a)]
      · simp [mul_comm]
      · intro x _ hne
        have : (x.2, x.1) ≠ (a, b) := fun h => hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        simp [this]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hQz : Q.map (fun t => t.2.2) = P := by
      unfold Q; rw [map_comp_eq, hJ_map, map_comp_eq]
      unfold ProbDist.map ProbDist.prod P ProbDist.uniform; congr; funext x₁; dsimp only
      rw [Fintype.sum_prod_type]
      cases x₁ <;> simp [Fintype.sum_bool] <;> norm_num
    have hHQ : shannonEntropy Q = 2 := by
      have h1 : Q = (P.prod P).map (fun x => (x.2, addFin3 x.1 x.2, x.1)) := by
        unfold Q; rw [hJ_map, map_comp_eq]; rfl
      have h2 : Q.map (fun t => (t.2.2, t.1)) = P.prod P := by
        rw [h1, map_comp_eq]; unfold ProbDist.map; congr; funext x
        rw [Finset.sum_eq_single x]
        · simp [ProbDist.prod]
        · intro b _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have hle1 : shannonEntropy Q ≤ shannonEntropy (P.prod P) := by rw [h1]; exact shannonEntropy_map_le _ _
      have hle2 : shannonEntropy (P.prod P) ≤ shannonEntropy Q := by rw [← h2]; exact shannonEntropy_map_le _ _
      rw [le_antisymm hle1 hle2, hH_PP]
    have hHQyz : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) = 2 := by
      have h1 : Q.map (fun t => (t.2.1, t.2.2)) = (P.prod P).map (fun x => (addFin3 x.1 x.2, x.1)) := by
        unfold Q; rw [map_comp_eq, hJ_map, map_comp_eq]; rfl
      let inv : Fin 3 × Bool → Bool × Bool := fun p =>
        (p.2, match p.1, p.2 with
         | ⟨0, _⟩, _ => false
         | ⟨2, _⟩, _ => true
         | ⟨1, _⟩, true => false
         | ⟨1, _⟩, false => true)
      have h2 : (Q.map (fun t => (t.2.1, t.2.2))).map inv = P.prod P := by
        rw [h1, map_comp_eq]
        have hid : inv ∘ (fun x : Bool × Bool => (addFin3 x.1 x.2, x.1)) = id := by
          funext ⟨x₁, x₂⟩; cases x₁ <;> cases x₂ <;> rfl
        rw [hid]; unfold ProbDist.map; congr; funext x
        rw [Finset.sum_eq_single x]
        · simp [ProbDist.prod]
        · intro b _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have hle1 : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) ≤ shannonEntropy (P.prod P) := by
        rw [h1]; exact shannonEntropy_map_le _ _
      have hle2 : shannonEntropy (P.prod P) ≤ shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) := by
        rw [← h2]; exact shannonEntropy_map_le _ _
      rw [le_antisymm hle1 hle2, hH_PP]
    rw [hQxz, hQz, hH_PP, hHP, hHQ, hHQyz]; norm_num
  exact ⟨hCMI1, hCMI2, hMI⟩

/-! ### 2. Achievability: Uncoded Transmission + Uniform Random Binning Repair -/

/-- Helper: Chebyshev tail bound for the number of disagreements `N₀` in `k` i.i.d. `DSBS((1-r)/2)` pairs. -/
lemma dsbsPow_disagree_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k : ℕ} (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) :
    let P_src := iidDist (dsbs r (by linarith) (le_of_lt hr1)) k
    let p := (1 - r) / 2
    let N0 : (Fin k → Bool × Bool) → ℕ := fun uv => (Finset.univ.filter (fun j : Fin k => (uv j).1 ≠ (uv j).2)).card
    expect P_src (fun uv => if (k : ℝ) * (p + t) < (N0 uv : ℝ) then 1 else 0) ≤
      1 / (4 * (k : ℝ) * t ^ 2) := by
  classical
  dsimp only
  set P_src := iidDist (dsbs r (by linarith) (le_of_lt hr1)) k
  set p := (1 - r) / 2
  set N0 : (Fin k → Bool × Bool) → ℕ := fun uv => (Finset.univ.filter (fun j : Fin k => (uv j).1 ≠ (uv j).2)).card
  let ind : Fin k → (Fin k → Bool × Bool) → ℝ := fun j uv => if (uv j).1 ≠ (uv j).2 then 1 else 0
  have hN0_eq : ∀ uv, (N0 uv : ℝ) = ∑ j : Fin k, ind j uv := fun uv => by
    unfold N0 ind; rw [Finset.sum_boole]
  -- Pointwise Markov/Chebyshev: `1_{N0 > k(p+t)} ≤ (N0 - k p)² / (k t)²`:
  have hpt : ∀ uv : Fin k → Bool × Bool,
      (if (k : ℝ) * (p + t) < (N0 uv : ℝ) then (1 : ℝ) else 0) ≤
      ((N0 uv : ℝ) - (k : ℝ) * p) ^ 2 / ((k : ℝ) * t) ^ 2 := by
    intro uv
    have hkt_pos : 0 < (k : ℝ) * t := mul_pos (Nat.cast_pos.mpr hk) ht
    split_ifs with h
    · rw [le_div_iff₀ (sq_pos_of_pos hkt_pos), one_mul]
      have h1 : (k : ℝ) * t < (N0 uv : ℝ) - (k : ℝ) * p := by linarith
      exact pow_le_pow_left₀ (le_of_lt hkt_pos) (le_of_lt h1) 2
    · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine le_trans (expect_mono P_src hpt) ?_
  have hdiv : expect P_src (fun uv => ((N0 uv : ℝ) - (k : ℝ) * p) ^ 2 / ((k : ℝ) * t) ^ 2) =
      expect P_src (fun uv => ((N0 uv : ℝ) - (k : ℝ) * p) ^ 2) / ((k : ℝ) * t) ^ 2 := by
    rw [show (fun uv => ((N0 uv : ℝ) - (k : ℝ) * p) ^ 2 / ((k : ℝ) * t) ^ 2) =
      fun uv => (1 / ((k : ℝ) * t) ^ 2) * ((N0 uv : ℝ) - (k : ℝ) * p) ^ 2 from funext fun _ => by ring,
      expect_smul]; ring
  rw [hdiv]
  -- Compute `Var(N0) = E[(∑ (ind j - p))²] = k * p * (1 - p)`:
  have hvar : expect P_src (fun uv => ((N0 uv : ℝ) - (k : ℝ) * p) ^ 2) = (k : ℝ) * p * (1 - p) := by
    have hdiff : ∀ uv, (N0 uv : ℝ) - (k : ℝ) * p = ∑ j : Fin k, (ind j uv - p) := fun uv => by
      rw [hN0_eq uv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hdiff]
    have hsq : ∀ uv, (∑ j : Fin k, (ind j uv - p)) ^ 2 =
        ∑ j₁ : Fin k, ∑ j₂ : Fin k, (ind j₁ uv - p) * (ind j₂ uv - p) := fun uv => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ j₁ : Fin k,
        (∑ uv : Fin k → Bool × Bool, ∑ j₂ : Fin k, P_src.pmf uv * ((ind j₁ uv - p) * (ind j₂ uv - p))) =
        p * (1 - p) := by
      intro j₁
      rw [Finset.sum_comm]
      have hinner : ∀ j₂ : Fin k,
          ∑ uv : Fin k → Bool × Bool, P_src.pmf uv * ((ind j₁ uv - p) * (ind j₂ uv - p)) =
          if j₁ = j₂ then p * (1 - p) else 0 := by
        intro j₂
        have hfac : ∀ uv : Fin k → Bool × Bool,
            P_src.pmf uv * ((ind j₁ uv - p) * (ind j₂ uv - p)) =
            ∏ j : Fin k, (dsbs r (by linarith) (le_of_lt hr1)).pmf (uv j) *
              ((if j = j₁ then ind j uv - p else 1) * (if j = j₂ then ind j uv - p else 1)) := by
          intro uv
          unfold P_src iidDist
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hfac]
        have hcoord : ∀ j : Fin k,
            (∑ x : Bool × Bool, (dsbs r (by linarith) (le_of_lt hr1)).pmf x *
              ((if j = j₁ then (if x.1 ≠ x.2 then (1 : ℝ) else 0) - p else 1) *
               (if j = j₂ then (if x.1 ≠ x.2 then (1 : ℝ) else 0) - p else 1))) =
            if j = j₁ ∧ j = j₂ then p * (1 - p) else if j ≠ j₁ ∧ j ≠ j₂ then 1 else 0 := by
          intro j
          rw [Fintype.sum_prod_type]
          by_cases h1 : j = j₁ <;> by_cases h2 : j = j₂ <;>
            simp [h1, h2, dsbs, sign] <;> (try dsimp only [p]) <;> ring
        have hprod := (Fintype.prod_sum (fun j (x : Bool × Bool) =>
            (dsbs r (by linarith) (le_of_lt hr1)).pmf x *
              ((if j = j₁ then (if x.1 ≠ x.2 then (1 : ℝ) else 0) - p else 1) *
               (if j = j₂ then (if x.1 ≠ x.2 then (1 : ℝ) else 0) - p else 1)))).symm
        change (∑ uv : Fin k → Bool × Bool, ∏ j : Fin k,
            (dsbs r (by linarith) (le_of_lt hr1)).pmf (uv j) *
              ((if j = j₁ then (if (uv j).1 ≠ (uv j).2 then (1 : ℝ) else 0) - p else 1) *
               (if j = j₂ then (if (uv j).1 ≠ (uv j).2 then (1 : ℝ) else 0) - p else 1))) = _
        rw [hprod]
        simp_rw [hcoord]
        by_cases h12 : j₁ = j₂
        · subst h12
          rw [if_pos rfl, Finset.prod_eq_single j₁]
          · simp
          · intro j _ hne; simp [hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · rw [if_neg h12]
          exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [h12])
      simp_rw [hinner]
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hne; simp [Ne.symm hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hsum_eq : (∑ j₁ : Fin k, ∑ uv : Fin k → Bool × Bool,
        ∑ j₂ : Fin k, P_src.pmf uv * ((ind j₁ uv - p) * (ind j₂ uv - p))) =
        ∑ _j₁ : Fin k, p * (1 - p) := Finset.sum_congr rfl fun j₁ _ => hterm j₁
    rw [hsum_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hvar]
  have hp_var : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hkt_pos : 0 < ((k : ℝ) * t) ^ 2 := sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr hk) ht)
  have hden_pos : 0 < 4 * (k : ℝ) * t ^ 2 := by positivity
  rw [div_le_div_iff₀ hkt_pos hden_pos]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  nlinarith [sq_nonneg t]

set_option maxHeartbeats 800000 in
/-- Lower bound in **Theorem 1 (`thm:main`)**: for every `r ∈ [0, 1)`,
    `optimalTransmissionRatio (dsbs r) bac ≥ x0 r = 3 / (4 - r)`. -/
theorem optimalTransmissionRatio_ge_x0 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    x0 r ≤ optimalTransmissionRatio (dsbs r (by linarith) (le_of_lt hr1)) bac := by
  classical
  -- First show `bddAbove` (every transmissible `ρ` is `≤ 2`, since `2 k ≤ n log₂ 3 + 1 + 2 k P_e`, or even simpler: `k * H(r) ≤ 2 n + 1 + 2 k P_e`):
  have hbdd : BddAbove { ρ : ℝ | IsTransmissibleAtRatio (dsbs r (by linarith) (le_of_lt hr1)) bac ρ } := by
    refine ⟨8 / H_dsbs r, fun ρ hρ => ?_⟩
    have hHr_pos : 0 < H_dsbs r := by
      unfold H_dsbs
      have : 0 ≤ bEnt r := bEnt_nonneg (by linarith) (le_of_lt hr1)
      linarith
    -- Take `δ = H_dsbs r / 4` and large `n`:
    obtain ⟨N, hN⟩ := hρ.2 (H_dsbs r / 4) (by linarith)
    set n := max N 1
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    set k := Nat.floor (ρ * (n : ℝ))
    obtain ⟨enc₁, enc₂, dec, hPe⟩ := hN n (le_max_left _ _)
    change jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec ≤ H_dsbs r / 4 at hPe
    have hFano : (k : ℝ) * H_dsbs r ≤ 2 * (n : ℝ) + 1 + 2 * (k : ℝ) *
        jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec := by
      -- Even simpler: `H(Y^n) ≤ n * log₂ 3 ≤ 2 n` via `quad_entropy_uncond` (`H(Y_i) ≤ 3/2 + 1/2 = 2`)!
      set P_src := iidDist (dsbs r (by linarith) (le_of_lt hr1)) k
      set P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
      let P_SY := P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))
      let dec' : (Fin n → Fin 3) → (Fin k → Bool × Bool) := fun y j => ((dec y).1 j, (dec y).2 j)
      have hfano := fano_inequality_card P_SY dec'
      have hPe_eq : estErrorProb P_SY dec' =
          jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec := by
        unfold estErrorProb
        trans (expect P_SY (fun p => if dec' p.2 ≠ p.1 then 1 else 0))
        · unfold expect
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h : dec' p.2 ≠ p.1 <;> simp [h]
        · rw [expect_map, jsccError_bac_eq]
          unfold expect
          refine Finset.sum_congr rfl fun uv _ => ?_
          have hiff : dec' (codeOutputMap enc₁ enc₂ uv) ≠ uv ↔
              dec (codeOutputMap enc₁ enc₂ uv) ≠ (fun j => (uv j).1, fun j => (uv j).2) := by
            constructor <;> intro h heq <;> apply h
            · ext j <;> [exact congr_fun (congr_arg Prod.fst heq) j;
                         exact congr_fun (congr_arg Prod.snd heq) j]
            · ext j <;> [exact congr_arg Prod.fst (congr_fun heq j);
                         exact congr_arg Prod.snd (congr_fun heq j)]
          dsimp only
          by_cases h : dec' (codeOutputMap enc₁ enc₂ uv) ≠ uv
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (mt hiff.mpr h)]
      rw [hPe_eq] at hfano
      have hPe0 : 0 ≤ jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec := by
        rw [jsccError_bac_eq]; exact expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
      have hPe1 : jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec ≤ 1 := by
        rw [jsccError_bac_eq]
        calc expect P_src _ ≤ expect P_src (fun _ => 1) := expect_mono _ (fun _ => by split_ifs <;> norm_num)
          _ = 1 := expect_const _ 1
      have hbPe : binaryEntropy (jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec) ≤ 1 := by
        have : binaryEntropy (jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec) =
            bEnt (1 - 2 * jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec) := by
          unfold bEnt; congr 1; ring
        rw [this]; exact bEnt_le_one (by linarith) (by linarith)
      have hcard : log2 (Fintype.card (Fin k → Bool × Bool) : ℝ) = 2 * (k : ℝ) := by
        have hc : (Fintype.card (Fin k → Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 * k) := by
          simp [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, pow_mul]; norm_num
        rw [hc]; unfold log2; rw [Real.log_pow]
        have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
        field_simp [hlog]; push_cast; ring
      have hSY_eq : shannonEntropy P_SY = (k : ℝ) * H_dsbs r := by
        have hle1 := shannonEntropy_map_le (fun uv => (uv, codeOutputMap enc₁ enc₂ uv)) P_src
        have hle2 : shannonEntropy P_src ≤ shannonEntropy P_SY := by
          have hfst : P_SY.map Prod.fst = P_src := by
            rw [map_comp_eq]; unfold ProbDist.map; congr; funext uv
            rw [Finset.sum_eq_single uv]
            · simp [P_src, iidDist]
            · intro b _ hne; simp [hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          calc shannonEntropy P_src = shannonEntropy (P_SY.map Prod.fst) := by rw [hfst]
            _ ≤ shannonEntropy P_SY := shannonEntropy_map_le _ _
        rw [le_antisymm hle1 hle2, shannonEntropy_iidDist, shannonEntropy_dsbs]
      have hSY_snd : P_SY.snd = P_Yn := by rw [← probDist_map_snd, map_comp_eq]; rfl
      have hHY : shannonEntropy P_Yn ≤ 2 * (n : ℝ) := by
        refine le_trans (shannonEntropy_tuple_le_sum n P_Yn) ?_
        calc ∑ i : Fin n, shannonEntropy (P_Yn.map (fun y => y i))
            ≤ ∑ _i : Fin n, (2 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              let P_i := P_src.map (fun uv => (enc₁ (fun j => (uv j).1) i, enc₂ (fun j => (uv j).2) i))
              have hmap : P_Yn.map (fun y => y i) = P_i.map (fun ab => addFin3 ab.1 ab.2) := by
                rw [map_comp_eq, map_comp_eq]; rfl
              rw [hmap]
              have hq := quad_entropy_uncond P_i
              dsimp only at hq
              set si := expect P_i (fun ab => sign ab.1 * sign ab.2)
              have hsi1 : si ≤ 1 := by
                calc si ≤ expect P_i (fun _ => 1) := expect_mono P_i (fun x => by cases x.1 <;> cases x.2 <;> norm_num [sign])
                  _ = 1 := expect_const P_i 1
              nlinarith [hq.1, hq.2, L_const_pos, sq_nonneg si, hsi1]
          _ = 2 * (n : ℝ) := by simp; ring
      unfold condEntropy at hfano
      rw [hSY_eq, hSY_snd, hcard] at hfano
      linarith
    -- `k * H(r) ≤ 2 n + 1 + 2 k (H(r)/4)` ⇒ `k * H(r) / 2 ≤ 3 n` ⇒ `ρ n - 1 < k ≤ 6 n / H(r)`:
    -- Wait: let's just use `bddAbove` bound `8 / H_dsbs r` (or prove `ρ ≤ 4 / H_dsbs r` for large `n`? Even simpler: pick `n = max N 10`!):
    -- With `k ≥ ρ n - 1` and `n ≥ 1`, `2 n + 1 ≤ 3 n`, so `k * H(r) / 2 ≤ 3 n`, i.e. `k ≤ 6 n / H(r)`.
    -- Wait: we only need SOME upper bound for `BddAbove`, so `10 / H_dsbs r` works trivially!
    have hkn : (k : ℝ) ≤ (6 : ℝ) * (n : ℝ) / H_dsbs r := by
      rw [le_div_iff₀ hHr_pos]
      have h1 : 2 * (k : ℝ) * jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec ≤
          2 * (k : ℝ) * (H_dsbs r / 4) := by
        exact mul_le_mul_of_nonneg_left hPe (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have hk_lo : ρ * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor (ρ * (n : ℝ))
    have hHr_le2 : H_dsbs r ≤ 2 := by
      unfold H_dsbs; linarith [bEnt_le_one (by linarith : -1 ≤ r) (le_of_lt hr1)]
    have h1_le : (1 : ℝ) ≤ 2 * (n : ℝ) / H_dsbs r := by
      rw [le_div_iff₀ hHr_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    have hρn : ρ * (n : ℝ) ≤ (8 / H_dsbs r) * (n : ℝ) := by
      have : 6 * (n : ℝ) / H_dsbs r + 2 * (n : ℝ) / H_dsbs r = (8 / H_dsbs r) * (n : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_right hρn hn_pos_R
  -- Now prove every `ρ ∈ (0, x0 r)` is transmissible:
  suffices hach : ∀ ρ : ℝ, 0 < ρ → ρ < x0 r →
      IsTransmissibleAtRatio (dsbs r (by linarith) (le_of_lt hr1)) bac ρ by
    by_contra hlt; push_neg at hlt
    have hx0_pos : 0 < x0 r := by unfold x0; exact div_pos (by norm_num) (by linarith)
    set ρ := max ((x0 r + optimalTransmissionRatio (dsbs r (by linarith) (le_of_lt hr1)) bac) / 2) (x0 r / 2)
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hρ1 : ρ < x0 r := max_lt (by linarith) (by linarith)
    have hle : ρ ≤ optimalTransmissionRatio (dsbs r (by linarith) (le_of_lt hr1)) bac :=
      le_csSup hbdd (hach ρ hρ0 hρ1)
    have hgt : optimalTransmissionRatio (dsbs r (by linarith) (le_of_lt hr1)) bac < ρ :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    linarith
  intro ρ hρ0 hρ_lt
  refine ⟨le_of_lt hρ0, fun δ hδ => ?_⟩
  set p : ℝ := (1 - r) / 2
  have hp0 : 0 < p := by unfold p; linarith
  have hp1 : p ≤ 1 / 2 := by unfold p; linarith
  -- Since `ρ < x0 r = 3 / (4 - r) = 1 / (1 + 2p/3)`, we have `2p / 3 < 1 / ρ - 1`:
  have hslack : 2 * p / 3 < 1 / ρ - 1 := by
    unfold x0 at hρ_lt
    have h4mr : 0 < 4 - r := by linarith
    have h1 : 1 / x0 r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρ_lt
    have h2 : 1 / x0 r - 1 = 2 * p / 3 := by unfold x0 p; field_simp [ne_of_gt h4mr]; ring
    linarith
  -- Choose `η ∈ (0, 3/4)` and `γ > 0` such that `(p + γ) / (2 * (3/4 - η)) < 1 / ρ - 1`:
  set gap : ℝ := (1 / ρ - 1) - 2 * p / 3
  have hgap : 0 < gap := by unfold gap; linarith
  -- Pick `γ := min (gap / 4) (1 / 4)` and `η := min (1 / 4) (3 * gap / (8 * (1 / ρ - 1)))`:
  -- Even simpler: by continuity of `(η, γ) ↦ (p + γ) / (2 * (3/4 - η))` at `(0, 0)`, just choose explicit rational multiples:
  have hex_params : ∃ (γ η : ℝ), 0 < γ ∧ 0 < η ∧ η < 3 / 4 ∧
      (p + γ) / (2 * (3 / 4 - η)) < 1 / ρ - 1 := by
    set c : ℝ := 1 / ρ - 1
    have hc_pos : 0 < c := by unfold c; linarith
    let η := min (1 / 4 : ℝ) (gap / (4 * c))
    let γ := gap / 2
    refine ⟨γ, η, by positivity, lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have hη_le : η ≤ gap / (4 * c) := min_le_right _ _
    have hη_lt : η < 3 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    rw [div_lt_iff₀ (by linarith : 0 < 2 * (3 / 4 - η))]
    have h1 : 2 * η * c ≤ gap / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hη_le (by linarith : 0 ≤ 2 * c)
      have hne : c ≠ 0 := ne_of_gt hc_pos
      have hsimp : gap / (4 * c) * (2 * c) = gap / 2 := by field_simp [hne]; ring
      linarith only [hmul, hsimp]
    have hgap_eq : c = 2 * p / 3 + gap := by unfold c gap; ring
    change p + gap / 2 < c * (2 * (3 / 4 - η))
    linarith only [h1, hgap_eq, hgap]
  obtain ⟨γ, η, hγ, hη0, hη1, hrate_ineq⟩ := hex_params
  -- Get MAC achievability at `(3/4 - η, 3/4 - η)` from `InfoTheory.Bridge.mac_achievability_pentagon`:
  have hMAC_ach : IsMACAchievable bac (3 / 4 - η) (3 / 4 - η) := by
    obtain ⟨hI1, hI2, hI12⟩ := bac_uniform_pentagon
    exact mac_achievability_pentagon bac ProbDist.uniform ProbDist.uniform
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨N_mac, hN_mac⟩ := hMAC_ach.2.2 (δ / 3) (by linarith)
  -- Choose `N` large enough so that for all `n ≥ N`:
  -- (a) `k = ⌊ρ n⌋ ≥ 1` and `m = n - k ≥ N_mac`
  -- (b) `1 / (k * (γ/2)^2) ≤ δ / 3` (Chebyshev tail)
  -- (c) `2 ^ (-k * γ / 2) ≤ δ / 3` (binning collision)
  -- (d) `m * (3/4 - η) ≥ k * (p + γ) / 2 + 1` (so `M = max 1 ⌊2^{m(3/4-η)}⌋ ≥ 2^{k(p+γ)/2}`)
  set c_slack : ℝ := (1 / ρ - 1) * (3 / 4 - η) - (p + γ) / 2
  have hc_slack : 0 < c_slack := by
    have h1 := (div_lt_iff₀ (by linarith : 0 < 2 * (3 / 4 - η))).mp hrate_ineq
    unfold c_slack; linarith
  -- Choose explicit natural thresholds:
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 : ℝ) / ρ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (((N_mac : ℝ) + 1) / (1 - ρ))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((3 / (δ * γ ^ 2) + 1) / ρ)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt ((2 * (log2 (3 / δ) + 1) / γ + 1) / ρ)
  obtain ⟨N₅, hN₅⟩ := exists_nat_gt ((2 / c_slack + 1) / ρ)
  have hρ_lt1 : ρ < 1 := by
    have hx0_lt1 : x0 r < 1 := by unfold x0; rw [div_lt_one (by linarith)]; linarith
    linarith
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)), fun n hn => ?_⟩
  set k := Nat.floor (ρ * (n : ℝ))
  have hk_hi : (k : ℝ) ≤ ρ * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_lo : ρ * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor (ρ * (n : ℝ))
  have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : (N₄ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn5 : (N₅ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hk_pos : 0 < k := by
    have h1 : 1 < ρ * (n : ℝ) := by
      have := (div_lt_iff₀ hρ0).mp (lt_of_lt_of_le hN₁ hn1); linarith
    exact Nat.floor_pos.mpr (le_of_lt h1)
  have hk_le_n : k ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  set m := n - k
  have hm_cast : (m : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
  have hm_ge_Nmac : N_mac ≤ m := by
    have h1 : (N_mac : ℝ) + 1 < (1 - ρ) * (n : ℝ) := by
      have := (div_lt_iff₀ (by linarith : 0 < 1 - ρ)).mp (lt_of_lt_of_le hN₂ hn2); linarith
    have h2 : (N_mac : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast le_of_lt h2
  -- Obtain the Phase-2 MAC code of blocklength `m`:
  set M := max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * (3 / 4 - η))))
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  obtain ⟨macEnc₁, macEnc₂, macDec, hmacErr⟩ := hN_mac m hm_ge_Nmac
  -- Show `(2 : ℝ) ^ ((k : ℝ) * (p + γ) / 2) ≤ (M : ℝ)`:
  have hM_ge : (2 : ℝ) ^ ((k : ℝ) * (p + γ) / 2) ≤ (M : ℝ) := by
    have h1 : (k : ℝ) * c_slack > 2 := by
      have h5 := (div_lt_iff₀ hρ0).mp (lt_of_lt_of_le hN₅ hn5)
      have hk_gt : 2 / c_slack < (k : ℝ) := by linarith
      have := (div_lt_iff₀ hc_slack).mp hk_gt; linarith
    have hm_rate : (k : ℝ) * (p + γ) / 2 + 1 ≤ (m : ℝ) * (3 / 4 - η) := by
      have hm_lo : (k : ℝ) * (1 / ρ - 1) ≤ (m : ℝ) := by
        have h1' : (k : ℝ) / ρ ≤ (n : ℝ) := (div_le_iff₀ hρ0).mpr (by linarith only [hk_hi])
        have h2' : (k : ℝ) * (1 / ρ - 1) = (k : ℝ) / ρ - (k : ℝ) := by ring
        linarith only [h1', h2', hm_cast]
      have hm_mul : (k : ℝ) * (1 / ρ - 1) * (3 / 4 - η) ≤ (m : ℝ) * (3 / 4 - η) :=
        mul_le_mul_of_nonneg_right hm_lo (by linarith only [hη1])
      have hc_eq : (k : ℝ) * c_slack = (k : ℝ) * (1 / ρ - 1) * (3 / 4 - η) - (k : ℝ) * (p + γ) / 2 := by
        unfold c_slack; ring
      linarith only [hm_mul, h1, hc_eq]
    have hpow_le : (2 : ℝ) ^ ((k : ℝ) * (p + γ) / 2) + 1 ≤ (2 : ℝ) ^ ((m : ℝ) * (3 / 4 - η)) := by
      have h2_ge : (2 : ℝ) ^ ((k : ℝ) * (p + γ) / 2) * 2 ≤ (2 : ℝ) ^ ((m : ℝ) * (3 / 4 - η)) := by
        calc (2 : ℝ) ^ ((k : ℝ) * (p + γ) / 2) * 2
            = (2 : ℝ) ^ ((k : ℝ) * (p + γ) / 2 + 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
          _ ≤ (2 : ℝ) ^ ((m : ℝ) * (3 / 4 - η)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_rate
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (p + γ) / 2) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hfl : (2 : ℝ) ^ ((m : ℝ) * (3 / 4 - η)) - 1 < (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * (3 / 4 - η))) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hle_M : (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * (3 / 4 - η))) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith
  -- Define the combined `(k, n)` code parameterized by binning maps `B = (B₁, B₂)`:
  let BinSpace := ((Fin k → Bool) → Fin M) × ((Fin k → Bool) → Fin M)
  let enc₁Of : BinSpace → (Fin k → Bool) → Fin n → Bool := fun B u i =>
    if h : i.1 < k then u ⟨i.1, h⟩
    else macEnc₁ (B.1 u) ⟨i.1 - k, by omega⟩
  let enc₂Of : BinSpace → (Fin k → Bool) → Fin n → Bool := fun B v i =>
    if h : i.1 < k then v ⟨i.1, h⟩
    else macEnc₂ (B.2 v) ⟨i.1 - k, by omega⟩
  let decOf : BinSpace → (Fin n → Fin 3) → (Fin k → Bool) × (Fin k → Bool) := fun B y =>
    let bhat := macDec (fun j : Fin m => y ⟨k + j.1, by omega⟩)
    let cands : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
      Finset.univ.filter (fun uv =>
        (∀ j : Fin k, addFin3 (uv.1 j) (uv.2 j) = y ⟨j.1, lt_of_lt_of_le j.2 hk_le_n⟩) ∧
        B.1 uv.1 = bhat.1 ∧ B.2 uv.2 = bhat.2)
    if h : cands.card = 1 then (Finset.card_eq_one.mp h).choose
    else (fun _ => false, fun _ => false)
  -- Bound the average of `jsccError` over `B ~ Uniform(BinSpace)`:
  haveI : Nonempty BinSpace := ⟨(fun _ => ⟨0, hM_pos⟩, fun _ => ⟨0, hM_pos⟩)⟩
  set P_bin : ProbDist BinSpace := ProbDist.uniform
  set P_src := iidDist (dsbs r (by linarith) (le_of_lt hr1)) k
  set N0 : (Fin k → Bool × Bool) → ℕ := fun uv => (Finset.univ.filter (fun j : Fin k => (uv j).1 ≠ (uv j).2)).card
  -- Pointwise error bound for fixed `B` and `s`:
  have hcode_err : ∀ (B : BinSpace) (s : Fin k → Bool × Bool),
      (if decOf B (codeOutputMap (enc₁Of B) (enc₂Of B) s) ≠ (fun j => (s j).1, fun j => (s j).2) then (1 : ℝ) else 0) ≤
      (if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 (fun l => (s l).1)) j) (macEnc₂ (B.2 (fun l => (s l).2)) j)) ≠
          (B.1 (fun l => (s l).1), B.2 (fun l => (s l).2)) then (1 : ℝ) else 0) +
      (if (k : ℝ) * (p + γ / 2) < (N0 s : ℝ) then (1 : ℝ) else 0) +
      (if (N0 s : ℝ) ≤ (k : ℝ) * (p + γ / 2) then
        ∑ s' ∈ (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
          s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)),
          if B.1 (fun l => (s' l).1) = B.1 (fun l => (s l).1) ∧
             B.2 (fun l => (s' l).2) = B.2 (fun l => (s l).2) then (1 : ℝ) else 0
       else 0) := by
    intro B s
    set y := codeOutputMap (enc₁Of B) (enc₂Of B) s
    set u := fun l : Fin k => (s l).1
    set v := fun l : Fin k => (s l).2
    have hy_mac : (fun j : Fin m => y ⟨k + j.1, by omega⟩) =
        fun j : Fin m => addFin3 (macEnc₁ (B.1 u) j) (macEnc₂ (B.2 v) j) := by
      funext j
      unfold y codeOutputMap enc₁Of enc₂Of
      have hnot : ¬ (k + j.1 < k) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : k + j.1 - k = j.1 := by omega
      congr 2 <;> exact Fin.ext hsub
    have hy_uncoded : ∀ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk_le_n⟩ = addFin3 (u j) (v j) := by
      intro j
      unfold y codeOutputMap enc₁Of enc₂Of
      simp [j.2, u, v]
    have hnn3 : 0 ≤ (if (N0 s : ℝ) ≤ (k : ℝ) * (p + γ / 2) then
        ∑ s' ∈ (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
          s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)),
          if B.1 (fun l => (s' l).1) = B.1 u ∧ B.2 (fun l => (s' l).2) = B.2 v then (1 : ℝ) else 0
       else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · exact le_rfl
    by_cases h1 : macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 u) j) (macEnc₂ (B.2 v) j)) ≠ (B.1 u, B.2 v)
    · rw [if_pos h1]
      have h01 : (if decOf B y ≠ (u, v) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h02 : 0 ≤ (if (k : ℝ) * (p + γ / 2) < (N0 s : ℝ) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · push_neg at h1
      by_cases h2 : (k : ℝ) * (p + γ / 2) < (N0 s : ℝ)
      · simp only [h2, ↓reduceIte]
        have h01 : (if decOf B y ≠ (u, v) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h00 : 0 ≤ (if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 u) j) (macEnc₂ (B.2 v) j)) ≠ (B.1 u, B.2 v) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · have h2le : (N0 s : ℝ) ≤ (k : ℝ) * (p + γ / 2) := le_of_not_gt h2
        simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, h2, h2le, zero_add]
        by_cases herr : decOf B y ≠ (u, v)
        · simp only [herr, ↓reduceIte]
          -- Since `macDec` succeeded (`= (B.1 u, B.2 v)`), `(u, v)` is in `cands`!
          -- Since `decOf B y ≠ (u, v)`, `cands.card ≠ 1`, so there must exist another `(u', v') ∈ cands` distinct from `(u, v)`!
          set cands : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
            Finset.univ.filter (fun uv =>
              (∀ j : Fin k, addFin3 (uv.1 j) (uv.2 j) = y ⟨j.1, lt_of_lt_of_le j.2 hk_le_n⟩) ∧
              B.1 uv.1 = (macDec (fun j : Fin m => y ⟨k + j.1, by omega⟩)).1 ∧
              B.2 uv.2 = (macDec (fun j : Fin m => y ⟨k + j.1, by omega⟩)).2)
          have huv_mem : (u, v) ∈ cands := by
            simp [cands, hy_mac, h1, hy_uncoded]
          have hcard_ne1 : cands.card ≠ 1 := by
            intro hc1
            have hch := (Finset.card_eq_one.mp hc1).choose_spec
            have heq : (Finset.card_eq_one.mp hc1).choose = (u, v) := by
              have hmem : (u, v) ∈ ({(Finset.card_eq_one.mp hc1).choose} : Finset _) := by
                rw [← hch]; exact huv_mem
              exact (Finset.mem_singleton.mp hmem).symm
            apply herr
            unfold decOf
            dsimp only
            rw [dif_pos hc1]
            exact heq
          have hne_exists : ∃ uv' ∈ cands, uv' ≠ (u, v) := by
            by_contra hall; push_neg at hall
            have hc1 : cands = {(u, v)} := by
              ext x; simp only [Finset.mem_singleton]
              exact ⟨fun hx => hall x hx, fun hx => hx ▸ huv_mem⟩
            exact hcard_ne1 (by rw [hc1, Finset.card_singleton])
          obtain ⟨⟨u', v'⟩, huv'_mem, huv'_ne⟩ := hne_exists
          let s' : Fin k → Bool × Bool := fun j => (u' j, v' j)
          have hs'_mem : s' ∈ Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
              s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and, hy_mac, h1] at huv'_mem
            refine ⟨?_, fun j => by rw [← hy_uncoded j]; exact huv'_mem.1 j⟩
            intro heq; apply huv'_ne
            ext j
            · exact congr_arg Prod.fst (congr_fun heq j)
            · exact congr_arg Prod.snd (congr_fun heq j)
          have hbin_eq : B.1 (fun l => (s' l).1) = B.1 u ∧ B.2 (fun l => (s' l).2) = B.2 v := by
            simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and, hy_mac, h1] at huv'_mem
            exact huv'_mem.2
          have hle := Finset.single_le_sum (f := fun s' : Fin k → Bool × Bool =>
              if B.1 (fun l => (s' l).1) = B.1 u ∧ B.2 (fun l => (s' l).2) = B.2 v then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hs'_mem
          simp only [hbin_eq, and_self, ↓reduceIte] at hle
          exact hle
        · simp only [herr, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- Now average `jsccError` over `B ~ P_bin`:
  have havg_le : expect P_bin (fun B => jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n (enc₁Of B) (enc₂Of B) (decOf B)) ≤ δ := by
    simp_rw [jsccError_bac_eq]
    have hstep1 : expect P_bin (fun B => expect P_src (fun s =>
        if decOf B (codeOutputMap (enc₁Of B) (enc₂Of B) s) ≠ (fun j => (s j).1, fun j => (s j).2) then 1 else 0)) ≤
        expect P_src (fun s => expect P_bin (fun B =>
          if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 (fun l => (s l).1)) j) (macEnc₂ (B.2 (fun l => (s l).2)) j)) ≠
              (B.1 (fun l => (s l).1), B.2 (fun l => (s l).2)) then 1 else 0)) +
        expect P_src (fun s => if (k : ℝ) * (p + γ / 2) < (N0 s : ℝ) then 1 else 0) +
        expect P_src (fun s => if (N0 s : ℝ) ≤ (k : ℝ) * (p + γ / 2) then
          ∑ s' ∈ (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
            s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)),
            expect P_bin (fun B => if B.1 (fun l => (s' l).1) = B.1 (fun l => (s l).1) ∧
              B.2 (fun l => (s' l).2) = B.2 (fun l => (s l).2) then 1 else 0)
          else 0) := by
      have hmono := expect_mono P_bin (fun B => expect_mono P_src (fun s => hcode_err B s))
      refine le_trans hmono ?_
      -- Swap `expect P_bin` and `expect P_src`:
      have hswap : ∀ f : BinSpace → (Fin k → Bool × Bool) → ℝ,
          expect P_bin (fun B => expect P_src (fun s => f B s)) =
          expect P_src (fun s => expect P_bin (fun B => f B s)) := fun f => by
        unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun B _ => by ring
      simp_rw [expect_add]
      rw [hswap, expect_const, hswap]
      refine le_of_eq ?_
      congr 1
      unfold expect
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      by_cases hN : (N0 s : ℝ) ≤ (k : ℝ) * (p + γ / 2)
      · simp only [hN, ↓reduceIte]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · simp [hN, expect_const]
    refine le_trans hstep1 ?_
    -- Bound term 1: for EVERY fixed `s`, `E_B[MAC error] = macAvgError ≤ δ / 3`:
    have hT1 : expect P_src (fun s => expect P_bin (fun B =>
        if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 (fun l => (s l).1)) j) (macEnc₂ (B.2 (fun l => (s l).2)) j)) ≠
            (B.1 (fun l => (s l).1), B.2 (fun l => (s l).2)) then 1 else 0)) ≤ δ / 3 := by
      have hpt : ∀ s : Fin k → Bool × Bool,
          expect P_bin (fun B =>
            if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 (fun l => (s l).1)) j) (macEnc₂ (B.2 (fun l => (s l).2)) j)) ≠
                (B.1 (fun l => (s l).1), B.2 (fun l => (s l).2)) then 1 else 0) =
          macAvgError bac m M M macEnc₁ macEnc₂ macDec := by
        intro s
        set u := fun l : Fin k => (s l).1
        set v := fun l : Fin k => (s l).2
        -- Evaluation map `B ↦ (B.1 u, B.2 v)` pushes `Uniform(BinSpace)` to `Uniform(Fin M × Fin M)`!
        have heval_card : ∀ (m₁ m₂ : Fin M),
            (Finset.univ.filter (fun B : BinSpace => B.1 u = m₁ ∧ B.2 v = m₂)).card * (M * M) =
            Fintype.card BinSpace := by
          intro m₁ m₂
          let e : { B : BinSpace // B.1 u = m₁ ∧ B.2 v = m₂ } × (Fin M × Fin M) ≃ BinSpace :=
            { toFun := fun p => (Function.update p.1.1.1 u p.2.1, Function.update p.1.1.2 v p.2.2)
              invFun := fun B =>
                (⟨(Function.update B.1 u m₁, Function.update B.2 v m₂), by simp⟩, (B.1 u, B.2 v))
              left_inv := fun ⟨⟨⟨B₁, B₂⟩, h1, h2⟩, a, b⟩ => by
                dsimp only at h1 h2
                ext x
                · by_cases hx : x = u <;> simp [hx, h1]
                · by_cases hx : x = v <;> simp [hx, h2]
                · simp
                · simp
              right_inv := fun ⟨B₁, B₂⟩ => by
                ext x
                · by_cases hx : x = u <;> simp [hx]
                · by_cases hx : x = v <;> simp [hx] }
          have hcard := Fintype.card_congr e
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hcard
          exact hcard
        unfold expect P_bin ProbDist.uniform macAvgError
        have hM0 : ¬ (M = 0 ∨ M = 0) := by omega
        simp only [hM0, ↓reduceIte]
        -- Simplify `(bac.power m).trans ...` inside `macAvgError`:
        have htrans_bac : ∀ (m₁ m₂ : Fin M),
            (∑ y : Fin m → Fin 3, if macDec y ≠ (m₁, m₂) then
              (bac.power m).trans (fun j => (macEnc₁ m₁ j, macEnc₂ m₂ j)) y else 0) =
            if macDec (fun j : Fin m => addFin3 (macEnc₁ m₁ j) (macEnc₂ m₂ j)) ≠ (m₁, m₂) then 1 else 0 := by
          intro m₁ m₂
          have h1 : ∀ y : Fin m → Fin 3,
              (bac.power m).trans (fun j => (macEnc₁ m₁ j, macEnc₂ m₂ j)) y =
              if y = fun j => addFin3 (macEnc₁ m₁ j) (macEnc₂ m₂ j) then 1 else 0 := by
            intro y; unfold DMC.power bac; dsimp only
            by_cases hy : y = fun j => addFin3 (macEnc₁ m₁ j) (macEnc₂ m₂ j)
            · subst hy; simp
            · rw [if_neg hy]
              have hex : ∃ j, y j ≠ addFin3 (macEnc₁ m₁ j) (macEnc₂ m₂ j) := by
                by_contra hall; push_neg at hall; exact hy (funext hall)
              obtain ⟨j, hj⟩ := hex
              exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
          simp_rw [h1]
          rw [Finset.sum_eq_single (fun j => addFin3 (macEnc₁ m₁ j) (macEnc₂ m₂ j))]
          · simp
          · intro y _ hne; simp [hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        simp_rw [htrans_bac, ← Finset.mul_sum]
        -- Partition `BinSpace` by `(B.1 u, B.2 v) = (m₁, m₂)`:
        have hpart : (∑ B : BinSpace,
            if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 u) j) (macEnc₂ (B.2 v) j)) ≠ (B.1 u, B.2 v) then (1 : ℝ) else 0) =
            ∑ m₁ : Fin M, ∑ m₂ : Fin M,
              ((Finset.univ.filter (fun B : BinSpace => B.1 u = m₁ ∧ B.2 v = m₂)).card : ℝ) *
              (if macDec (fun j : Fin m => addFin3 (macEnc₁ m₁ j) (macEnc₂ m₂ j)) ≠ (m₁, m₂) then (1 : ℝ) else 0) := by
          rw [← Fintype.sum_prod_type (fun p : Fin M × Fin M =>
            ((Finset.univ.filter (fun B : BinSpace => B.1 u = p.1 ∧ B.2 v = p.2)).card : ℝ) *
            (if macDec (fun j : Fin m => addFin3 (macEnc₁ p.1 j) (macEnc₂ p.2 j)) ≠ (p.1, p.2) then (1 : ℝ) else 0))]
          rw [Finset.sum_fiberwise (s := Finset.univ) (g := fun B : BinSpace => (B.1 u, B.2 v))
            (f := fun B : BinSpace => if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 u) j) (macEnc₂ (B.2 v) j)) ≠ (B.1 u, B.2 v) then (1 : ℝ) else 0) |>.symm]
          refine Finset.sum_congr rfl fun ⟨m₁, m₂⟩ _ => ?_
          have hfil : Finset.univ.filter (fun B : BinSpace => (B.1 u, B.2 v) = (m₁, m₂)) =
              Finset.univ.filter (fun B : BinSpace => B.1 u = m₁ ∧ B.2 v = m₂) := by
            ext B; simp [Prod.mk.injEq]
          rw [hfil]
          have hconst : ∀ B ∈ Finset.univ.filter (fun B : BinSpace => B.1 u = m₁ ∧ B.2 v = m₂),
              (if macDec (fun j : Fin m => addFin3 (macEnc₁ (B.1 u) j) (macEnc₂ (B.2 v) j)) ≠ (B.1 u, B.2 v) then (1 : ℝ) else 0) =
              (if macDec (fun j : Fin m => addFin3 (macEnc₁ m₁ j) (macEnc₂ m₂ j)) ≠ (m₁, m₂) then (1 : ℝ) else 0) := by
            intro B hB
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
            rw [hB.1, hB.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hpart, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        have hcast : ((Finset.univ.filter (fun B : BinSpace => B.1 u = m₁ ∧ B.2 v = m₂)).card : ℝ) *
            ((M * M : ℕ) : ℝ) = (Fintype.card BinSpace : ℝ) := by exact_mod_cast heval_card m₁ m₂
        have hcard_ne : (Fintype.card BinSpace : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hMM_ne : ((M * M : ℕ) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc]
        congr 1
        field_simp [hcard_ne, hMM_ne]
        linarith
      simp_rw [hpt, expect_const]
      exact hmacErr
    -- Bound term 2: Chebyshev tail `≤ 1 / (k * γ²) ≤ δ / 3`:
    have hT2 : expect P_src (fun s => if (k : ℝ) * (p + γ / 2) < (N0 s : ℝ) then 1 else 0) ≤ δ / 3 := by
      have hcheb := dsbsPow_disagree_tail hr0 hr1 hk_pos (show 0 < γ / 2 by positivity)
      have h1 : 4 * (k : ℝ) * (γ / 2) ^ 2 = (k : ℝ) * γ ^ 2 := by ring
      rw [h1] at hcheb
      have h3 := (div_lt_iff₀ hρ0).mp (lt_of_lt_of_le hN₃ hn3)
      have hk_gt : 3 / (δ * γ ^ 2) < (k : ℝ) := by linarith
      have hmul := (div_lt_iff₀ (by positivity : 0 < δ * γ ^ 2)).mp hk_gt
      have hle : 1 / ((k : ℝ) * γ ^ 2) ≤ δ / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact le_trans hcheb hle
    -- Bound term 3: Binning collision `≤ 2^{k(p + γ/2)} / M² ≤ 2^{-k γ / 2} ≤ δ / 3`:
    have hT3 : expect P_src (fun s => if (N0 s : ℝ) ≤ (k : ℝ) * (p + γ / 2) then
        ∑ s' ∈ (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
          s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)),
          expect P_bin (fun B => if B.1 (fun l => (s' l).1) = B.1 (fun l => (s l).1) ∧
            B.2 (fun l => (s' l).2) = B.2 (fun l => (s l).2) then 1 else 0)
        else 0) ≤ δ / 3 := by
      have hpt : ∀ s : Fin k → Bool × Bool,
          (if (N0 s : ℝ) ≤ (k : ℝ) * (p + γ / 2) then
            ∑ s' ∈ (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
              s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)),
              expect P_bin (fun B => if B.1 (fun l => (s' l).1) = B.1 (fun l => (s l).1) ∧
                B.2 (fun l => (s' l).2) = B.2 (fun l => (s l).2) then 1 else 0)
            else 0) ≤ δ / 3 := by
        intro s
        split_ifs with hN
        · -- Every consistent `s' ≠ s` has BOTH `u' ≠ u` AND `v' ≠ v`, so `P_bin(collision) = 1 / M²`:
          have hcoll : ∀ s' ∈ Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
              s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2),
              expect P_bin (fun B => if B.1 (fun l => (s' l).1) = B.1 (fun l => (s l).1) ∧
                B.2 (fun l => (s' l).2) = B.2 (fun l => (s l).2) then 1 else 0) = 1 / (M : ℝ) ^ 2 := by
            intro s' hs'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
            set u := fun l : Fin k => (s l).1
            set v := fun l : Fin k => (s l).2
            set u' := fun l : Fin k => (s' l).1
            set v' := fun l : Fin k => (s' l).2
            have hu_ne : u' ≠ u ∧ v' ≠ v := by
              have hex : ∃ j : Fin k, s' j ≠ s j := by
                by_contra hall; push_neg at hall; exact hs'.1 (funext hall)
              obtain ⟨j, hj⟩ := hex
              have hadd := hs'.2 j
              rcases hsp : s' j with ⟨a', b'⟩
              rcases hs : s j with ⟨a, b⟩
              rw [hsp, hs] at hadd hj
              cases a' <;> cases b' <;> cases a <;> cases b
              all_goals simp [addFin3] at hadd hj
              all_goals exact ⟨fun h => (by have := congr_fun h j; dsimp only [u', u] at this; rw [hsp, hs] at this; cases this),
                               fun h => (by have := congr_fun h j; dsimp only [v', v] at this; rw [hsp, hs] at this; cases this)⟩
            -- Since `u' ≠ u` and `v' ≠ v`, shifting `B.1 u'` and `B.2 v'` gives exact cardinality `|BinSpace| / M²`:
            have hcard_eq : (Finset.univ.filter (fun B : BinSpace => B.1 u' = B.1 u ∧ B.2 v' = B.2 v)).card * (M * M) =
                Fintype.card BinSpace := by
              let e : { B : BinSpace // B.1 u' = B.1 u ∧ B.2 v' = B.2 v } × (Fin M × Fin M) ≃ BinSpace :=
                { toFun := fun p => (Function.update p.1.1.1 u' p.2.1, Function.update p.1.1.2 v' p.2.2)
                  invFun := fun B =>
                    (⟨(Function.update B.1 u' (B.1 u), Function.update B.2 v' (B.2 v)),
                      by simp [hu_ne.1.symm, hu_ne.2.symm]⟩, (B.1 u', B.2 v'))
                  left_inv := fun ⟨⟨⟨B₁, B₂⟩, h1, h2⟩, a, b⟩ => by
                    dsimp only at h1 h2
                    ext x
                    · by_cases hx : x = u'
                      · subst hx; simp [hu_ne.1.symm, h1]
                      · simp [hx]
                    · by_cases hx : x = v'
                      · subst hx; simp [hu_ne.2.symm, h2]
                      · simp [hx]
                    · simp
                    · simp
                  right_inv := fun ⟨B₁, B₂⟩ => by
                    ext x
                    · by_cases hx : x = u' <;> simp [hx]
                    · by_cases hx : x = v' <;> simp [hx] }
              have hcard := Fintype.card_congr e
              simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hcard
              exact hcard
            unfold expect P_bin ProbDist.uniform
            simp_rw [← Finset.mul_sum, Finset.sum_boole]
            have hcast : ((Finset.univ.filter (fun B : BinSpace => B.1 u' = B.1 u ∧ B.2 v' = B.2 v)).card : ℝ) *
                ((M * M : ℕ) : ℝ) = (Fintype.card BinSpace : ℝ) := by exact_mod_cast hcard_eq
            have hcard_ne : (Fintype.card BinSpace : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos_R
            push_cast at hcast
            field_simp [hcard_ne, hM_ne]
            linarith
          -- Count consistent `s'`: at most `2 ^ (N0 s)`:
          have hcard_cands : (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
              s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)).card ≤
              2 ^ N0 s := by
            let S0 : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (s j).1 ≠ (s j).2)
            let φ : (Fin k → Bool × Bool) → Finset (Fin k) :=
              fun s' => S0.filter (fun j => (s' j).1 = true)
            have hinj : Set.InjOn φ (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
                s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2) : Set _) := by
              intro a ha b hb hab
              simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at ha hb
              ext j
              · have ha_j := ha.2 j; have hb_j := hb.2 j
                by_cases hneq : (s j).1 ≠ (s j).2
                · have hjS : j ∈ S0 := by simp [S0, hneq]
                  have hiff : (a j).1 = (b j).1 := by
                    have h1 : j ∈ φ a ↔ j ∈ φ b := by rw [hab]
                    simp [φ, hjS] at h1; exact h1
                  exact hiff
                · push_neg at hneq
                  cases h1 : (a j).1 <;> cases h2 : (a j).2 <;> cases h3 : (b j).1 <;> cases h4 : (b j).2 <;>
                    cases h5 : (s j).1 <;> cases h6 : (s j).2 <;> simp [h1, h2, h3, h4, h5, h6, addFin3] at ha_j hb_j hneq ⊢
              · have ha_j := ha.2 j; have hb_j := hb.2 j
                by_cases hneq : (s j).1 ≠ (s j).2
                · have hjS : j ∈ S0 := by simp [S0, hneq]
                  have hiff : (a j).1 = (b j).1 := by
                    have h1 : j ∈ φ a ↔ j ∈ φ b := by rw [hab]
                    simp [φ, hjS] at h1; exact h1
                  cases h1 : (a j).1 <;> cases h2 : (a j).2 <;> cases h3 : (b j).1 <;> cases h4 : (b j).2 <;>
                    cases h5 : (s j).1 <;> cases h6 : (s j).2 <;> simp [h1, h2, h3, h4, h5, h6, addFin3] at ha_j hb_j hneq hiff ⊢
                · push_neg at hneq
                  cases h1 : (a j).1 <;> cases h2 : (a j).2 <;> cases h3 : (b j).1 <;> cases h4 : (b j).2 <;>
                    cases h5 : (s j).1 <;> cases h6 : (s j).2 <;> simp [h1, h2, h3, h4, h5, h6, addFin3] at ha_j hb_j hneq ⊢
            have hsub : (Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
                s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)).image φ ⊆ S0.powerset := by
              intro A hA
              simp only [Finset.mem_image] at hA
              obtain ⟨s', _, rfl⟩ := hA
              exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
            calc _ = ((Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
                    s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)).image φ).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ S0.powerset.card := Finset.card_le_card hsub
              _ = 2 ^ S0.card := Finset.card_powerset S0
          rw [Finset.sum_congr rfl hcoll, Finset.sum_const, nsmul_eq_mul]
          have hcard_R : ((Finset.univ.filter (fun s' : Fin k → Bool × Bool =>
              s' ≠ s ∧ ∀ j : Fin k, addFin3 (s' j).1 (s' j).2 = addFin3 (s j).1 (s j).2)).card : ℝ) ≤
              (2 : ℝ) ^ ((k : ℝ) * (p + γ / 2)) := by
            calc _ ≤ ((2 ^ N0 s : ℕ) : ℝ) := by exact_mod_cast hcard_cands
              _ = (2 : ℝ) ^ (N0 s : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
              _ ≤ (2 : ℝ) ^ ((k : ℝ) * (p + γ / 2)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hN
          have hM2_ge : (2 : ℝ) ^ ((k : ℝ) * (p + γ)) ≤ (M : ℝ) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hM_ge 2
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at h1
            have hexp : (k : ℝ) * (p + γ) / 2 * (2 : ℕ) = (k : ℝ) * (p + γ) := by push_cast; ring
            rwa [hexp] at h1
          have hratio : (2 : ℝ) ^ ((k : ℝ) * (p + γ / 2)) * (1 / (M : ℝ) ^ 2) ≤
              (2 : ℝ) ^ (-((k : ℝ) * γ / 2)) := by
            calc _ ≤ (2 : ℝ) ^ ((k : ℝ) * (p + γ / 2)) * (1 / (2 : ℝ) ^ ((k : ℝ) * (p + γ))) :=
                  mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hM2_ge) (by positivity)
              _ = (2 : ℝ) ^ ((k : ℝ) * (p + γ / 2) - (k : ℝ) * (p + γ)) := by
                  rw [mul_one_div, ← Real.rpow_sub (by norm_num)]
              _ = (2 : ℝ) ^ (-((k : ℝ) * γ / 2)) := by congr 1; ring
          have htail : (2 : ℝ) ^ (-((k : ℝ) * γ / 2)) ≤ δ / 3 := by
            have h4 := (div_lt_iff₀ hρ0).mp (lt_of_lt_of_le hN₄ hn4)
            have hk_gt : 2 * (log2 (3 / δ) + 1) / γ < (k : ℝ) := by linarith
            have hmul := (div_lt_iff₀ hγ).mp hk_gt
            have hexp : log2 (3 / δ) ≤ (k : ℝ) * γ / 2 := by linarith
            have h2pow : 3 / δ ≤ (2 : ℝ) ^ ((k : ℝ) * γ / 2) := by
              have hlog_eq : (2 : ℝ) ^ log2 (3 / δ) = 3 / δ := by
                unfold log2
                rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
                rw [mul_div_cancel₀ _ (ne_of_gt log2_pos), Real.exp_log (by positivity)]
              rw [← hlog_eq]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by positivity)]
            have : (δ / 3)⁻¹ = 3 / δ := by field_simp
            rw [this]; exact h2pow
          exact le_trans (mul_le_mul_of_nonneg_right hcard_R (by positivity)) (le_trans hratio htail)
        · linarith
      calc expect P_src _ ≤ expect P_src (fun _ => δ / 3) := expect_mono P_src hpt
        _ = δ / 3 := expect_const _ _
    linarith [hT1, hT2, hT3]
  -- Derandomize: since average over `B ~ P_bin` is `≤ δ`, there exists deterministic `B` with error `≤ δ`!
  have hex_B : ∃ B : BinSpace,
      jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n (enc₁Of B) (enc₂Of B) (decOf B) ≤ δ := by
    by_contra hall; push_neg at hall
    have hgt : δ < expect P_bin (fun B =>
        jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n (enc₁Of B) (enc₂Of B) (decOf B)) := by
      have h1 : expect P_bin (fun _ => δ) < expect P_bin (fun B =>
          jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n (enc₁Of B) (enc₂Of B) (decOf B)) := by
        unfold expect
        refine Finset.sum_lt_sum (fun B _ => mul_le_mul_of_nonneg_left (le_of_lt (hall B)) (P_bin.nonneg B)) ?_
        obtain ⟨B₀⟩ := (inferInstance : Nonempty BinSpace)
        refine ⟨B₀, Finset.mem_univ B₀, mul_lt_mul_of_pos_left (hall B₀) ?_⟩
        unfold P_bin ProbDist.uniform
        exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
      rwa [expect_const] at h1
    linarith
  obtain ⟨B, hB⟩ := hex_B
  exact ⟨enc₁Of B, enc₂Of B, decOf B, hB⟩

/-! ### 3. Theorem 1 (`thm:main`): Weak-Correlation Asymptotics of `ρ*(r)` -/

/-- **Theorem 1 (`thm:main`)**: Exact second-order weak-correlation asymptotics of `ρ*(r)`
    for `DSBS((1-r)/2)` over the noiseless binary adder MAC `W_BAC`. -/
theorem main_asymptotics :
    (∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1),
      x0 r ≤ optimalTransmissionRatio (dsbs r (by linarith) (le_of_lt hr1)) bac) ∧
    optimalTransmissionRatio (dsbs 0 (by norm_num) (by norm_num)) bac = 3 / 4 ∧
    (∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 20),
      x0 r ≤ optimalTransmissionRatio (dsbs r (by linarith) (by linarith)) bac ∧
      optimalTransmissionRatio (dsbs r (by linarith) (by linarith)) bac ≤ x0 r + 4200 * r ^ 3 ∧
      |optimalTransmissionRatio (dsbs r (by linarith) (by linarith)) bac -
        (3 / 4 + (3 / 16) * r + (3 / 64) * r ^ 2)| ≤ 4201 * r ^ 3) := by
  refine ⟨fun r hr0 hr1 => optimalTransmissionRatio_ge_x0 hr0 hr1, ?_, ?_⟩
  · exact le_antisymm optimalTransmissionRatio_zero_le
      (by simpa [x0] using optimalTransmissionRatio_ge_x0 (r := 0) le_rfl (by norm_num))
  · intro r hr0 hr1
    have hlo := optimalTransmissionRatio_ge_x0 (le_of_lt hr0) (by linarith)
    have hhi := optimalTransmissionRatio_le_upper hr0 hr1
    refine ⟨hlo, hhi, ?_⟩
    -- `x0 r - (3/4 + 3/16 r + 3/64 r²) = 3 r³ / (64 (4 - r)) ∈ (0, r³)`:
    have hx0_rem : x0 r - (3 / 4 + (3 / 16) * r + (3 / 64) * r ^ 2) = 3 * r ^ 3 / (64 * (4 - r)) := by
      unfold x0
      have hne : 4 - r ≠ 0 := by linarith
      field_simp [hne]; ring
    have hrem0 : 0 ≤ 3 * r ^ 3 / (64 * (4 - r)) := by
      have : 0 < 64 * (4 - r) := by linarith
      positivity
    have hrem1 : 3 * r ^ 3 / (64 * (4 - r)) ≤ r ^ 3 := by
      rw [div_le_iff₀ (by linarith : 0 < 64 * (4 - r))]
      have hr3 : 0 ≤ r ^ 3 := by positivity
      nlinarith
    rw [abs_le]
    constructor <;> linarith

end InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac
