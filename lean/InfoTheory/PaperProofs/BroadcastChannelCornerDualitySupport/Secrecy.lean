import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.OperationalStructure

/-!
# Theorem 1(c) (`thm:structure`) and Corollary 1 (`cor:secrecy`)

Completes Theorem 1 by proving Part (c) (`H(K^n | M₁) ≤ n * η̂(C₁ - R₁ + ε_n)`) via the
chain rule, memoryless Markovity, Lemma 1(c), and Jensen's inequality for `η̂`, and proves
Corollary 1 (`corner_automatic_secrecy`): `R_{2,sec}*(W) = R₂*(W)`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-! ### Prefix-telescoping chain rule for conditional entropy on `Fin n → α` -/

/-- Prefix of a length-`n` vector up to index `k ≤ n`. -/
def vecTake {α : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n) (v : Fin n → α) : Fin k → α :=
  fun j => v ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩

/-- Entropy chain rule conditioned on `Z`:
`H(V^n | Z) = ∑ i : Fin n, H(V_i | Z, V_{<i})`. -/
lemma condEntropy_pi_chain_rule {Ω α Z : Type*} [Fintype Ω] [Fintype α] [Fintype Z] {n : ℕ}
    (J : ProbDist Ω) (V : Ω → Fin n → α) (z : Ω → Z) :
    condEntropy (J.map fun ω => (V ω, z ω)) =
      ∑ i : Fin n, condEntropy (J.map fun ω => (V ω i, (z ω, vecTake i.1 i.2.le (V ω)))) := by
  classical
  -- Prove by induction on `k ≤ n` that
  -- H(V_{<k}, Z) - H(Z) = ∑ j : Fin k, H(V_j | Z, V_{<j})
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      shannonEntropy (J.map fun ω => (vecTake k hk (V ω), z ω)) - shannonEntropy (J.map z) =
        ∑ i : Fin k,
          condEntropy (J.map fun ω => (V ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩,
            (z ω, vecTake i.1 (Nat.le_trans i.2.le hk) (V ω)))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have h0 : shannonEntropy (J.map fun ω => (vecTake 0 hk (V ω), z ω)) =
          shannonEntropy (J.map z) := by
        let e : (Fin 0 → α) × Z ≃ Z :=
          { toFun := Prod.snd
            invFun := fun z0 => (Fin.elim0, z0)
            left_inv := fun ⟨f, z0⟩ => Prod.ext (funext fun j => j.elim0) rfl
            right_inv := fun _ => rfl }
        rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
      linarith
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hk)]
      -- Show H(V_{<k+1}, Z) - H(V_{<k}, Z) = condEntropy (V_k | (Z, V_{<k}))
      have heq1 : shannonEntropy (J.map fun ω => (vecTake (k + 1) hk (V ω), z ω)) =
          shannonEntropy (J.map fun ω => (V ω ⟨k, hk⟩, (z ω, vecTake k (Nat.le_of_succ_le hk) (V ω)))) := by
        let e : (Fin (k + 1) → α) × Z ≃ α × (Z × (Fin k → α)) :=
          { toFun := fun p => (p.1 ⟨k, Nat.lt_succ_self k⟩, (p.2, fun j => p.1 ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
            invFun := fun q => (fun j => if h : j.1 < k then q.2.2 ⟨j.1, h⟩ else q.1, q.2.1)
            left_inv := fun ⟨f, z0⟩ => by
              refine Prod.ext (funext fun j => ?_) rfl
              by_cases h : j.1 < k
              · simp [h]
              · have hjlt : j.1 < k + 1 := j.2
                have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.1 = k by omega)
                simp [h, hj]
            right_inv := fun ⟨a, z0, g⟩ => by
              refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => by simp [j.2])) }
        rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
      have heq2 : shannonEntropy (J.map fun ω => (vecTake k (Nat.le_of_succ_le hk) (V ω), z ω)) =
          shannonEntropy ((J.map fun ω => (V ω ⟨k, hk⟩, (z ω, vecTake k (Nat.le_of_succ_le hk) (V ω)))).snd) := by
        have hsnd : (J.map fun ω => (V ω ⟨k, hk⟩, (z ω, vecTake k (Nat.le_of_succ_le hk) (V ω)))).snd =
            J.map fun ω => (z ω, vecTake k (Nat.le_of_succ_le hk) (V ω)) := by
          refine probDist_eq_of_toVec ?_; funext p
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (V ω ⟨k, hk⟩)]; simp; intro a _ ha; simp [Ne.symm ha]; simp
        rw [hsnd, ← shannonEntropy_swap, map_comp_eq]; rfl
      unfold condEntropy
      rw [heq1, heq2]
      ring
  have hfull := hstep n le_rfl
  have htake : (fun ω => (vecTake n le_rfl (V ω), z ω)) = fun ω => (V ω, z ω) := by
    funext ω; exact Prod.ext (funext fun i => rfl) rfl
  have hsnd : (J.map fun ω => (V ω, z ω)).snd = J.map z := by
    refine probDist_eq_of_toVec ?_; funext z0
    simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (V ω)]; simp; intro v _ hv; simp [Ne.symm hv]; simp
  change shannonEntropy (J.map fun ω => (V ω, z ω)) - shannonEntropy (J.map fun ω => (V ω, z ω)).snd = _
  rw [hsnd, ← htake, hfull]

/-! ### Memoryless coordinate factorization for `RandBCCode.joint` -/

open Classical in
/-- Helper: marginalizing out `Y₂` and future `Y₁` coordinates leaves the prefix channel `A^{<k}`. -/
lemma RandBCCode.joint_prefix_Y1_factor {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n)
    (k : ℕ) (hk : k ≤ n) (x : Fin n → X) (y1pre : Fin k → Y₁) :
    ∑ y : Fin n → Y₁ × Y₂,
      (if vecTake k hk (fun i => (y i).1) = y1pre then (W.power n).trans x y else 0) =
      ∏ j : Fin k, (reducedCh W).trans (kappa W (x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)) (y1pre j) := by
  -- Rewrite ∑_y as ∏_{i : Fin n} ∑_{(y1, y2)} [if i < k then y1 = y1pre i else True] W(y1, y2 | x i)
  have hprod : ∑ y : Fin n → Y₁ × Y₂,
      (if vecTake k hk (fun i => (y i).1) = y1pre then (W.power n).trans x y else 0) =
      ∏ i : Fin n, ∑ y : Y₁ × Y₂,
        (if h : i.1 < k then (if y.1 = y1pre ⟨i.1, h⟩ then W.trans (x i) y else 0)
         else W.trans (x i) y) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hpre : vecTake k hk (fun i => (y i).1) = y1pre
    · rw [if_pos hpre]
      simp only [DMC.power]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i.1 < k
      · rw [dif_pos hi]
        have heq : (y i).1 = y1pre ⟨i.1, hi⟩ := congr_fun hpre ⟨i.1, hi⟩
        rw [if_pos heq]
      · rw [dif_neg hi]
    · rw [if_neg hpre]
      have hex : ∃ j : Fin k, (y ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).1 ≠ y1pre j := by
        by_contra hall; push Not at hall
        exact hpre (funext hall)
      obtain ⟨j, hj⟩ := hex
      symm
      refine Finset.prod_eq_zero (i := ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) (Finset.mem_univ _) ?_
      rw [dif_pos j.2, if_neg hj]
  rw [hprod]
  -- Evaluate each factor: for i < k it is (reducedCh W).trans (kappa W (x i)) (y1pre i), for i ≥ k it is 1
  have hfactor : ∀ i : Fin n,
      (∑ y : Y₁ × Y₂,
        if h : i.1 < k then (if y.1 = y1pre ⟨i.1, h⟩ then W.trans (x i) y else 0)
        else W.trans (x i) y) =
      if h : i.1 < k then (reducedCh W).trans (kappa W (x i)) (y1pre ⟨i.1, h⟩) else 1 := fun i => by
    by_cases hi : i.1 < k
    · simp only [dif_pos hi]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (y1pre ⟨i.1, hi⟩)]
      · simp only [↓reduceIte]
        rw [reducedCh_trans_kappa]; rfl
      · intro y1 _ hy1; refine Finset.sum_eq_zero fun y2 _ => by simp [hy1]
      · simp
    · simp only [dif_neg hi]
      exact W.sum_one (x i)
  simp_rw [hfactor]
  -- Restrict product over Fin n to Fin k
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < k)]
  have hge_one : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < k),
      (if h : i.1 < k then (reducedCh W).trans (kappa W (x i)) (y1pre ⟨i.1, h⟩) else 1) = 1 :=
    Finset.prod_eq_one fun i hi => by
      have hnot : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
      rw [dif_neg hnot]
  rw [hge_one, mul_one]
  symm
  refine Finset.prod_nbij (fun j : Fin k => (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro j1 _ j2 _ h; exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)
  · intro i hi
    have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩
  · intro j _; simp

/-- **Theorem 1(c) (`thm:structure`)**: `H(K^n | M₁) ≤ n * η̂(C₁ - R₁ + ε_n)`. -/
theorem corner_structure_c {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ} (hn : 0 < n)
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    let J := code.joint W
    let R₁ : ℝ := log2 (M₁ : ℝ) / (n : ℝ)
    let εn : ℝ := fanoTerm n M₁ (code.avgError W)
    let Kn : _ → (Fin n → RowClass W) := fun z i => kappa W (z.2.1 i)
    condEntropy (J.map fun z => (Kn z, z.1.1)) ≤ (n : ℝ) * etaHat W (C₁ W - R₁ + εn) := by
  classical
  intro J R₁ εn Kn
  let Y1 : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) → (Fin n → Y₁) :=
    fun z i => (z.2.2 i).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hnn, hpart_a, -, -, -⟩ := corner_structure_abd W hn code
  -- Step 1: Chain rule H(K^n | M₁) = ∑ i, H(K_i | M₁, K_{<i})
  rw [condEntropy_pi_chain_rule J Kn (fun z => z.1.1)]
  -- Step 2: For each i, H(K_i | M₁, K_{<i}) ≤ H(K_i | M₁, Y₁_{<i}) ≤ η̂(I(K_i; Y₁_i | M₁, Y₁_{<i}))
  have hcoord : ∀ i : Fin n,
      condEntropy (J.map fun z => (Kn z i, (z.1.1, vecTake i.1 i.2.le (Kn z)))) ≤
        etaHat W (condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) := by
    intro i
    -- (2a) Markov chain Y₁_{<i} - (M₁, K_{<i}) - K_i gives I(K_i; Y₁_{<i} | M₁, K_{<i}) = 0
    have hmarkov_pre : condMutualInfo (J.map fun z =>
        (Kn z i, vecTake i.1 i.2.le (Y1 z), (z.1.1, vecTake i.1 i.2.le (Kn z)))) = 0 := by
      refine condMutualInfo_eq_zero_of_mul _ fun ki y1pre ⟨m₁, kpre⟩ => ?_
      rw [map_comp_eq, map_comp_eq, map_comp_eq]
      simp only [Function.comp_def, ProbDist.map, J, RandBCCode.joint]
      let Aprod : ℝ := ∏ j : Fin i.1, (reducedCh W).trans (kpre j) (y1pre j)
      have hsum1 : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
          (if (Kn z i, vecTake i.1 i.2.le (Y1 z), z.1.1, vecTake i.1 i.2.le (Kn z)) =
              (ki, y1pre, m₁, kpre) then
            1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
          else 0) =
          (∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
            if (Kn z i, z.1.1, vecTake i.1 i.2.le (Kn z)) = (ki, m₁, kpre) then
              1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
            else 0) * Aprod := by
        rw [Finset.sum_mul]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [Kn, Y1]
        rw [← Finset.sum_mul]
        by_cases hcond : (kappa W (x i), m.1, vecTake i.1 i.2.le (fun j => kappa W (x j))) = (ki, m₁, kpre)
        · have hkpre_eq : ∀ j : Fin i.1, kappa W (x ⟨j.1, Nat.lt_trans j.2 i.2⟩) = kpre j :=
            fun j => congr_fun (congr_arg (fun t => t.2.2) hcond) j
          have hlhs : ∑ y : Fin n → Y₁ × Y₂,
              (if (kappa W (x i), vecTake i.1 i.2.le (fun j => (y j).1), m.1,
                    vecTake i.1 i.2.le (fun j => kappa W (x j))) = (ki, y1pre, m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) =
              (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) * Aprod := by
            have h1 : ∀ y : Fin n → Y₁ × Y₂,
                (if (kappa W (x i), vecTake i.1 i.2.le (fun j => (y j).1), m.1,
                      vecTake i.1 i.2.le (fun j => kappa W (x j))) = (ki, y1pre, m₁, kpre) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                else 0) =
                (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
                  (if vecTake i.1 i.2.le (fun j => (y j).1) = y1pre then (W.power n).trans x y else 0) := fun y => by
              simp only [Prod.mk.injEq] at hcond ⊢
              by_cases hy : vecTake i.1 i.2.le (fun j => (y j).1) = y1pre
              · simp [hcond.1, hcond.2.1, hcond.2.2, hy]
              · simp [hy]
            simp_rw [h1, ← Finset.mul_sum, code.joint_prefix_Y1_factor W i.1 i.2.le x y1pre]
            congr 1
            refine Finset.prod_congr rfl fun j _ => by rw [hkpre_eq j]
          have hrhs : (∑ y : Fin n → Y₁ × Y₂,
              if (kappa W (x i), m.1, vecTake i.1 i.2.le (fun j => kappa W (x j))) = (ki, m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) = 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x := by
            simp [hcond, ← Finset.mul_sum, (W.power n).sum_one]
          rw [hlhs, hrhs]
        · have hlhs : ∑ y : Fin n → Y₁ × Y₂,
              (if (kappa W (x i), vecTake i.1 i.2.le (fun j => (y j).1), m.1,
                    vecTake i.1 i.2.le (fun j => kappa W (x j))) = (ki, y1pre, m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) = 0 :=
            Finset.sum_eq_zero fun y _ => by
              simp only [Prod.mk.injEq] at hcond ⊢
              by_cases hc : kappa W (x i) = ki ∧ vecTake i.1 i.2.le (fun j => (y j).1) = y1pre ∧
                  m.1 = m₁ ∧ vecTake i.1 i.2.le (fun j => kappa W (x j)) = kpre
              · exact (hcond ⟨hc.1, hc.2.2.1, hc.2.2.2⟩).elim
              · simp [hc]
          have hrhs : ∑ y : Fin n → Y₁ × Y₂,
              (if (kappa W (x i), m.1, vecTake i.1 i.2.le (fun j => kappa W (x j))) = (ki, m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) = 0 := Finset.sum_eq_zero fun y _ => by simp [hcond]
          rw [hlhs, hrhs, zero_mul]
      have hsum2 : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
          (if (vecTake i.1 i.2.le (Y1 z), z.1.1, vecTake i.1 i.2.le (Kn z)) =
              (y1pre, m₁, kpre) then
            1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
          else 0) =
          (∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
            if (z.1.1, vecTake i.1 i.2.le (Kn z)) = (m₁, kpre) then
              1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
            else 0) * Aprod := by
        rw [Finset.sum_mul]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [Kn, Y1]
        rw [← Finset.sum_mul]
        by_cases hcond : (m.1, vecTake i.1 i.2.le (fun j => kappa W (x j))) = (m₁, kpre)
        · have hkpre_eq : ∀ j : Fin i.1, kappa W (x ⟨j.1, Nat.lt_trans j.2 i.2⟩) = kpre j :=
            fun j => congr_fun (congr_arg Prod.snd hcond) j
          have hlhs : ∑ y : Fin n → Y₁ × Y₂,
              (if (vecTake i.1 i.2.le (fun j => (y j).1), m.1,
                    vecTake i.1 i.2.le (fun j => kappa W (x j))) = (y1pre, m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) =
              (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) * Aprod := by
            have h1 : ∀ y : Fin n → Y₁ × Y₂,
                (if (vecTake i.1 i.2.le (fun j => (y j).1), m.1,
                      vecTake i.1 i.2.le (fun j => kappa W (x j))) = (y1pre, m₁, kpre) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                else 0) =
                (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
                  (if vecTake i.1 i.2.le (fun j => (y j).1) = y1pre then (W.power n).trans x y else 0) := fun y => by
              simp only [Prod.mk.injEq] at hcond ⊢
              by_cases hy : vecTake i.1 i.2.le (fun j => (y j).1) = y1pre
              · simp [hcond.1, hcond.2, hy]
              · simp [hy]
            simp_rw [h1, ← Finset.mul_sum, code.joint_prefix_Y1_factor W i.1 i.2.le x y1pre]
            congr 1
            refine Finset.prod_congr rfl fun j _ => by rw [hkpre_eq j]
          have hrhs : (∑ y : Fin n → Y₁ × Y₂,
              if (m.1, vecTake i.1 i.2.le (fun j => kappa W (x j))) = (m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) = 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x := by
            simp [hcond, ← Finset.mul_sum, (W.power n).sum_one]
          rw [hlhs, hrhs]
        · have hlhs : ∑ y : Fin n → Y₁ × Y₂,
              (if (vecTake i.1 i.2.le (fun j => (y j).1), m.1,
                    vecTake i.1 i.2.le (fun j => kappa W (x j))) = (y1pre, m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) = 0 :=
            Finset.sum_eq_zero fun y _ => by
              simp only [Prod.mk.injEq] at hcond ⊢
              by_cases hc : vecTake i.1 i.2.le (fun j => (y j).1) = y1pre ∧
                  m.1 = m₁ ∧ vecTake i.1 i.2.le (fun j => kappa W (x j)) = kpre
              · exact (hcond ⟨hc.2.1, hc.2.2⟩).elim
              · simp [hc]
          have hrhs : ∑ y : Fin n → Y₁ × Y₂,
              (if (m.1, vecTake i.1 i.2.le (fun j => kappa W (x j))) = (m₁, kpre) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
              else 0) = 0 := Finset.sum_eq_zero fun y _ => by simp [hcond]
          rw [hlhs, hrhs, zero_mul]
      rw [hsum1, hsum2]; ring
    -- Hence H(K_i | M₁, K_{<i}) ≤ H(K_i | M₁, Y₁_{<i})
    have hle_drop : condEntropy (J.map fun z => (Kn z i, (z.1.1, vecTake i.1 i.2.le (Kn z)))) ≤
        condEntropy (J.map fun z => (Kn z i, (z.1.1, vecTake i.1 i.2.le (Y1 z)))) := by
      have hnn := condMutualInfo_nonneg (J.map fun z =>
        (Kn z i, vecTake i.1 i.2.le (Kn z), (z.1.1, vecTake i.1 i.2.le (Y1 z))))
      unfold condMutualInfo at hmarkov_pre hnn
      unfold condEntropy
      simp only [map_comp_eq, Function.comp_def] at hmarkov_pre hnn ⊢
      -- Align the joint entropy terms and marginals
      have e_tot : shannonEntropy (J.map fun z =>
            (Kn z i, vecTake i.1 i.2.le (Y1 z), z.1.1, vecTake i.1 i.2.le (Kn z))) =
          shannonEntropy (J.map fun z =>
            (Kn z i, vecTake i.1 i.2.le (Kn z), z.1.1, vecTake i.1 i.2.le (Y1 z))) := by
        let e : RowClass W × (Fin i.1 → Y₁) × Fin M₁ × (Fin i.1 → RowClass W) ≃
            RowClass W × (Fin i.1 → RowClass W) × Fin M₁ × (Fin i.1 → Y₁) :=
          { toFun := fun t => (t.1, t.2.2.2, t.2.2.1, t.2.1)
            invFun := fun t => (t.1, t.2.2.2, t.2.2.1, t.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
      have e_mid : shannonEntropy (J.map fun z =>
            (vecTake i.1 i.2.le (Y1 z), z.1.1, vecTake i.1 i.2.le (Kn z))) =
          shannonEntropy (J.map fun z =>
            (vecTake i.1 i.2.le (Kn z), z.1.1, vecTake i.1 i.2.le (Y1 z))) := by
        let e : (Fin i.1 → Y₁) × Fin M₁ × (Fin i.1 → RowClass W) ≃
            (Fin i.1 → RowClass W) × Fin M₁ × (Fin i.1 → Y₁) :=
          { toFun := fun t => (t.2.2, t.2.1, t.1)
            invFun := fun t => (t.2.2, t.2.1, t.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
      have hs1 : (J.map fun z => (Kn z i, z.1.1, vecTake i.1 i.2.le (Kn z))).snd =
          J.map fun z => (z.1.1, vecTake i.1 i.2.le (Kn z)) := by
        refine probDist_eq_of_toVec ?_; funext p
        simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Kn z i)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
      have hs2 : (J.map fun z => (Kn z i, z.1.1, vecTake i.1 i.2.le (Y1 z))).snd =
          J.map fun z => (z.1.1, vecTake i.1 i.2.le (Y1 z)) := by
        refine probDist_eq_of_toVec ?_; funext p
        simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Kn z i)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
      rw [e_tot, e_mid] at hmarkov_pre
      rw [hs1, hs2]
      linarith
    -- (2b) Apply Lemma 1(c) to U_i' = (M₁, Y₁_{<i}) and K_i with channel reducedCh W
    let P_UK : ProbDist ((Fin M₁ × (Fin i.1 → Y₁)) × RowClass W) :=
      J.map fun z => ((z.1.1, vecTake i.1 i.2.le (Y1 z)), Kn z i)
    have hmod := modulus_condEntropy_le W P_UK
    have hswap_UK : P_UK.map Prod.swap =
        J.map fun z => (Kn z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))) := by
      rw [map_comp_eq]; rfl
    have hjoint_UK : ((dmcPrecomp (reducedCh W) Prod.snd).joint P_UK).map (fun z => (z.1.2, z.2, z.1.1)) =
        J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))) := by
      refine probDist_eq_of_toVec ?_
      funext ⟨ki, yi, m₁, y1pre⟩
      simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, P_UK, J, RandBCCode.joint]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((m₁, y1pre), ki)]
      · rw [Finset.sum_eq_single yi]
        · simp only [↓reduceIte, Finset.sum_mul]
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun m _ => ?_
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [Kn, Y1]
          rw [← Finset.sum_mul]
          by_cases hcond : m.1 = m₁ ∧ kappa W (x i) = ki
          · -- LHS: sum over y with vecTake i y1 = y1pre, times A(yi | ki)
            -- RHS: sum over y with vecTake (i+1) y1 = extend y1pre yi
            have hlhs : (∑ y : Fin n → Y₁ × Y₂,
                if ((m.1, vecTake i.1 i.2.le (fun j => (y j).1)), kappa W (x i)) = ((m₁, y1pre), ki) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                else 0) * (reducedCh W).trans ki yi =
                (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
                (∏ j : Fin i.1, (reducedCh W).trans (kappa W (x ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y1pre j)) *
                (reducedCh W).trans ki yi := by
              have h1 : ∀ y : Fin n → Y₁ × Y₂,
                  (if ((m.1, vecTake i.1 i.2.le (fun j => (y j).1)), kappa W (x i)) = ((m₁, y1pre), ki) then
                    1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                  else 0) =
                  (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
                    (if vecTake i.1 i.2.le (fun j => (y j).1) = y1pre then (W.power n).trans x y else 0) := fun y => by
                by_cases hy : vecTake i.1 i.2.le (fun j => (y j).1) = y1pre <;> simp [hcond.1, hcond.2, hy]
              simp_rw [h1, ← Finset.mul_sum, code.joint_prefix_Y1_factor W i.1 i.2.le x y1pre]
            let y1ext : Fin (i.1 + 1) → Y₁ := fun j => if h : j.1 < i.1 then y1pre ⟨j.1, h⟩ else yi
            have hrhs : ∑ y : Fin n → Y₁ × Y₂,
                (if (kappa W (x i), (y i).1, m.1, vecTake i.1 i.2.le (fun j => (y j).1)) =
                    (ki, yi, m₁, y1pre) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                else 0) =
                (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
                (∏ j : Fin (i.1 + 1), (reducedCh W).trans (kappa W (x ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)) (y1ext j)) := by
              have h1 : ∀ y : Fin n → Y₁ × Y₂,
                  (if (kappa W (x i), (y i).1, m.1, vecTake i.1 i.2.le (fun j => (y j).1)) =
                      (ki, yi, m₁, y1pre) then
                    1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                  else 0) =
                  (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
                    (if vecTake (i.1 + 1) i.2 (fun j => (y j).1) = y1ext then (W.power n).trans x y else 0) := fun y => by
                have hiff : ((y i).1 = yi ∧ vecTake i.1 i.2.le (fun j => (y j).1) = y1pre) ↔
                    vecTake (i.1 + 1) i.2 (fun j => (y j).1) = y1ext := by
                  constructor
                  · rintro ⟨hyi, hpre⟩
                    funext j
                    dsimp only [vecTake, y1ext]
                    by_cases hj : j.1 < i.1
                    · rw [dif_pos hj]; exact congr_fun hpre ⟨j.1, hj⟩
                    · rw [dif_neg hj]
                      have hjlt : j.1 < i.1 + 1 := j.2
                      have hjeq : (⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ : Fin n) = i := Fin.ext (show j.1 = i.1 by omega)
                      rw [hjeq]; exact hyi
                  · intro hext
                    refine ⟨?_, ?_⟩
                    · have := congr_fun hext ⟨i.1, Nat.lt_succ_self i.1⟩
                      simpa [vecTake, y1ext] using this
                    · funext j
                      have := congr_fun hext ⟨j.1, Nat.lt_succ_of_lt j.2⟩
                      simpa [vecTake, y1ext, j.2] using this
                by_cases h : vecTake (i.1 + 1) i.2 (fun j => (y j).1) = y1ext
                · have ⟨hyi, hpre⟩ := hiff.2 h
                  simp [hcond.1, hcond.2, hyi, hpre, h]
                · have hnot : ¬ ((y i).1 = yi ∧ vecTake i.1 i.2.le (fun j => (y j).1) = y1pre) :=
                    fun hp => h (hiff.1 hp)
                  simp only [Prod.mk.injEq, h]
                  by_cases hc : kappa W (x i) = ki ∧ (y i).1 = yi ∧ m.1 = m₁ ∧
                      vecTake i.1 i.2.le (fun j => (y j).1) = y1pre
                  · exact (hnot ⟨hc.2.1, hc.2.2.2⟩).elim
                  · simp [hc]
              simp_rw [h1, ← Finset.mul_sum, code.joint_prefix_Y1_factor W (i.1 + 1) i.2 x y1ext]
            rw [hlhs, hrhs, Fin.prod_univ_castSucc]
            have hlast : (reducedCh W).trans (kappa W (x ⟨(Fin.last i.1).1, Nat.lt_of_lt_of_le (Fin.last i.1).2 i.2⟩))
                (y1ext (Fin.last i.1)) = (reducedCh W).trans ki yi := by
              have hi_eq : (⟨(Fin.last i.1).1, Nat.lt_of_lt_of_le (Fin.last i.1).2 i.2⟩ : Fin n) = i := rfl
              simp [y1ext, hi_eq, hcond.2]
            have hpre_prod : ∏ j : Fin i.1,
                (reducedCh W).trans (kappa W (x ⟨(Fin.castSucc j).1, Nat.lt_of_lt_of_le (Fin.castSucc j).2 i.2⟩))
                  (y1ext (Fin.castSucc j)) =
                ∏ j : Fin i.1, (reducedCh W).trans (kappa W (x ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y1pre j) :=
              Finset.prod_congr rfl fun j _ => by simp [y1ext, j.2]
            rw [hlast, hpre_prod]; ring
          · have hlhs : ∑ y : Fin n → Y₁ × Y₂,
                (if ((m.1, vecTake i.1 i.2.le (fun j => (y j).1)), kappa W (x i)) = ((m₁, y1pre), ki) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                else 0) = 0 := Finset.sum_eq_zero fun y _ => by
              by_cases hc : ((m.1, vecTake i.1 i.2.le (fun j => (y j).1)), kappa W (x i)) = ((m₁, y1pre), ki)
              · simp only [Prod.mk.injEq] at hc; exact (hcond ⟨hc.1.1, hc.2⟩).elim
              · simp [hc]
            have hrhs : ∑ y : Fin n → Y₁ × Y₂,
                (if (kappa W (x i), (y i).1, m.1, vecTake i.1 i.2.le (fun j => (y j).1)) =
                    (ki, yi, m₁, y1pre) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (W.power n).trans x y
                else 0) = 0 := Finset.sum_eq_zero fun y _ => by
              by_cases hc : (kappa W (x i), (y i).1, m.1, vecTake i.1 i.2.le (fun j => (y j).1)) =
                  (ki, yi, m₁, y1pre)
              · simp only [Prod.mk.injEq] at hc; exact (hcond ⟨hc.2.2.1, hc.1⟩).elim
              · simp [hc]
            rw [hlhs, hrhs, zero_mul]
        · intro y' _ hy'; simp [hy']
        · simp
      · intro uk _ huk
        refine Finset.sum_eq_zero fun y' _ => ?_
        have : ¬ (uk.2 = ki ∧ uk.1 = (m₁, y1pre)) := fun ⟨h2, h1⟩ => huk (Prod.ext h1 h2)
        by_cases hc : (uk.2, y', uk.1) = (ki, yi, m₁, y1pre)
        · simp only [Prod.mk.injEq] at hc; exact (this ⟨hc.1, hc.2.2⟩).elim
        · simp [hc]
      · simp
    dsimp only at hmod
    rw [hswap_UK, hjoint_UK] at hmod
    exact hle_drop.trans hmod
  -- Step 3: Telescope ∑ i, I(K_i; Y₁_i | M₁, Y₁_{<i}) = I(X^n; Y₁^n | M₁)
  -- Actually we only need ≤ I(X^n; Y₁^n | M₁):
  -- I(K_i; Y₁_i | M₁, Y₁_{<i}) = H(Y₁_i | M₁, Y₁_{<i}) - H(Y₁_i | M₁, Y₁_{<i}, K_i)
  -- and H(Y₁_i | M₁, Y₁_{<i}, K_i) ≥ H(Y₁_i | M₁, Y₁_{<i}, X^n) (conditioning reduces entropy, since K_i = κ(X_i))!
  -- Wait: H(Y₁_i | M₁, Y₁_{<i}, K_i) ≥ H(Y₁_i | M₁, Y₁_{<i}, X^n) gives `≤`, which is ALL we need!
  -- That avoids proving the extra Markov equality H(Y₁_i | M₁, Y₁_{<i}, K_i) = H(Y₁_i | M₁, Y₁_{<i}, X^n)!
  have htelescope : ∑ i : Fin n,
      condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z)))) ≤
      condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) := by
    -- Express RHS = H(Y₁^n | M₁) - H(Y₁^n | M₁, X^n)
    -- = ∑ i, [H(Y₁_i | M₁, Y₁_{<i}) - H(Y₁_i | (M₁, X^n), Y₁_{<i})]
    have hrhs_eq : condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) =
        condEntropy (J.map fun z => (Y1 z, z.1.1)) -
        condEntropy (J.map fun z => (Y1 z, (z.1.1, z.2.1))) := by
      unfold condMutualInfo condEntropy
      simp only [map_comp_eq, Function.comp_def]
      have e1 : shannonEntropy (J.map fun z => (z.2.1, Y1 z, z.1.1)) =
          shannonEntropy (J.map fun z => (Y1 z, z.1.1, z.2.1)) := by
        let e : (Fin n → X) × (Fin n → Y₁) × Fin M₁ ≃ (Fin n → Y₁) × Fin M₁ × (Fin n → X) :=
          { toFun := fun t => (t.2.1, t.2.2, t.1)
            invFun := fun t => (t.2.2, t.1, t.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
      have e2 : shannonEntropy (J.map fun z => (z.2.1, z.1.1)) =
          shannonEntropy (J.map fun z => (z.1.1, z.2.1)) := by
        rw [← shannonEntropy_swap, map_comp_eq]; rfl
      have hs1 : (J.map fun z => (Y1 z, z.1.1)).snd = J.map fun z => z.1.1 := by
        refine probDist_eq_of_toVec ?_; funext m
        simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Y1 z)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
      have hs2 : (J.map fun z => (Y1 z, z.1.1, z.2.1)).snd = J.map fun z => (z.1.1, z.2.1) := by
        refine probDist_eq_of_toVec ?_; funext p
        simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Y1 z)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
      rw [e1, e2, hs1, hs2]; ring
    rw [hrhs_eq, condEntropy_pi_chain_rule J Y1 (fun z => z.1.1),
      condEntropy_pi_chain_rule J Y1 (fun z => (z.1.1, z.2.1)), ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    -- Show I(K_i; Y₁_i | M₁, Y₁_{<i}) ≤ H(Y₁_i | M₁, Y₁_{<i}) - H(Y₁_i | (M₁, X^n), Y₁_{<i})
    -- Equivalently H(Y₁_i | (M₁, X^n), Y₁_{<i}) ≤ H(Y₁_i | K_i, M₁, Y₁_{<i}), which is
    -- I(X^n; Y₁_i | K_i, M₁, Y₁_{<i}) ≥ 0 (since K_i = κ(X_i) is a function of X^n)!
    have hnn := condMutualInfo_nonneg (J.map fun z =>
      (z.2.1, Y1 z i, (Kn z i, z.1.1, vecTake i.1 i.2.le (Y1 z))))
    unfold condMutualInfo at hnn ⊢
    unfold condEntropy
    simp only [map_comp_eq, Function.comp_def] at hnn ⊢
    -- Since Kn z i = kappa W (z.2.1 i), adding Kn z i to z.2.1 is an injection!
    have hinj1 : shannonEntropy (J.map fun z =>
          (z.2.1, Kn z i, z.1.1, vecTake i.1 i.2.le (Y1 z))) =
        shannonEntropy (J.map fun z => ((z.1.1, z.2.1), vecTake i.1 i.2.le (Y1 z))) := by
      let f : ((Fin M₁ × (Fin n → X)) × (Fin i.1 → Y₁)) →
          ((Fin n → X) × RowClass W × Fin M₁ × (Fin i.1 → Y₁)) :=
        fun t => (t.1.2, kappa W (t.1.2 i), t.1.1, t.2)
      have hf : Function.Injective f := fun a b h => by
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2.2.1 h.1) h.2.2.2
      have hmap : J.map (fun z => (z.2.1, Kn z i, z.1.1, vecTake i.1 i.2.le (Y1 z))) =
          (J.map fun z => ((z.1.1, z.2.1), vecTake i.1 i.2.le (Y1 z))).map f := by
        rw [map_comp_eq]; rfl
      rw [hmap, shannonEntropy_map_of_injective _ hf]
    have hinj2 : shannonEntropy (J.map fun z =>
          (z.2.1, Y1 z i, Kn z i, z.1.1, vecTake i.1 i.2.le (Y1 z))) =
        shannonEntropy (J.map fun z => (Y1 z i, (z.1.1, z.2.1), vecTake i.1 i.2.le (Y1 z))) := by
      let f : (Y₁ × (Fin M₁ × (Fin n → X)) × (Fin i.1 → Y₁)) →
          ((Fin n → X) × Y₁ × RowClass W × Fin M₁ × (Fin i.1 → Y₁)) :=
        fun t => (t.2.1.2, t.1, kappa W (t.2.1.2 i), t.2.1.1, t.2.2)
      have hf : Function.Injective f := fun a b h => by
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext (Prod.ext h.2.2.2.1 h.1) h.2.2.2.2)
      have hmap : J.map (fun z => (z.2.1, Y1 z i, Kn z i, z.1.1, vecTake i.1 i.2.le (Y1 z))) =
          (J.map fun z => (Y1 z i, (z.1.1, z.2.1), vecTake i.1 i.2.le (Y1 z))).map f := by
        rw [map_comp_eq]; rfl
      rw [hmap, shannonEntropy_map_of_injective _ hf]
    have e3 : shannonEntropy (J.map fun z => (Y1 z i, Kn z i, z.1.1, vecTake i.1 i.2.le (Y1 z))) =
        shannonEntropy (J.map fun z => (Kn z i, Y1 z i, z.1.1, vecTake i.1 i.2.le (Y1 z))) := by
      let e : Y₁ × RowClass W × Fin M₁ × (Fin i.1 → Y₁) ≃
          RowClass W × Y₁ × Fin M₁ × (Fin i.1 → Y₁) :=
        { toFun := fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2)
          invFun := fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have hs1 : (J.map fun z => (Y1 z i, z.1.1, vecTake i.1 i.2.le (Y1 z))).snd =
        J.map fun z => (z.1.1, vecTake i.1 i.2.le (Y1 z)) := by
      refine probDist_eq_of_toVec ?_; funext p
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (Y1 z i)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have hs2 : (J.map fun z => (Y1 z i, (z.1.1, z.2.1), vecTake i.1 i.2.le (Y1 z))).snd =
        J.map fun z => ((z.1.1, z.2.1), vecTake i.1 i.2.le (Y1 z)) := by
      refine probDist_eq_of_toVec ?_; funext p
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (Y1 z i)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    rw [hinj1, hinj2, e3] at hnn
    rw [hs1, hs2]
    linarith
  -- Step 4: Jensen's inequality for the concave nondecreasing function `etaHat W`
  have hjensen : ∑ i : Fin n,
      etaHat W (condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) ≤
      (n : ℝ) * etaHat W ((∑ i : Fin n,
        condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) / (n : ℝ)) := by
    have hc := (etaHat_concave W).le_map_sum (t := Finset.univ)
      (w := fun _ : Fin n => (1 : ℝ) / (n : ℝ))
      (p := fun i : Fin n => condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z)))))
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Fintype.card_fin, hn_pos.ne'])
      (fun i _ => condMutualInfo_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hn_pos.le
    have h1 : (n : ℝ) * ((1 : ℝ) / (n : ℝ) * ∑ i : Fin n,
        etaHat W (condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z)))))) =
        ∑ i : Fin n,
        etaHat W (condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) := by
      field_simp [hn_pos.ne']
    have h2 : (1 : ℝ) / (n : ℝ) * ∑ i : Fin n,
        condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z)))) =
        (∑ i : Fin n,
          condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) / (n : ℝ) := by
      ring
    rwa [h1, h2] at hmul
  have havg_nn : 0 ≤ (∑ i : Fin n,
      condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => condMutualInfo_nonneg _) hn_pos.le
  have havg_le : (∑ i : Fin n,
      condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) / (n : ℝ) ≤
      C₁ W - R₁ + εn := by
    rw [div_le_iff₀ hn_pos]
    linarith [htelescope.trans hpart_a]
  calc ∑ i : Fin n, condEntropy (J.map fun z => (Kn z i, (z.1.1, vecTake i.1 i.2.le (Kn z))))
      ≤ ∑ i : Fin n,
          etaHat W (condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ ≤ (n : ℝ) * etaHat W ((∑ i : Fin n,
          condMutualInfo (J.map fun z => (Kn z i, Y1 z i, (z.1.1, vecTake i.1 i.2.le (Y1 z))))) / (n : ℝ)) := hjensen
    _ ≤ (n : ℝ) * etaHat W (C₁ W - R₁ + εn) :=
        mul_le_mul_of_nonneg_left (etaHat_mono W havg_nn havg_le) hn_pos.le

/-- **Theorem 1 (`thm:structure`)**: Full bundled operational corner structure (parts (a)–(d)). -/
theorem corner_structure {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ} (hn : 0 < n)
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    let J := code.joint W
    let R₁ : ℝ := log2 (M₁ : ℝ) / (n : ℝ)
    let εn : ℝ := fanoTerm n M₁ (code.avgError W)
    let Y1 : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) → (Fin n → Y₁) :=
    fun z i => (z.2.2 i).1
    let Kn : _ → (Fin n → RowClass W) := fun z i => kappa W (z.2.1 i)
    0 ≤ C₁ W - R₁ + εn ∧
    condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) ≤ (n : ℝ) * (C₁ W - R₁ + εn) ∧
    mutualInfo (J.map fun z => (z.1.2, Y1 z)) ≤ (n : ℝ) * (C₁ W - R₁ + εn) ∧
    condEntropy (J.map fun z => (Kn z, z.1.1)) ≤ (n : ℝ) * etaHat W (C₁ W - R₁ + εn) ∧
    mutualInfo (J.map fun z => (z.1.2, Kn z)) ≤ condEntropy (J.map fun z => (Kn z, z.1.1)) ∧
    condEntropy (J.map fun z => (Kn z, Y1 z)) ≤
      condEntropy (J.map fun z => (Kn z, z.1.1)) + (n : ℝ) * εn := by
  obtain ⟨h0, ha, hb, hd1, hd2⟩ := corner_structure_abd W hn code
  exact ⟨h0, ha, hb, corner_structure_c W hn code, hd1, hd2⟩

/-! ### Randomized-encoder ceiling-alphabet capacity equivalence -/

/-- Ceiling message count `⌈2^{n R}⌉` used in Section II-B and Corollary 1 of the paper. -/
noncomputable def ceilMsgCount (n : ℕ) (R : ℝ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

lemma ceilMsgCount_pos (n : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 < ceilMsgCount n R := by
  unfold ceilMsgCount
  exact Nat.ceil_pos.mpr (by positivity)

lemma floorMsgCount_le_ceilMsgCount (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ ceilMsgCount n R :=
  max_le (ceilMsgCount_pos n hR) (Nat.floor_le_ceil _)

lemma ceilMsgCount_le_floorMsgCount_eventually {R R' : ℝ} (hR' : 0 ≤ R')
    (h : R' < R ∨ (R' = 0 ∧ R = 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ceilMsgCount n R' ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) := by
  rcases h with hlt | ⟨rfl, rfl⟩
  · refine ⟨Nat.ceil (2 / (R - R')) + 1, fun n hn => ?_⟩
    have hdiff : 0 < R - R' := sub_pos.mpr hlt
    have hn_gt : 2 / (R - R') < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_of_succ_le hn)
    have hmul_ge : (2 : ℝ) ≤ (n : ℝ) * (R - R') := by
      have := (div_lt_iff₀ hdiff).1 hn_gt
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R') :=
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hR')
    have hpow_diff : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R - R')) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hmul_ge
    have hpow_eq : (2 : ℝ) ^ ((n : ℝ) * R) =
        (2 : ℝ) ^ ((n : ℝ) * R') * (2 : ℝ) ^ ((n : ℝ) * (R - R')) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hgap : (2 : ℝ) ^ ((n : ℝ) * R') + 2 ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      rw [hpow_eq]; nlinarith
    have hceil_lt : (ceilMsgCount n R' : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R') + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hfloor_gt : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hle_floor : ceilMsgCount n R' ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := by
      exact_mod_cast (show (ceilMsgCount n R' : ℝ) ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) by linarith)
    exact le_trans hle_floor (Nat.le_max_right 1 _)
  · refine ⟨0, fun n _ => ?_⟩
    simp [ceilMsgCount]

/-- Operational achievability with possibly randomized encoders and ceiling message counts
`⌈2^{n R₁}⌉ × ⌈2^{n R₂}⌉`, matching Section II-B of the paper. -/
def IsRandCeilBCAchievable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∃ (codes : ∀ n : ℕ, RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂)
      (ceilMsgCount n R₁) (ceilMsgCount n R₂) n),
    Filter.Tendsto (fun n => (codes n).avgError W) Filter.atTop (𝓝 0)

/-- Broadcast channel capacity region under randomized encoders and ceiling message counts. -/
def bcCapacityRegionRandCeil {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Set (ℝ × ℝ) :=
  closure { p | IsRandCeilBCAchievable W p.1 p.2 }

/-- Cyclic-shift pigeonhole lemma: for `0 < M ≤ M'`, there is an injection `f : Fin M ↪ Fin M'`
whose average over `g ∘ f` does not exceed the global average of `g`. -/
private lemma exists_emb_avg_le {M M' : ℕ} (hM : 0 < M) (hle : M ≤ M') (g : Fin M' → ℝ) :
    ∃ f : Fin M ↪ Fin M',
      (1 / (M : ℝ)) * ∑ j : Fin M, g (f j) ≤ (1 / (M' : ℝ)) * ∑ i : Fin M', g i := by
  have hM'_pos : 0 < M' := Nat.lt_of_lt_of_le hM hle
  let shift : Fin M' → Fin M ↪ Fin M' := fun s =>
    { toFun := fun j => ⟨(j.1 + s.1) % M', Nat.mod_lt _ hM'_pos⟩
      inj' := fun j1 j2 h => by
        have hval : (j1.1 + s.1) % M' = (j2.1 + s.1) % M' := congr_arg Fin.val h
        have hj1 : j1.1 < M' := Nat.lt_of_lt_of_le j1.2 hle
        have hj2 : j2.1 < M' := Nat.lt_of_lt_of_le j2.2 hle
        have hs : s.1 < M' := s.2
        apply Fin.ext
        by_cases h1 : j1.1 + s.1 < M' <;> by_cases h2 : j2.1 + s.1 < M'
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega }
  have hsum_shift : ∑ s : Fin M', ∑ j : Fin M, g (shift s j) = (M : ℝ) * ∑ i : Fin M', g i := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin M, ∑ s : Fin M', g (shift s j) = ∑ i : Fin M', g i := fun j => by
      refine Finset.sum_nbij (fun s => shift s j) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro s1 _ s2 _ h
        have hval : (j.1 + s1.1) % M' = (j.1 + s2.1) % M' := congr_arg Fin.val h
        have hj : j.1 < M' := Nat.lt_of_lt_of_le j.2 hle
        apply Fin.ext
        by_cases h1 : j.1 + s1.1 < M' <;> by_cases h2 : j.1 + s2.1 < M'
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      · intro i _
        let s0 : Fin M' := ⟨(i.1 + M' - j.1) % M', Nat.mod_lt _ hM'_pos⟩
        refine ⟨s0, Finset.mem_univ _, Fin.ext ?_⟩
        have hj : j.1 < M' := Nat.lt_of_lt_of_le j.2 hle
        dsimp only [shift, Function.Embedding.coeFn_mk]
        change (j.1 + (i.1 + M' - j.1) % M') % M' = i.1
        have hmod : (j.1 + (i.1 + M' - j.1) % M') % M' = (j.1 + (i.1 + M' - j.1)) % M' := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod]
        have hadd : j.1 + (i.1 + M' - j.1) = i.1 + M' := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM'r : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
  have hne : (Finset.univ : Finset (Fin M')).Nonempty := ⟨⟨0, hM'_pos⟩, Finset.mem_univ _⟩
  obtain ⟨s0, _, hs0⟩ := Finset.exists_le_of_sum_le hne (show ∑ s : Fin M',
      ((1 / (M : ℝ)) * ∑ j : Fin M, g (shift s j)) ≤
      ∑ _s : Fin M', ((1 / (M' : ℝ)) * ∑ i : Fin M', g i) by
    rw [← Finset.mul_sum, hsum_shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMr.ne', hM'r.ne']; exact le_rfl)
  exact ⟨shift s0, hs0⟩

/-- Average error of a deterministic broadcast code. -/
private noncomputable def detErr {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (enc : Fin M₁ → Fin M₂ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂) : ℝ := by
  classical
  exact ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
    ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
      if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
      then (W.power n).trans (enc m₁ m₂) y else 0

private lemma detBCCode_avgError {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc : Fin M₁ → Fin M₂ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂) :
    (detBCCode hM₁ hM₂ enc dec₁ dec₂).avgError W = detErr W enc dec₁ dec₂ := by
  classical
  unfold detBCCode RandBCCode.avgError RandBCCode.joint ProbDist.delta detErr
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (enc m₁ m₂)]
  · simp only [↓reduceIte, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
  · simp

/-- Shrink message count `M₂'` down to `M₂` without increasing deterministic average error. -/
private lemma detCode_shrink_snd {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ M₂' n : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hle : M₂ ≤ M₂')
    (enc : Fin M₁ → Fin M₂' → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂') :
    ∃ (enc' : Fin M₁ → Fin M₂ → Fin n → X) (dec₂' : (Fin n → Y₂) → Fin M₂),
      detErr W enc' dec₁ dec₂' ≤ detErr W enc dec₁ dec₂ := by
  classical
  have hM₂'_pos : 0 < M₂' := Nat.lt_of_lt_of_le hM₂ hle
  let errOf : Fin M₂' → ℝ := fun m₂ =>
    (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, ∑ y : Fin n → Y₁ × Y₂,
      if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
      then (W.power n).trans (enc m₁ m₂) y else 0
  obtain ⟨f, hf⟩ := exists_emb_avg_le hM₂ hle errOf
  let dec₂' : (Fin n → Y₂) → Fin M₂ := fun y₂ =>
    if h : ∃ j : Fin M₂, f j = dec₂ y₂ then Classical.choose h else ⟨0, hM₂⟩
  refine ⟨fun m₁ j => enc m₁ (f j), dec₂', ?_⟩
  have hM₁r : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
  have hM₂r : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  have hM₂'r : (M₂' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂'_pos.ne'
  have herr_le : detErr W (fun m₁ j => enc m₁ (f j)) dec₁ dec₂' ≤
      (1 / (M₂ : ℝ)) * ∑ j : Fin M₂, errOf (f j) := by
    unfold detErr
    rw [Finset.sum_comm]
    have hrhs : (1 / (M₂ : ℝ)) * ∑ j : Fin M₂, errOf (f j) =
        ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ j : Fin M₂, ∑ m₁ : Fin M₁, ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ f j
          then (W.power n).trans (enc m₁ (f j)) y else 0 := by
      unfold errOf
      rw [← Finset.mul_sum, ← mul_assoc, Nat.cast_mul]
      congr 1; field_simp [hM₁r, hM₂r]
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m₁ _ =>
      Finset.sum_le_sum fun y _ => ?_) (by positivity)
    by_cases hcond : dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ f j
    · rw [if_pos hcond]; split_ifs; exact le_rfl; exact (W.power n).nonneg _ _
    · push Not at hcond
      have hdec₂' : dec₂' (fun i => (y i).2) = j := by
        unfold dec₂'
        have hex : ∃ j' : Fin M₂, f j' = dec₂ (fun i => (y i).2) := ⟨j, hcond.2.symm⟩
        rw [dif_pos hex]
        exact f.injective ((Classical.choose_spec hex).trans hcond.2)
      rw [if_neg (by simp [hcond.1, hdec₂']), if_neg (by simp [hcond.1, hcond.2])]
  have herr_orig : (1 / (M₂' : ℝ)) * ∑ m₂ : Fin M₂', errOf m₂ = detErr W enc dec₁ dec₂ := by
    unfold errOf detErr
    rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm, Nat.cast_mul]
    congr 1; field_simp [hM₁r, hM₂'r]
  exact herr_le.trans (hf.trans herr_orig.le)

/-- Shrink message count `M₁'` down to `M₁` without increasing deterministic average error. -/
private lemma detCode_shrink_fst {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₁' M₂ n : ℕ}
    (hM₁ : 0 < M₁) (hle : M₁ ≤ M₁') (hM₂ : 0 < M₂)
    (enc : Fin M₁' → Fin M₂ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁') (dec₂ : (Fin n → Y₂) → Fin M₂) :
    ∃ (enc' : Fin M₁ → Fin M₂ → Fin n → X) (dec₁' : (Fin n → Y₁) → Fin M₁),
      detErr W enc' dec₁' dec₂ ≤ detErr W enc dec₁ dec₂ := by
  classical
  have hM₁'_pos : 0 < M₁' := Nat.lt_of_lt_of_le hM₁ hle
  let errOf : Fin M₁' → ℝ := fun m₁ =>
    (1 / (M₂ : ℝ)) * ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
      if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
      then (W.power n).trans (enc m₁ m₂) y else 0
  obtain ⟨f, hf⟩ := exists_emb_avg_le hM₁ hle errOf
  let dec₁' : (Fin n → Y₁) → Fin M₁ := fun y₁ =>
    if h : ∃ j : Fin M₁, f j = dec₁ y₁ then Classical.choose h else ⟨0, hM₁⟩
  refine ⟨fun j m₂ => enc (f j) m₂, dec₁', ?_⟩
  have hM₁r : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
  have hM₁'r : (M₁' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁'_pos.ne'
  have hM₂r : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  have herr_le : detErr W (fun j m₂ => enc (f j) m₂) dec₁' dec₂ ≤
      (1 / (M₁ : ℝ)) * ∑ j : Fin M₁, errOf (f j) := by
    unfold detErr
    have hrhs : (1 / (M₁ : ℝ)) * ∑ j : Fin M₁, errOf (f j) =
        ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ j : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) ≠ f j ∨ dec₂ (fun i => (y i).2) ≠ m₂
          then (W.power n).trans (enc (f j) m₂) y else 0 := by
      unfold errOf
      rw [← Finset.mul_sum, ← mul_assoc, Nat.cast_mul]
      congr 1; field_simp [hM₁r, hM₂r]
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m₂ _ =>
      Finset.sum_le_sum fun y _ => ?_) (by positivity)
    by_cases hcond : dec₁ (fun i => (y i).1) ≠ f j ∨ dec₂ (fun i => (y i).2) ≠ m₂
    · rw [if_pos hcond]; split_ifs; exact le_rfl; exact (W.power n).nonneg _ _
    · push Not at hcond
      have hdec₁' : dec₁' (fun i => (y i).1) = j := by
        unfold dec₁'
        have hex : ∃ j' : Fin M₁, f j' = dec₁ (fun i => (y i).1) := ⟨j, hcond.1.symm⟩
        rw [dif_pos hex]
        exact f.injective ((Classical.choose_spec hex).trans hcond.1)
      rw [if_neg (by simp [hdec₁', hcond.2]), if_neg (by simp [hcond.1, hcond.2])]
  have herr_orig : (1 / (M₁' : ℝ)) * ∑ m₁ : Fin M₁', errOf m₁ = detErr W enc dec₁ dec₂ := by
    unfold errOf detErr
    rw [← Finset.mul_sum, ← mul_assoc, Nat.cast_mul]
    congr 1; field_simp [hM₁'r, hM₂r]
  exact herr_le.trans (hf.trans herr_orig.le)

/-- Standard derandomization: every randomized broadcast code has a deterministic encoder with
the same decoders and no larger average error probability. -/
private lemma derandomize_randBCCode {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    ∃ enc : Fin M₁ → Fin M₂ → Fin n → X,
      detErr W enc code.dec₁ code.dec₂ ≤ code.avgError W := by
  classical
  let errX : Fin M₁ → Fin M₂ → (Fin n → X) → ℝ := fun m₁ m₂ x =>
    ∑ y : Fin n → Y₁ × Y₂,
      if code.dec₁ (fun i => (y i).1) ≠ m₁ ∨ code.dec₂ (fun i => (y i).2) ≠ m₂
      then (W.power n).trans x y else 0
  have hmin : ∀ m₁ m₂, ∃ x₀ : Fin n → X,
      errX m₁ m₂ x₀ ≤ ∑ x : Fin n → X, (code.enc m₁ m₂).pmf x * errX m₁ m₂ x := fun m₁ m₂ => by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ (errX m₁ m₂) Finset.univ_nonempty
    refine ⟨x₀, ?_⟩
    calc errX m₁ m₂ x₀
        = (∑ x : Fin n → X, (code.enc m₁ m₂).pmf x) * errX m₁ m₂ x₀ := by
            rw [(code.enc m₁ m₂).sum_one, one_mul]
      _ = ∑ x : Fin n → X, (code.enc m₁ m₂).pmf x * errX m₁ m₂ x₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ x : Fin n → X, (code.enc m₁ m₂).pmf x * errX m₁ m₂ x :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hx₀ x (Finset.mem_univ x)) ((code.enc m₁ m₂).nonneg x)
  choose enc henc using hmin
  refine ⟨enc, ?_⟩
  have havg_eq : code.avgError W =
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ x : Fin n → X, (code.enc m₁ m₂).pmf x * errX m₁ m₂ x := by
    unfold RandBCCode.avgError RandBCCode.joint errX
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [havg_eq]
  unfold detErr
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ =>
    Finset.sum_le_sum fun m₂ _ => henc m₁ m₂) (by positivity)

/-- Every rate pair achievable with randomized encoders and ceiling message counts is also
achievable under `IsBCAchievable` (deterministic encoders and floored message counts). -/
lemma isBCAchievable_of_isRandCeilBCAchievable {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {R₁ R₂ : ℝ} (h : IsRandCeilBCAchievable W R₁ R₂) :
    IsBCAchievable W R₁ R₂ := by
  classical
  obtain ⟨hR₁, hR₂, codes, htend⟩ := h
  refine ⟨hR₁, hR₂, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun n hn => ?_⟩
  have herr_lt : (codes n).avgError W < ε := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((codes n).avgError_nonneg W)] at hd
    exact hd
  obtain ⟨enc0, henc0⟩ := derandomize_randBCCode W (codes n)
  let M₁f := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  let M₂f := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have hM₁f : 0 < M₁f := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have hM₂f : 0 < M₂f := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  obtain ⟨enc1, dec₁', h1⟩ := detCode_shrink_fst W hM₁f (floorMsgCount_le_ceilMsgCount n hR₁)
    (ceilMsgCount_pos n hR₂) enc0 (codes n).dec₁ (codes n).dec₂
  obtain ⟨enc2, dec₂', h2⟩ := detCode_shrink_snd W hM₁f hM₂f (floorMsgCount_le_ceilMsgCount n hR₂)
    enc1 dec₁' (codes n).dec₂
  exact ⟨enc2, dec₁', dec₂', (h2.trans (h1.trans henc0)).trans herr_lt.le⟩

/-- Conversely, every rate pair achievable under `IsBCAchievable` yields randomized-encoder
ceiling-alphabet achievability at every slightly backed-off rate pair `(R₁', R₂')`. -/
lemma isRandCeilBCAchievable_of_isBCAchievable_slack {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {R₁ R₂ R₁' R₂' : ℝ}
    (h : IsBCAchievable W R₁ R₂) (hR₁' : 0 ≤ R₁') (hR₂' : 0 ≤ R₂')
    (h1 : R₁' < R₁ ∨ (R₁' = 0 ∧ R₁ = 0)) (h2 : R₂' < R₂ ∨ (R₂' = 0 ∧ R₂ = 0)) :
    IsRandCeilBCAchievable W R₁' R₂' := by
  classical
  obtain ⟨_, _, hcodes⟩ := h
  obtain ⟨N₁, hN₁⟩ := ceilMsgCount_le_floorMsgCount_eventually hR₁' h1
  obtain ⟨N₂, hN₂⟩ := ceilMsgCount_le_floorMsgCount_eventually hR₂' h2
  have hexN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
      ∃ (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
        (dec₂ : (Fin n → Y₂) → Fin M₂), detErr W enc dec₁ dec₂ ≤ 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨N, hN⟩ := hcodes (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨N, hN⟩
  choose Nseq hNseq using hexN
  -- For each n, pick a single code achieving the best available accuracy 1 / (k + 1)
  have hbuild : ∀ n : ℕ,
      ∃ code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) (ceilMsgCount n R₁') (ceilMsgCount n R₂') n,
        ∀ k : ℕ, k ≤ n → Nseq k ≤ n → N₁ ≤ n → N₂ ≤ n → code.avgError W ≤ 1 / ((k : ℝ) + 1) := by
    intro n
    let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k => Nseq k ≤ n)
    by_cases hcond : S.Nonempty ∧ N₁ ≤ n ∧ N₂ ≤ n
    · let kmax : ℕ := S.max' hcond.1
      have hkmax_mem : kmax ∈ S := Finset.max'_mem S hcond.1
      have hkmax_N : Nseq kmax ≤ n := (Finset.mem_filter.mp hkmax_mem).2
      obtain ⟨enc0, dec₁0, dec₂0, herr0⟩ := hNseq kmax n hkmax_N
      have hM₁_pos : 0 < ceilMsgCount n R₁' := ceilMsgCount_pos n hR₁'
      have hM₂_pos : 0 < ceilMsgCount n R₂' := ceilMsgCount_pos n hR₂'
      have hM₂f_pos : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
      obtain ⟨enc1, dec₁1, hsh1⟩ := detCode_shrink_fst W hM₁_pos (hN₁ n hcond.2.1) hM₂f_pos enc0 dec₁0 dec₂0
      obtain ⟨enc2, dec₂2, hsh2⟩ := detCode_shrink_snd W hM₁_pos hM₂_pos (hN₂ n hcond.2.2) enc1 dec₁1 dec₂0
      refine ⟨detBCCode hM₁_pos hM₂_pos enc2 dec₁1 dec₂2, fun k hkn hNk _ _ => ?_⟩
      rw [detBCCode_avgError]
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hNk⟩
      have hk_le : k ≤ kmax := Finset.le_max' S k hk_mem
      have hinv : (1 : ℝ) / ((kmax : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_le)
      exact (hsh2.trans (hsh1.trans herr0)).trans hinv
    · let x0 : X := Classical.arbitrary X
      let dummy : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) (ceilMsgCount n R₁') (ceilMsgCount n R₂') n :=
        { hM₁ := ceilMsgCount_pos n hR₁'
          hM₂ := ceilMsgCount_pos n hR₂'
          enc := fun _ _ => ProbDist.delta (fun _ => x0)
          dec₁ := fun _ => ⟨0, ceilMsgCount_pos n hR₁'⟩
          dec₂ := fun _ => ⟨0, ceilMsgCount_pos n hR₂'⟩ }
      refine ⟨dummy, fun k hkn hNk h1n h2n => ?_⟩
      exfalso
      exact hcond ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hNk⟩⟩, h1n, h2n⟩
  choose codes hcodes_bd using hbuild
  refine ⟨hR₁', hR₂', codes, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨max (max k (Nseq k)) (max N₁ N₂), fun n hn => ?_⟩
  have hkn : k ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hNk : Nseq k ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h1n : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h2n : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have herr := hcodes_bd n k hkn hNk h1n h2n
  have hlt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hε).1 hk
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((codes n).avgError_nonneg W)]
  exact herr.trans_lt hlt

/-- **Equivalence of coding conventions**: randomized encoders with ceiling message counts
`⌈2^{n R_j}⌉` define the exact same broadcast channel capacity region as deterministic encoders
with floored message counts `max 1 ⌊2^{n R_j}⌋`. -/
theorem bcCapacityRegionRandCeil_eq_bcCapacityRegion {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    bcCapacityRegionRandCeil W = bcCapacityRegion W := by
  apply Set.Subset.antisymm
  · exact closure_mono fun p hp => isBCAchievable_of_isRandCeilBCAchievable W hp
  · refine closure_minimal (fun p hp => ?_) isClosed_closure
    rw [bcCapacityRegionRandCeil, Metric.mem_closure_iff]
    intro ε hε
    let R₁' := max 0 (p.1 - ε / 2)
    let R₂' := max 0 (p.2 - ε / 2)
    have h1 : R₁' < p.1 ∨ (R₁' = 0 ∧ p.1 = 0) := by
      by_cases hp1 : p.1 = 0
      · right; exact ⟨by simp [R₁', hp1]; linarith, hp1⟩
      · left; have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm hp1)
        exact max_lt hp1_pos (by linarith)
    have h2 : R₂' < p.2 ∨ (R₂' = 0 ∧ p.2 = 0) := by
      by_cases hp2 : p.2 = 0
      · right; exact ⟨by simp [R₂', hp2]; linarith, hp2⟩
      · left; have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hp2)
        exact max_lt hp2_pos (by linarith)
    refine ⟨(R₁', R₂'), isRandCeilBCAchievable_of_isBCAchievable_slack W hp
      (le_max_left _ _) (le_max_left _ _) h1 h2, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      have hle : R₁' ≤ p.1 := max_le hp.1 (by linarith)
      have hge : p.1 - ε / 2 ≤ R₁' := le_max_right _ _
      constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]
      have hle : R₂' ≤ p.2 := max_le hp.2.1 (by linarith)
      have hge : p.2 - ε / 2 ≤ R₂' := le_max_right _ _
      constructor <;> linarith

/-! ### Corollary 1 (`cor:secrecy`): Automatic weak secrecy at the corner -/

/-- `R₂ ≥ 0` is weakly-secretly achievable at the corner (matching Corollary 1 of the paper) if
for every `δ > 0`, there exist rates `R₁' ≥ C₁ - δ`, `R₂' ≥ R₂ - δ` (with `0 ≤ R₁', R₂'`) and a
*single* sequence of `(⌈2^{n R₁'}⌉, ⌈2^{n R₂'}⌉, n)` randomized broadcast codes achieving both
vanishing error `P_e^{(n)} → 0` and asymptotic weak secrecy
`limsup_{n → ∞} (1/n) I(M₂; Y₁^n) ≤ δ`. -/
def IsWeaklySecretlyAchievableAtCorner {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (R₂ : ℝ) : Prop :=
  0 ≤ R₂ ∧
  ∀ δ > 0, ∃ R₁' R₂' : ℝ,
    0 ≤ R₁' ∧ 0 ≤ R₂' ∧ C₁ W - δ ≤ R₁' ∧ R₂ - δ ≤ R₂' ∧
    ∃ (codes : ∀ n : ℕ, RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂)
        (ceilMsgCount n R₁') (ceilMsgCount n R₂') n),
      Filter.Tendsto (fun n => (codes n).avgError W) Filter.atTop (𝓝 0) ∧
      Filter.limsup (fun n : ℕ =>
        mutualInfo (((codes n).joint W).map fun z => (z.1.2, fun i => (z.2.2 i).1)) / (n : ℝ))
        Filter.atTop ≤ δ

/-- Weakly-secret corner capacity `R_{2,sec}*(W)`. -/
noncomputable def cornerSecCap {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup { R₂ : ℝ | IsWeaklySecretlyAchievableAtCorner W R₂ }

/-- **Corollary 1 (`cor:secrecy`)**: Weak secrecy against receiver 1 is automatic at the corner:
`R_{2,sec}*(W) = R₂*(W)` for every finite DMBC `W`. -/
theorem corner_automatic_secrecy {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    cornerSecCap W = cornerCap W := by
  classical
  have hC0 : (C₁ W, (0 : ℝ)) ∈ bcCapacityRegion W :=
    martonInnerBound_subset_bcCapacityRegion' W
      ((mk_zero_mem_martonInnerBound_iff W (C₁ W)).2 ⟨capacity_nonneg _, le_rfl⟩)
  have hCne : { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ bcCapacityRegion W }.Nonempty := ⟨0, le_rfl, hC0⟩
  have hCbdd : BddAbove { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ bcCapacityRegion W } :=
    ⟨(marginalSnd W).capacity, fun r hr => (bcCapacityRegion_subset_box W hr.2).2.2⟩
  -- Every weakly-secretly achievable R₂ satisfies (C₁, R₂) ∈ bcCapacityRegion W
  have hsub1 : ∀ R₂, IsWeaklySecretlyAchievableAtCorner W R₂ → (C₁ W, R₂) ∈ bcCapacityRegion W := by
    intro R₂ ⟨hR₂0, hsec⟩
    unfold bcCapacityRegion
    rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨R₁', R₂', hR₁'0, hR₂'0, hR1, hR2, codes, htend, -⟩ := hsec (ε / 2) (by linarith)
    have hach : IsBCAchievable W R₁' R₂' :=
      isBCAchievable_of_isRandCeilBCAchievable W ⟨hR₁'0, hR₂'0, codes, htend⟩
    have hmem : (R₁', R₂') ∈ bcCapacityRegion W := subset_closure hach
    have hbox := bcCapacityRegion_subset_box W hmem
    have hdown : ∀ a b b' : ℝ, IsBCAchievable W a b' → 0 ≤ b → b ≤ b' → IsBCAchievable W a b := by
      intro a b b' ⟨ha0, _, hcodes⟩ hb0 hbb'
      refine ⟨ha0, hb0, fun η hη => ?_⟩
      obtain ⟨N, hN⟩ := hcodes η hη
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨enc, dec₁, dec₂, herr⟩ := hN n hn
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * a)))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * b)))
      let M₂' := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * b')))
      have hM₁_pos : 0 < M₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
      have hM₂_pos : 0 < M₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
      have hM₂_le : M₂ ≤ M₂' := max_le_max_left 1
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)))
      obtain ⟨enc', dec₂', hsh⟩ := detCode_shrink_snd W hM₁_pos hM₂_pos hM₂_le enc dec₁ dec₂
      exact ⟨enc', dec₁, dec₂', hsh.trans herr⟩
    let R₂'' := min R₂' R₂
    have hach'' : IsBCAchievable W R₁' R₂'' :=
      hdown R₁' R₂'' R₂' hach (le_min hach.2.1 hR₂0) (min_le_left _ _)
    refine ⟨(R₁', R₂''), subset_closure hach'', ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]; dsimp only
      have hR1_le : R₁' ≤ C₁ W := hbox.1.2
      constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]
      have h1 : R₂ - ε / 2 ≤ R₂'' := le_min hR2 (by linarith)
      have h2 : R₂'' ≤ R₂ := min_le_right _ _
      constructor <;> linarith
  -- Reverse direction: every R₂ ≥ 0 with (C₁, R₂) ∈ bcCapacityRegion W is weakly-secretly achievable
  have hsub2 : ∀ R₂ : ℝ, 0 ≤ R₂ → (C₁ W, R₂) ∈ bcCapacityRegion W →
      IsWeaklySecretlyAchievableAtCorner W R₂ := by
    intro R₂ hR₂0 hmem
    refine ⟨hR₂0, fun δ hδ => ?_⟩
    rw [← bcCapacityRegionRandCeil_eq_bcCapacityRegion W, bcCapacityRegionRandCeil,
      Metric.mem_closure_iff] at hmem
    obtain ⟨⟨R₁', R₂'⟩, ⟨hR₁'0, hR₂'0, codes, htend⟩, hdist⟩ := hmem (δ / 2) (by linarith)
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hR1_ge : C₁ W - δ / 2 ≤ R₁' := by
      have := (abs_lt.mp (Real.dist_eq _ _ ▸ hdist.1)).2; dsimp only at this; linarith
    have hR2_ge : R₂ - δ / 2 ≤ R₂' := by
      have := (abs_lt.mp (Real.dist_eq _ _ ▸ hdist.2)).2; dsimp only at this; linarith
    refine ⟨R₁', R₂', hR₁'0, hR₂'0, by linarith, by linarith, codes, htend, ?_⟩
    -- Prove Filter.limsup (leakage / n) atTop ≤ δ by showing eventually leakage / n ≤ δ
    let leak : ℕ → ℝ := fun n =>
      mutualInfo (((codes n).joint W).map fun z => (z.1.2, fun i => (z.2.2 i).1)) / (n : ℝ)
    have hleak_nn : ∀ n : ℕ, 0 ≤ leak n := fun n =>
      div_nonneg (mutualInfo_nonneg _) (Nat.cast_nonneg n)
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop leak :=
      Filter.isCoboundedUnder_le_of_le Filter.atTop hleak_nn
    refine Filter.limsup_le_of_le hcobdd ?_
    -- Choose η small enough that binaryEntropy p + p * (R₁' + 1) ≤ δ / 2 whenever 0 ≤ p < η
    have hcont0 : Filter.Tendsto binaryEntropy (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      have hcb : Continuous binaryEntropy := by
        have heq : binaryEntropy = fun p => negPLogP p + negPLogP (1 - p) := by
          funext p; unfold binaryEntropy negPLogP; split_ifs <;> linarith
        rw [heq]
        exact continuous_negPLogP.add (continuous_negPLogP.comp (continuous_const.sub continuous_id))
      have h1 := (hcb.continuousAt (x := 0)).tendsto
      have hbe0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP log2; simp
      rw [hbe0] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    rw [Metric.tendsto_nhdsWithin_nhds] at hcont0
    obtain ⟨η₁, hη₁_pos, hη₁_lt⟩ := hcont0 (δ / 4) (by linarith)
    let η := min η₁ (δ / (4 * (R₁' + 1)))
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend η hη_pos
    rw [Filter.eventually_atTop]
    refine ⟨max N₁ 1, fun n hn => ?_⟩
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hPe_nn : 0 ≤ (codes n).avgError W := (codes n).avgError_nonneg W
    have hPe_lt : (codes n).avgError W < η := by
      have hd := hN₁ n (le_trans (le_max_left _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hPe_nn] at hd
    -- Apply Theorem 1(b) to codes n directly
    obtain ⟨-, -, hleak, -, -⟩ := corner_structure_abd W hn_pos (codes n)
    rw [div_le_iff₀ hn_r]
    let M₁ := ceilMsgCount n R₁'
    have hM₁_pos : 0 < M₁ := ceilMsgCount_pos n hR₁'0
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁') :=
      Real.one_le_rpow one_le_two (mul_nonneg hn_r.le hR₁'0)
    have hM₁_ge : (2 : ℝ) ^ ((n : ℝ) * R₁') ≤ (M₁ : ℝ) := Nat.le_ceil _
    have hM₁_le : (M₁ : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₁') := by
      have hlt : (M₁ : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R₁') + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogM1_ge : (n : ℝ) * R₁' ≤ log2 (M₁ : ℝ) := by
      have hlog : log2 ((2 : ℝ) ^ ((n : ℝ) * R₁')) ≤ log2 (M₁ : ℝ) := by
        unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hM₁_ge) hlog2_pos.le
      have hlog_eq : log2 ((2 : ℝ) ^ ((n : ℝ) * R₁')) = (n : ℝ) * R₁' := by
        unfold log2
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        field_simp [hlog2_pos.ne']
      linarith
    have hlogM1_le : log2 (M₁ : ℝ) ≤ (n : ℝ) * R₁' + 1 := by
      have hlog : log2 (M₁ : ℝ) ≤ log2 (2 * (2 : ℝ) ^ ((n : ℝ) * R₁')) := by
        unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hM₁_pos) hM₁_le) hlog2_pos.le
      have hlog_eq : log2 (2 * (2 : ℝ) ^ ((n : ℝ) * R₁')) = (n : ℝ) * R₁' + 1 := by
        unfold log2
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        field_simp [hlog2_pos.ne']; ring
      linarith
    have hh2_le : binaryEntropy ((codes n).avgError W) < δ / 4 := by
      have hPe_dist : dist ((codes n).avgError W) 0 < η₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hPe_nn]
        exact hPe_lt.trans_le (min_le_left _ _)
      have h := hη₁_lt hPe_nn hPe_dist
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hPe_mul : (codes n).avgError W * log2 (M₁ : ℝ) ≤ (n : ℝ) * (δ / 4) := by
      have hPe_le2 : (codes n).avgError W ≤ δ / (4 * (R₁' + 1)) :=
        hPe_lt.le.trans (min_le_right _ _)
      have hlog_nn : 0 ≤ log2 (M₁ : ℝ) := by
        unfold log2
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁_pos)) hlog2_pos.le
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      calc (codes n).avgError W * log2 (M₁ : ℝ)
          ≤ (δ / (4 * (R₁' + 1))) * ((n : ℝ) * R₁' + 1) :=
            mul_le_mul hPe_le2 hlogM1_le hlog_nn (by positivity)
        _ ≤ (δ / (4 * (R₁' + 1))) * ((n : ℝ) * (R₁' + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity); nlinarith
        _ = (n : ℝ) * (δ / 4) := by field_simp [show R₁' + 1 ≠ 0 by linarith]
    have hcomb : (n : ℝ) * (C₁ W - log2 (M₁ : ℝ) / (n : ℝ) + fanoTerm n M₁ ((codes n).avgError W)) =
        (n : ℝ) * C₁ W - log2 (M₁ : ℝ) + binaryEntropy ((codes n).avgError W) +
          (codes n).avgError W * log2 (M₁ : ℝ) := by
      unfold fanoTerm; field_simp [hn_r.ne']; ring
    rw [hcomb] at hleak
    have hh2_le_n : binaryEntropy ((codes n).avgError W) ≤ (n : ℝ) * (δ / 4) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    nlinarith
  -- Conclude equality of sSup
  have hSne : { R₂ : ℝ | IsWeaklySecretlyAchievableAtCorner W R₂ }.Nonempty :=
    ⟨0, hsub2 0 le_rfl hC0⟩
  have hSbdd : BddAbove { R₂ : ℝ | IsWeaklySecretlyAchievableAtCorner W R₂ } :=
    ⟨(marginalSnd W).capacity, fun r hr => (bcCapacityRegion_subset_box W (hsub1 r hr)).2.2⟩
  apply le_antisymm
  · exact csSup_le_csSup hCbdd hSne fun r hr => ⟨hr.1, hsub1 r hr⟩
  · exact csSup_le_csSup hSbdd hCne fun r hr => hsub2 r hr.1 hr.2

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
