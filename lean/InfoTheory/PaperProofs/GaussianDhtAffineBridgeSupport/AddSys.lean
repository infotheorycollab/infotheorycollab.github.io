import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddMove

/-! # Letters of three kinds and the states of the telescoping argument -/

open Real Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The law of the degraded observation. -/
def degLaw {X Y B : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (W : X → Y → ℝ) (S : Y → B → ℝ)
    (z : B) : ℝ := out S (out W p) z

/-- The alternative channel `K` is the null channel `W` followed by the channel `S` and by the
posterior of `S` under the null output law: `K = W S S*`. -/
structure IsDegrading {X Y B : Type} [Fintype X] [Fintype Y] [Fintype B] (p : X → ℝ)
    (W K : X → Y → ℝ) (S : Y → B → ℝ) : Prop where
  nonneg : ∀ y z, 0 ≤ S y z
  sum : ∀ y, ∑ z, S y z = 1
  pos : ∀ z, 0 < degLaw p W S z
  eq : ∀ x y, K x y = ∑ z, (∑ y', W x y' * S y' z) * (out W p y * S y z / degLaw p W S z)

/-- An independent receiver: `pT` is its null law, and the alternative channel is `K₁` followed by
`K₂`. For every input the two projection costs add up to at most the direct one. -/
structure IsReceiver {X Y B : Type} [Fintype X] [Fintype Y] [Fintype B]
    (W K : X → Y → ℝ) (pT : B → ℝ) (K₁ : X → B → ℝ) (K₂ : B → Y → ℝ) : Prop where
  pos : ∀ t, 0 < pT t
  sum : ∑ t, pT t = 1
  chan₁ : IsChan K₁
  chan₂ : IsChan K₂
  eq : ∀ x y, K x y = ∑ t, K₁ x t * K₂ t y
  le : ∀ μ : X → ℝ, (∀ x, 0 ≤ μ x) →
    otc K₁ μ (fun t => mass μ * pT t) + otc K₂ (fun t => mass μ * pT t) (out W μ) ≤
      otc K μ (out W μ)

/-- A finite family of independent letters; those in `Ws` have a weaker alternative and those in
`Os` an independent receiver. -/
structure Sys (J X Y : Type) [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] (B : J → Type)
    [∀ j, Fintype (B j)] where
  p : J → X → ℝ
  W : J → X → Y → ℝ
  K : J → X → Y → ℝ
  Ws : Finset J
  Os : Finset J
  S : ∀ j, Y → B j → ℝ
  pT : ∀ j, B j → ℝ
  K₁ : ∀ j, X → B j → ℝ
  K₂ : ∀ j, B j → Y → ℝ
  p_pos : ∀ j x, 0 < p j x
  p_sum : ∀ j, ∑ x, p j x = 1
  hW : ∀ j, IsChan (W j)
  hK : ∀ j, IsChan (K j)
  disj : Disjoint Ws Os
  hw : ∀ j ∈ Ws, IsDegrading (p j) (W j) (K j) (S j)
  ho : ∀ j ∈ Os, IsReceiver (W j) (K j) (pT j) (K₁ j) (K₂ j)

variable {J : Type} [Fintype J] [DecidableEq J] {X Y M : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype M] {B : J → Type} [∀ j, Fintype (B j)] (𝒮 : Sys J X Y B)

namespace Sys

/-- The channel to the degraded observation. -/
def WS (j : J) (x : X) (z : B j) : ℝ := ∑ y, 𝒮.W j x y * 𝒮.S j y z

theorem WS_chan {j : J} (hj : j ∈ 𝒮.Ws) : IsChan (𝒮.WS j) where
  pos x z := by
    have h := 𝒮.hw j hj
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (h.pos z).ne'
    have h1 : 0 < 𝒮.S j y z := (h.nonneg y z).lt_of_ne fun h' => hy (by rw [← h', mul_zero])
    exact sum_pos' (fun y _ => mul_nonneg ((𝒮.hW j).pos x y).le (h.nonneg y z))
      ⟨y, mem_univ y, mul_pos ((𝒮.hW j).pos x y) h1⟩
  sum x := by
    simp only [WS]
    rw [sum_comm]
    simp_rw [← mul_sum, (𝒮.hw j hj).sum, mul_one, (𝒮.hW j).sum]

/-- The tables of a state. The letters in `A` show their observation, those in `C` their
independent receiver and the others their input; `q` selects the alternative. If `c` holds, the
letters in `Ws` show the degraded observation, with the null law under both hypotheses. -/
def st (c q : Bool) (A C : Finset J) (j : J) : X → X ⊕ Y ⊕ B j → ℝ :=
  if c = true ∧ j ∈ 𝒮.Ws then tB (𝒮.p j) (𝒮.WS j)
  else if j ∈ A then tY (𝒮.p j) (if q then 𝒮.K j else 𝒮.W j)
  else if j ∈ C then tB (𝒮.p j) (if q then 𝒮.K₁ j else fun _ => 𝒮.pT j)
  else tX (𝒮.p j)

variable {𝒮} {c q : Bool} {A C : Finset J} {j : J}

theorem st_W (hc : c = true) (hj : j ∈ 𝒮.Ws) : 𝒮.st c q A C j = tB (𝒮.p j) (𝒮.WS j) := by
  simp [st, hc, hj]

theorem st_Y (hc : ¬(c = true ∧ j ∈ 𝒮.Ws)) (hj : j ∈ A) :
    𝒮.st c q A C j = tY (𝒮.p j) (if q then 𝒮.K j else 𝒮.W j) := by
  rw [st, if_neg hc, if_pos hj]

theorem st_T (hc : ¬(c = true ∧ j ∈ 𝒮.Ws)) (hj : j ∉ A) (hC : j ∈ C) :
    𝒮.st c q A C j = tB (𝒮.p j) (if q then 𝒮.K₁ j else fun _ => 𝒮.pT j) := by
  rw [st, if_neg hc, if_neg hj, if_pos hC]

theorem st_X (hc : ¬(c = true ∧ j ∈ 𝒮.Ws)) (hj : j ∉ A) (hC : j ∉ C) :
    𝒮.st c q A C j = tX (𝒮.p j) := by
  rw [st, if_neg hc, if_neg hj, if_neg hC]

theorem update_st_Y (hc : ¬(c = true ∧ j ∈ 𝒮.Ws)) :
    update (𝒮.st c q A C) j (tY (𝒮.p j) (if q then 𝒮.K j else 𝒮.W j)) =
      𝒮.st c q (insert j A) C := by
  funext i
  rcases eq_or_ne i j with rfl | h
  · rw [update_self, st_Y hc (mem_insert_self _ _)]
  · rw [update_of_ne h]; simp [st, h]

theorem update_st_T (hc : ¬(c = true ∧ j ∈ 𝒮.Ws)) (hj : j ∉ A) :
    update (𝒮.st c q A C) j (tB (𝒮.p j) (if q then 𝒮.K₁ j else fun _ => 𝒮.pT j)) =
      𝒮.st c q A (insert j C) := by
  funext i
  rcases eq_or_ne i j with rfl | h
  · rw [update_self, st_T hc hj (mem_insert_self _ _)]
  · rw [update_of_ne h]; simp [st, h]

theorem pT_chan (hj : j ∈ 𝒮.Os) : IsChan fun _ : X => 𝒮.pT j :=
  ⟨fun _ => (𝒮.ho j hj).pos, fun _ => (𝒮.ho j hj).sum⟩

/-- Encoders: nonnegative with unit mass. -/
structure IsEnc (enc : (J → X) → M → ℝ) : Prop where
  nonneg : ∀ x m, 0 ≤ enc x m
  sum : ∀ x, ∑ m, enc x m = 1

theorem good {enc : (J → X) → M → ℝ} (he : IsEnc enc) (hC : C ⊆ 𝒮.Os) :
    Good enc 𝒮.p (𝒮.st c q A C) where
  enc_nonneg := he.nonneg
  enc_sum := he.sum
  p_pos := 𝒮.p_pos
  p_sum := 𝒮.p_sum
  nonneg j := by
    unfold st
    split_ifs with h1 h2 h3 h4 h5
    exacts [tB_nonneg (𝒮.p_pos j) (𝒮.WS_chan h1.2).pos, tY_nonneg (𝒮.p_pos j) (𝒮.hK j).pos,
      tY_nonneg (𝒮.p_pos j) (𝒮.hW j).pos, tB_nonneg (𝒮.p_pos j) (𝒮.ho j (hC h4)).chan₁.pos,
      tB_nonneg (𝒮.p_pos j) (pT_chan (hC h4)).pos, tX_nonneg (𝒮.p_pos j)]
  sum j := by
    unfold st
    split_ifs with h1 h2 h3 h4 h5
    exacts [sum_tB _ (𝒮.WS_chan h1.2).sum, sum_tY _ (𝒮.hK j).sum, sum_tY _ (𝒮.hW j).sum,
      sum_tB _ (𝒮.ho j (hC h4)).chan₁.sum, sum_tB _ (pT_chan (hC h4)).sum, sum_tX _]

theorem st_ac (hC : C ⊆ 𝒮.Os) (j : J) (x : X) (s : X ⊕ Y ⊕ B j)
    (h : 𝒮.st c true A C j x s = 0) : 𝒮.st c false A C j x s = 0 := by
  simp only [st, Bool.false_eq_true, ↓reduceIte] at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · exact h
  · exact tY_ac (𝒮.p_pos j) _ (𝒮.hK j).pos x s h
  · exact tB_ac (𝒮.p_pos j) _ (𝒮.ho j (hC h3)).chan₁.pos x s h
  · exact h

/-! ### Degrading channels between states -/

open Classical in
/-- Pass a shown observation through `S`. -/
def dY {B : Type} (S : Y → B → ℝ) : X ⊕ Y ⊕ B → X ⊕ Y ⊕ B → ℝ
  | .inr (.inl y), .inr (.inr b) => S y b
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl _), .inr (.inl _) => 0
  | .inl x, s => if .inl x = s then 1 else 0
  | .inr (.inr b), s => if .inr (.inr b) = s then 1 else 0

open Classical in
/-- Pass a shown input through `W`. -/
def dX {B : Type} (W : X → Y → ℝ) : X ⊕ Y ⊕ B → X ⊕ Y ⊕ B → ℝ
  | .inl x, .inr (.inl y) => W x y
  | .inl _, .inl _ => 0
  | .inl _, .inr (.inr _) => 0
  | .inr r, s => if .inr r = s then 1 else 0

open Classical in
/-- The identity channel. -/
def dI {B : Type} : X ⊕ Y ⊕ B → X ⊕ Y ⊕ B → ℝ := fun r s => if r = s then 1 else 0

open Classical in
/-- Pass a shown receiver through the channel `S'`. -/
def dB {B : Type} (S' : B → Y → ℝ) : X ⊕ Y ⊕ B → X ⊕ Y ⊕ B → ℝ
  | .inr (.inr b), .inr (.inl y) => S' b y
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr _), .inr (.inr _) => 0
  | .inl x, s => if .inl x = s then 1 else 0
  | .inr (.inl y), s => if .inr (.inl y) = s then 1 else 0

theorem dI_nonneg {B : Type} (r s : X ⊕ Y ⊕ B) : 0 ≤ dI r s := by
  unfold dI; split_ifs <;> norm_num

theorem dI_sum {B : Type} [Fintype B] (r : X ⊕ Y ⊕ B) : ∑ s, dI r s = 1 := by simp [dI]

theorem dY_nonneg {B : Type} {S : Y → B → ℝ} (hS : ∀ y b, 0 ≤ S y b) (r s : X ⊕ Y ⊕ B) :
    0 ≤ dY S r s := by
  rcases r with x | y | b <;> rcases s with x' | y' | b' <;> simp only [dY]
  all_goals first | exact hS _ _ | (split_ifs <;> norm_num) | norm_num

theorem dX_nonneg {B : Type} {W : X → Y → ℝ} (hW : ∀ x y, 0 ≤ W x y) (r s : X ⊕ Y ⊕ B) :
    0 ≤ dX W r s := by
  rcases r with x | y | b <;> rcases s with x' | y' | b' <;> simp only [dX]
  all_goals first | exact hW _ _ | (split_ifs <;> norm_num) | norm_num

theorem dY_sum {B : Type} [Fintype B] {S : Y → B → ℝ} (hS : ∀ y, ∑ b, S y b = 1)
    (r : X ⊕ Y ⊕ B) : ∑ s, dY S r s = 1 := by
  rcases r with x | y | b <;> simp [Fintype.sum_sum_type, dY, hS]

theorem dX_sum {B : Type} [Fintype B] {W : X → Y → ℝ} (hW : ∀ x, ∑ y, W x y = 1)
    (r : X ⊕ Y ⊕ B) : ∑ s, dX W r s = 1 := by
  rcases r with x | y | b <;> simp [Fintype.sum_sum_type, dX, hW]

theorem sum_dI {B : Type} [Fintype B] (f : X ⊕ Y ⊕ B → ℝ) (s : X ⊕ Y ⊕ B) :
    f s = ∑ r, f r * dI r s := by simp [dI]

theorem tY_dY {B : Type} [Fintype B] (p : X → ℝ) (W : X → Y → ℝ) (S : Y → B → ℝ) (x : X)
    (s : X ⊕ Y ⊕ B) : tB p (fun x z => ∑ y, W x y * S y z) x s = ∑ r, tY p W x r * dY S r s := by
  rcases s with x' | y | b <;> simp [Fintype.sum_sum_type, dY, tY, tB, mul_sum, mul_assoc]

theorem tX_dX {B : Type} [Fintype B] (p : X → ℝ) (W : X → Y → ℝ) (x : X)
    (s : X ⊕ Y ⊕ B) : tY p W x s = ∑ r, tX p x r * dX W r s := by
  rcases s with x' | y | b <;> simp [Fintype.sum_sum_type, dX, tY, tX]

theorem tB_dB {B : Type} [Fintype B] (p : X → ℝ) (T : X → B → ℝ) (S' : B → Y → ℝ) (x : X)
    (s : X ⊕ Y ⊕ B) : tY p (fun x y => ∑ b, T x b * S' b y) x s = ∑ r, tB p T x r * dB S' r s := by
  rcases s with x' | y | b <;> simp [Fintype.sum_sum_type, dB, tY, tB, mul_sum, mul_assoc]

variable (𝒮) in
/-- From the fine to the coarse auxiliary. -/
def dC (j : J) : X ⊕ Y ⊕ B j → X ⊕ Y ⊕ B j → ℝ := if j ∈ 𝒮.Ws then dY (𝒮.S j) else dI

theorem dC_nonneg (j : J) (r s : X ⊕ Y ⊕ B j) : 0 ≤ 𝒮.dC j r s := by
  unfold dC; split_ifs with h
  exacts [dY_nonneg (𝒮.hw j h).nonneg r s, dI_nonneg r s]

theorem dC_sum (j : J) (r : X ⊕ Y ⊕ B j) : ∑ s, 𝒮.dC j r s = 1 := by
  unfold dC; split_ifs with h
  exacts [dY_sum (𝒮.hw j h).sum r, dI_sum r]

theorem st_coarse (hA : 𝒮.Ws ⊆ A) (i : J) (x : X) (s : X ⊕ Y ⊕ B i) :
    𝒮.st true false A C i x s = ∑ r, 𝒮.st false false A C i x r * 𝒮.dC i r s := by
  by_cases h : i ∈ 𝒮.Ws
  · rw [st_W rfl h, st_Y (by simp) (hA h), dC, if_pos h]
    exact tY_dY _ _ _ x s
  · rw [dC, if_neg h, ← sum_dI]
    simp [st, h]

theorem degraded_coarse (hA : 𝒮.Ws ⊆ A) (j : J) :
    Degraded (𝒮.st false false A C) (𝒮.st true false A C) 𝒮.dC j :=
  ⟨dC_nonneg, dC_sum, fun i _ x s => st_coarse hA i x s⟩

variable (𝒮) in
/-- From the first-hop auxiliary to the second-hop one. -/
def dO (C : Finset J) (j : J) : X ⊕ Y ⊕ B j → X ⊕ Y ⊕ B j → ℝ :=
  if j ∈ 𝒮.Os ∧ j ∉ C then dX (𝒮.W j) else dI

theorem degraded_hop {c : Bool} (hC : C ⊆ 𝒮.Os) (j : J) :
    Degraded (𝒮.st c false (univ \ 𝒮.Os) C) (𝒮.st c false (univ \ insert j C) 𝒮.Os) (𝒮.dO C) j where
  nonneg i r s := by
    unfold dO; split_ifs with h
    exacts [dX_nonneg (fun x y => ((𝒮.hW i).pos x y).le) r s, dI_nonneg r s]
  sum i r := by
    unfold dO; split_ifs with h
    exacts [dX_sum (𝒮.hW i).sum r, dI_sum r]
  eq i hi x s := by
    by_cases hw : c = true ∧ i ∈ 𝒮.Ws
    · have h1 : i ∉ 𝒮.Os := disjoint_left.mp 𝒮.disj hw.2
      rw [dO, if_neg (fun h => h1 h.1), ← sum_dI, st_W hw.1 hw.2, st_W hw.1 hw.2]
    · by_cases h1 : i ∈ 𝒮.Os
      · by_cases h2 : i ∈ C
        · rw [dO, if_neg (fun h => h.2 h2), ← sum_dI, st_T hw (by simp [h2]) h1,
            st_T hw (by simp [h1]) h2]
        · rw [dO, if_pos ⟨h1, h2⟩, st_Y hw (by simp [h2, hi]), st_X hw (by simp [h1]) h2]
          exact tX_dX _ _ x s
      · have h2 : i ∉ C := fun h => h1 (hC h)
        rw [dO, if_neg (fun h => h1 h.1), ← sum_dI, st_Y hw (by simp [h2, hi]),
          st_Y hw (by simp [h1])]

end Sys

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
