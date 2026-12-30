import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddSys

/-! # Telescoping over the letters -/

open Real Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

section Regions

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The exponent `e` and the rate `r` are reached by one auxiliary, where the rate is
`I(V;X) - I(V;Y) = I(V;X|Y)`. -/
def RegC (p : X → ℝ) (W K : X → Y → ℝ) (e r : ℝ) : Prop := 0 ≤ e ∧ 0 ≤ r ∧
  ∃ (U : Type) (_ : Fintype U) (ρ : U → X → ℝ), (∀ u x, 0 ≤ ρ u x) ∧ (∀ x, ∑ u, ρ u x = p x) ∧
    e ≤ hanVal W K ρ ∧ info p ρ - info (out W p) (fun u => out W (ρ u)) ≤ r

/-- The exponent `e` and the rate `r` are reached by one auxiliary, where the rate is `I(V;X)`. -/
def RegX (p : X → ℝ) (W K : X → Y → ℝ) (e r : ℝ) : Prop := 0 ≤ e ∧ 0 ≤ r ∧
  ∃ (U : Type) (_ : Fintype U) (ρ : U → X → ℝ), (∀ u x, 0 ≤ ρ u x) ∧ (∀ x, ∑ u, ρ u x = p x) ∧
    e ≤ hanVal W K ρ ∧ info p ρ ≤ r

theorem hanVal_nonneg {O U : Type} [Fintype O] [Fintype U] {W K : X → O → ℝ} (hW : IsChan W)
    (hK : IsChan K) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x) : 0 ≤ hanVal W K ρ :=
  sum_nonneg fun u _ => otc_nonneg hK ⟨_, isCoupling_out (fun i o => (hW.pos i o).le) hW.sum (hρ u)⟩

theorem info_out_le {U : Type} [Fintype U] {W : X → Y → ℝ} (hW : IsChan W) {p : X → ℝ}
    (hp : ∀ x, 0 < p x) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x) :
    info (out W p) (fun u => out W (ρ u)) ≤ info p ρ := by
  refine sum_le_sum fun u _ => ?_
  have h1 (y : Y) : rl (out W (ρ u) y) (mass (out W (ρ u)) * out W p y) ≤
      ∑ x, rl (ρ u x * W x y) (mass (ρ u) * p x * W x y) := by
    rw [mass_out hW.sum, out, out, mul_sum]
    simp_rw [← mul_assoc]
    refine rl_sum_le univ _ _ (fun x _ => mul_nonneg (hρ u x) (hW.pos x y).le)
      (fun x _ => mul_nonneg (mul_nonneg (mass_nonneg (hρ u)) (hp x).le) (hW.pos x y).le)
      fun x _ h => ?_
    have h2 : mass (ρ u) = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
      (hW.pos x y).ne')).resolve_right (hp x).ne'
    rw [(sum_eq_zero_iff_of_nonneg fun x _ => hρ u x).mp h2 x (mem_univ x), zero_mul]
  refine (sum_le_sum fun y _ => h1 y).trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h3 (y : Y) : rl (ρ u x * W x y) (mass (ρ u) * p x * W x y) =
      W x y * rl (ρ u x) (mass (ρ u) * p x) := by
    rw [mul_comm (ρ u x), mul_comm (mass (ρ u) * p x), rl_smul (hW.pos x y).ne']
  simp_rw [h3]
  rw [← sum_mul, hW.sum, one_mul]

theorem info_nonneg {O U : Type} [Fintype O] [Fintype U] {q : O → ℝ} (hq : ∀ o, 0 < q o)
    (hq1 : ∑ o, q o = 1) {ν : U → O → ℝ} (hν : ∀ u o, 0 ≤ ν u o) : 0 ≤ info q ν := by
  refine sum_nonneg fun u _ => ?_
  have h := rl_sum_le univ (ν u) (fun o => mass (ν u) * q o) (fun o _ => hν u o)
    (fun o _ => mul_nonneg (mass_nonneg (hν u)) (hq o).le) fun o _ h => by
      have h2 : mass (ν u) = 0 := (mul_eq_zero.mp h).resolve_right (hq o).ne'
      exact (sum_eq_zero_iff_of_nonneg fun o _ => hν u o).mp h2 o (mem_univ o)
  rwa [← mul_sum, hq1, mul_one, show ∑ o, ν u o = mass (ν u) from rfl, rl_self] at h

end Regions

section SumReg

variable {J : Type} [DecidableEq J]

/-- `E` and `R` are the sums over `A` of pairs in the regions `Rg j`. -/
def SumReg (Rg : J → ℝ → ℝ → Prop) (A : Finset J) (E R : ℝ) : Prop :=
  ∃ e r : J → ℝ, (∀ j ∈ A, Rg j (e j) (r j)) ∧ E = ∑ j ∈ A, e j ∧ R = ∑ j ∈ A, r j

theorem SumReg.empty (Rg : J → ℝ → ℝ → Prop) : SumReg Rg ∅ 0 0 :=
  ⟨0, 0, by simp, by simp, by simp⟩

theorem SumReg.insert {Rg : J → ℝ → ℝ → Prop} {A : Finset J} {E R : ℝ} (h : SumReg Rg A E R)
    {j : J} (hj : j ∉ A) {e r : ℝ} (hr : Rg j e r) : SumReg Rg (insert j A) (E + e) (R + r) := by
  obtain ⟨e', r', h1, rfl, rfl⟩ := h
  have hne {i : J} (hi : i ∈ A) : i ≠ j := fun h => hj (h ▸ hi)
  refine ⟨update e' j e, update r' j r, fun i hi => ?_, ?_, ?_⟩
  · rcases mem_insert.mp hi with rfl | hi
    · simpa using hr
    · rw [update_of_ne (hne hi), update_of_ne (hne hi)]; exact h1 i hi
  all_goals
    rw [sum_insert hj, update_self, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [update_of_ne (hne hi)]

end SumReg

variable {J : Type} [Fintype J] [DecidableEq J] {X Y M : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype M] {B : J → Type} [∀ j, Fintype (B j)] (𝒮 : Sys J X Y B)

namespace Sys

/-- The divergence in a state. -/
def Dv (enc : (J → X) → M → ℝ) (c : Bool) (A C : Finset J) : ℝ :=
  klw enc (𝒮.st c false A C) (𝒮.st c true A C)

/-- Minus the null entropy in a state. -/
def Nv (enc : (J → X) → M → ℝ) (c : Bool) (A C : Finset J) : ℝ := nh enc (𝒮.st c false A C)

/-- Minus the entropy of the input. -/
def RX (j : J) : ℝ := ∑ x, rl (𝒮.p j x) 1
/-- Minus the entropy of the observation. -/
def RY (j : J) : ℝ := ∑ y, rl (out (𝒮.W j) (𝒮.p j) y) 1
/-- Minus the entropy of the independent receiver. -/
def RT (j : J) : ℝ := ∑ t, rl (𝒮.pT j t) 1
/-- Minus the entropy of the degraded observation. -/
def RZ (j : J) : ℝ := ∑ z, rl (degLaw (𝒮.p j) (𝒮.W j) (𝒮.S j) z) 1

variable {𝒮} {enc : (J → X) → M → ℝ} {c : Bool} {A C : Finset J} {j : J}

theorem Dv_base : 𝒮.Dv enc c (if c then 𝒮.Ws else ∅) ∅ = 0 := by
  have h : 𝒮.st c false (if c then 𝒮.Ws else ∅) ∅ = 𝒮.st c true (if c then 𝒮.Ws else ∅) ∅ := by
    funext i
    cases c
    · simp [st]
    · by_cases h : i ∈ 𝒮.Ws <;> simp [st, h]
  rw [Dv, h, klw_self]

/-- Show the observation of a letter instead of its input. -/
theorem Dv_insert_Y (he : IsEnc enc) (hc : ¬(c = true ∧ j ∈ 𝒮.Ws)) (hj : j ∉ A) (hjC : j ∉ C)
    (hC : C ⊆ 𝒮.Os) : 𝒮.Dv enc c (insert j A) C ≤ 𝒮.Dv enc c A C +
      hanVal (𝒮.W j) (𝒮.K j) (rho enc (𝒮.st c false A C) 𝒮.p j) := by
  have h := klw_XY (good (c := c) (q := false) (A := A) he hC) (good (q := true) he hC)
    (st_ac hC) (st_X hc hj hjC) (st_X hc hj hjC) (𝒮.hW j) (𝒮.hK j)
  have h0 := update_st_Y (q := false) (A := A) (C := C) hc
  have h1 := update_st_Y (q := true) (A := A) (C := C) hc
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  rwa [h0, h1] at h

theorem Nv_insert_Y (he : IsEnc enc) (hc : ¬(c = true ∧ j ∈ 𝒮.Ws)) (hj : j ∉ A) (hjC : j ∉ C)
    (hC : C ⊆ 𝒮.Os) :
    info (𝒮.p j) (rho enc (𝒮.st c false A C) 𝒮.p j) - info (out (𝒮.W j) (𝒮.p j))
      (fun u => out (𝒮.W j) (rho enc (𝒮.st c false A C) 𝒮.p j u)) =
      𝒮.Nv enc c A C - 𝒮.Nv enc c (insert j A) C - 𝒮.RX j + 𝒮.RY j := by
  have h := info_sub_info (good (c := c) (q := false) (A := A) he hC) (st_X hc hj hjC) (𝒮.hW j)
  have h0 := update_st_Y (q := false) (A := A) (C := C) hc
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  rwa [h0] at h

theorem regC_rho (he : IsEnc enc) (hC : C ⊆ 𝒮.Os) (j : J) :
    RegC (𝒮.p j) (𝒮.W j) (𝒮.K j)
      (hanVal (𝒮.W j) (𝒮.K j) (rho enc (𝒮.st c false A C) 𝒮.p j))
      (info (𝒮.p j) (rho enc (𝒮.st c false A C) 𝒮.p j) - info (out (𝒮.W j) (𝒮.p j))
        (fun u => out (𝒮.W j) (rho enc (𝒮.st c false A C) 𝒮.p j u))) :=
  ⟨hanVal_nonneg (𝒮.hW j) (𝒮.hK j) ((good he hC).rho_nonneg j),
    sub_nonneg.mpr (info_out_le (𝒮.hW j) (𝒮.p_pos j) ((good he hC).rho_nonneg j)),
    _, inferInstance, _, (good he hC).rho_nonneg j, (good he hC).sum_rho j, le_rfl, le_rfl⟩

/-- The letters with a weaker alternative. -/
theorem stageW (he : IsEnc enc) (A : Finset J) (hA : A ⊆ 𝒮.Ws) : ∃ E R,
    SumReg (fun j => RegC (𝒮.p j) (𝒮.W j) (𝒮.K j)) A E R ∧ 𝒮.Dv enc false A ∅ ≤ E ∧
      R = ∑ j ∈ A, (𝒮.RY j - 𝒮.RX j) + 𝒮.Nv enc false ∅ ∅ - 𝒮.Nv enc false A ∅ := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, 0, .empty _, (Dv_base (c := false)).le, by simp⟩
  | insert j A hj ih =>
    obtain ⟨E, R, h1, h2, h3⟩ := ih ((subset_insert _ _).trans hA)
    have hc : ¬(false = true ∧ j ∈ 𝒮.Ws) := by simp
    refine ⟨_, _, h1.insert hj (regC_rho (c := false) (A := A) he (empty_subset _) j), ?_, ?_⟩
    · have := Dv_insert_Y he hc hj (notMem_empty j) (empty_subset _); linarith
    · rw [Nv_insert_Y he hc hj (notMem_empty j) (empty_subset _), sum_insert hj, h3]; ring

variable [DecidableEq M]

/-- The letters with a stronger alternative, for the fine and the coarse auxiliaries at once. -/
theorem stageS (he : IsEnc enc) (A : Finset J) (hA : Disjoint A 𝒮.Ws) : ∃ E R,
    SumReg (fun j => RegC (𝒮.p j) (𝒮.W j) (𝒮.K j)) A E R ∧
      𝒮.Dv enc false (𝒮.Ws ∪ A) ∅ - 𝒮.Dv enc false 𝒮.Ws ∅ ≤ E ∧
      𝒮.Dv enc true (𝒮.Ws ∪ A) ∅ ≤ E ∧
      R = ∑ j ∈ A, (𝒮.RY j - 𝒮.RX j) + 𝒮.Nv enc false 𝒮.Ws ∅ -
        𝒮.Nv enc false (𝒮.Ws ∪ A) ∅ := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, 0, .empty _, by simp, by simpa using (Dv_base (𝒮 := 𝒮) (enc := enc) (c := true)).le, by simp⟩
  | insert j A hj ih =>
    rw [disjoint_insert_left] at hA
    obtain ⟨E, R, h1, h2, h2', h3⟩ := ih hA.2
    have hj' : j ∉ 𝒮.Ws ∪ A := by simp [hj, hA.1]
    have hc (c : Bool) : ¬(c = true ∧ j ∈ 𝒮.Ws) := fun h => hA.1 h.2
    refine ⟨_, _, h1.insert hj (regC_rho (c := false) (A := 𝒮.Ws ∪ A) he (empty_subset _) j),
      ?_, ?_, ?_⟩
    · have := Dv_insert_Y he (hc false) hj' (notMem_empty j) (empty_subset _)
      rw [union_insert]; linarith
    · have h4 := Dv_insert_Y he (hc true) hj' (notMem_empty j) (empty_subset _)
      have h5 := hanVal_degraded (good he (empty_subset _)) (degraded_coarse (C := ∅)
        (subset_union_left (s₁ := 𝒮.Ws) (s₂ := A)) j) (𝒮.hW j) (𝒮.hK j) (enc := enc) (p := 𝒮.p)
      rw [union_insert]; linarith
    · rw [Nv_insert_Y he (hc false) hj' (notMem_empty j) (empty_subset _), sum_insert hj, h3,
        union_insert]; ring

/-- First hop of a letter with an independent receiver. -/
theorem Dv_insert_T (he : IsEnc enc) (hjO : j ∈ 𝒮.Os) (hj : j ∉ A) (hjC : j ∉ C)
    (hC : C ⊆ 𝒮.Os) : 𝒮.Dv enc c A (insert j C) ≤ 𝒮.Dv enc c A C +
      hanVal (fun _ => 𝒮.pT j) (𝒮.K₁ j) (rho enc (𝒮.st c false A C) 𝒮.p j) := by
  have hc : ¬(c = true ∧ j ∈ 𝒮.Ws) := fun h => disjoint_left.mp 𝒮.disj h.2 hjO
  have h := klw_XB (good (c := c) (q := false) (A := A) he hC) (good (q := true) he hC)
    (st_ac hC) (st_X hc hj hjC) (st_X hc hj hjC) (pT_chan hjO) (𝒮.ho j hjO).chan₁
  have h0 := update_st_T (q := false) (A := A) (C := C) hc hj
  have h1 := update_st_T (q := true) (A := A) (C := C) hc hj
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  rwa [h0, h1] at h

theorem Nv_insert_T (he : IsEnc enc) (hjO : j ∈ 𝒮.Os) (hj : j ∉ A) (hjC : j ∉ C)
    (hC : C ⊆ 𝒮.Os) : info (𝒮.p j) (rho enc (𝒮.st c false A C) 𝒮.p j) =
      𝒮.Nv enc c A C - 𝒮.Nv enc c A (insert j C) - 𝒮.RX j + 𝒮.RT j := by
  have hc : ¬(c = true ∧ j ∈ 𝒮.Ws) := fun h => disjoint_left.mp 𝒮.disj h.2 hjO
  have h := info_B (good (c := c) (q := false) (A := A) he hC) (st_X hc hj hjC)
    (𝒮.ho j hjO).pos (𝒮.ho j hjO).sum
  have h0 := update_st_T (q := false) (A := A) (C := C) hc hj
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  rwa [h0] at h

/-- Second hop of a letter with an independent receiver. -/
theorem Dv_second (he : IsEnc enc) (hjO : j ∈ 𝒮.Os) (hj : j ∉ A) :
    𝒮.Dv enc c (insert j A) 𝒮.Os ≤ 𝒮.Dv enc c A 𝒮.Os +
      hopVal (𝒮.W j) (𝒮.K₂ j) (𝒮.pT j) (rho enc (𝒮.st c false A 𝒮.Os) 𝒮.p j) := by
  have hc : ¬(c = true ∧ j ∈ 𝒮.Ws) := fun h => disjoint_left.mp 𝒮.disj h.2 hjO
  have hr := 𝒮.ho j hjO
  have h := klw_BY (good (c := c) (q := false) (A := A) he Subset.rfl) (good (q := true) he Subset.rfl)
    (st_ac Subset.rfl) hr.pos hr.sum hr.chan₁
    (by simpa using st_T (q := false) hc hj hjO) (by simpa using st_T (q := true) hc hj hjO)
    (𝒮.hW j) hr.chan₂
  have h0 := update_st_Y (q := false) (A := A) (C := 𝒮.Os) hc
  have h1 := update_st_Y (q := true) (A := A) (C := 𝒮.Os) hc
  have hK : (fun x y => ∑ t, 𝒮.K₁ j x t * 𝒮.K₂ j t y) = 𝒮.K j :=
    funext fun x => funext fun y => (hr.eq x y).symm
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  rwa [hK, h0, h1] at h

theorem nent_second (he : IsEnc enc) (hjO : j ∈ 𝒮.Os) (hj : j ∉ A) :
    ∑ u, nent (out (𝒮.W j) (rho enc (𝒮.st c false A 𝒮.Os) 𝒮.p j u)) =
      𝒮.Nv enc c (insert j A) 𝒮.Os - 𝒮.Nv enc c A 𝒮.Os + 𝒮.RT j := by
  have hc : ¬(c = true ∧ j ∈ 𝒮.Ws) := fun h => disjoint_left.mp 𝒮.disj h.2 hjO
  have hr := 𝒮.ho j hjO
  have h := sum_nent_out (good (c := c) (q := false) (A := A) he Subset.rfl) hr.pos hr.sum
    (by simpa using st_T (q := false) hc hj hjO) (𝒮.hW j)
  have h0 := update_st_Y (q := false) (A := A) (C := 𝒮.Os) hc
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  rwa [h0] at h

/-- The letters with an independent receiver: both hops, for the fine and the coarse
auxiliaries. In the coarse case the change of the output entropy is included. -/
theorem stageO (he : IsEnc enc) (C : Finset J) (hC : C ⊆ 𝒮.Os) : ∃ E R,
    SumReg (fun j => RegX (𝒮.p j) (𝒮.W j) (𝒮.K j)) C E R ∧
      𝒮.Dv enc false (univ \ 𝒮.Os) C - 𝒮.Dv enc false (univ \ 𝒮.Os) ∅ +
        (𝒮.Dv enc false univ 𝒮.Os - 𝒮.Dv enc false (univ \ C) 𝒮.Os) ≤ E ∧
      𝒮.Dv enc true (univ \ 𝒮.Os) C - 𝒮.Dv enc true (univ \ 𝒮.Os) ∅ +
        (𝒮.Dv enc true univ 𝒮.Os - 𝒮.Dv enc true (univ \ C) 𝒮.Os) -
        (𝒮.Nv enc true univ 𝒮.Os - 𝒮.Nv enc true (univ \ C) 𝒮.Os) +
        (𝒮.Nv enc false univ 𝒮.Os - 𝒮.Nv enc false (univ \ C) 𝒮.Os) ≤ E ∧
      R = ∑ j ∈ C, (𝒮.RT j - 𝒮.RX j) + 𝒮.Nv enc false (univ \ 𝒮.Os) ∅ -
        𝒮.Nv enc false (univ \ 𝒮.Os) C := by
  induction C using Finset.induction_on with
  | empty => exact ⟨0, 0, .empty _, by simp, by simp, by simp⟩
  | insert j C hj ih =>
    have hCO := (subset_insert _ _).trans hC
    have hjO : j ∈ 𝒮.Os := hC (mem_insert_self _ _)
    obtain ⟨E, R, h1, h2, h2', h3⟩ := ih hCO
    have hjN : j ∉ univ \ 𝒮.Os := by simp [hjO]
    have hjV : j ∉ univ \ insert j C := by simp
    have hV : insert j (univ \ insert j C) = univ \ C := by
      ext i; simp only [mem_insert, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (rfl | h); exacts [hj, fun h' => h (Or.inr h')]
      · intro h
        by_cases hi : i = j
        exacts [Or.inl hi, Or.inr fun h' => h'.elim hi h]
    have hr := 𝒮.ho j hjO
    let ρ (c : Bool) := rho enc (𝒮.st c false (univ \ 𝒮.Os) C) 𝒮.p j
    let σ (c : Bool) := rho enc (𝒮.st c false (univ \ insert j C) 𝒮.Os) 𝒮.p j
    have hg (c : Bool) : Good enc 𝒮.p (𝒮.st c false (univ \ 𝒮.Os) C) := good he hCO
    have hg' (c : Bool) : Good enc 𝒮.p (𝒮.st c false (univ \ insert j C) 𝒮.Os) :=
      good he Subset.rfl
    have hWN : 𝒮.Ws ⊆ univ \ 𝒮.Os := fun i hi => by
      simp [disjoint_left.mp 𝒮.disj hi]
    have hWV : 𝒮.Ws ⊆ univ \ insert j C := fun i hi => by
      simp only [mem_sdiff, mem_univ, true_and]
      exact fun h => disjoint_left.mp 𝒮.disj hi (hC h)
    -- the class condition
    have hle : hanVal (fun _ => 𝒮.pT j) (𝒮.K₁ j) (ρ false) +
        hopVal (𝒮.W j) (𝒮.K₂ j) (𝒮.pT j) (ρ false) ≤ hanVal (𝒮.W j) (𝒮.K j) (ρ false) := by
      simp only [hanVal, hopVal, ← sum_add_distrib, out_const]
      exact sum_le_sum fun u _ => hr.le _ ((hg false).rho_nonneg j u)
    have hUV := hopVal_degraded (hg false) (degraded_hop hCO j) (𝒮.hW j) hr.chan₂ hr.pos hr.sum
    have hco := hanVal_degraded (hg false) (degraded_coarse (C := C) hWN j) (pT_chan hjO) hr.chan₁
    have hcV := hopVal_sub_degraded (hg' false) (degraded_coarse (C := 𝒮.Os) hWV j) (𝒮.hW j)
      hr.chan₂ hr.pos hr.sum
    rw [nent_second he hjO hjV, nent_second he hjO hjV, hV] at hcV
    have a1 := Dv_insert_T (c := false) he hjO hjN hj hCO
    have a2 := Dv_insert_T (c := true) he hjO hjN hj hCO
    have b1 := Dv_second (c := false) he hjO hjV
    have b2 := Dv_second (c := true) he hjO hjV
    rw [hV] at b1 b2
    refine ⟨_, _, h1.insert hj (⟨hanVal_nonneg (𝒮.hW j) (𝒮.hK j) ((hg false).rho_nonneg j),
      info_nonneg (𝒮.p_pos j) (𝒮.p_sum j) ((hg false).rho_nonneg j),
      _, inferInstance, _, (hg false).rho_nonneg j,
      (hg false).sum_rho j, le_rfl, le_rfl⟩ : RegX (𝒮.p j) (𝒮.W j) (𝒮.K j)
        (hanVal (𝒮.W j) (𝒮.K j) (ρ false)) (info (𝒮.p j) (ρ false))), ?_, ?_, ?_⟩
    · simp only [ρ] at *; linarith
    · simp only [ρ] at *; linarith
    · rw [Nv_insert_T he hjO hjN hj hCO, sum_insert hj, h3]; ring

end Sys

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
