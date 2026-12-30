import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.Toolkit

/-!
# Small Graphs and Exact Evaluations on the 12 Settled Cores (Theorem 1(b)–(c))

This module defines `W5`, `C5JoinK2`, and the six seven-vertex split-apex pentagon graphs
`Q9, Q10, Q11, Q12, Q13, Q14` on `Fin 6` / `Fin 7` (matching Table II and Appendix A of
`main.tex`), and proves unconditionally (zero cited inputs):

- Exact `χ_∞` and `ϑ(Gᶜ)` on all 12 settled cores:
  - `K_m` (`m ≥ 1`): `χ_∞(K_m) = ϑ(K_mᶜ) = m`
  - `C_5`: `χ_∞(C_5) = ϑ(C_5ᶜ) = √5`
  - `W_5`: `χ_∞(W_5) = ϑ(W_5ᶜ) = 1 + √5`
  - `C_5 ∨ K_2`: `χ_∞(C_5 ∨ K_2) = ϑ((C_5 ∨ K_2)ᶜ) = 2 + √5`
  - `Q_11, Q_13`: `χ_∞(Q) = ϑ(Qᶜ) = 1 + √5` via the 3D Lovász-umbrella projection in `ℝ^3`
- Non-existence of homomorphisms `W_5 →g Q` for all `Q ∈ {Q9, Q10, Q11, Q12, Q13, Q14}`
  (in particular `Q11, Q13`).
- Explicit homomorphisms `Q →g W_5` for all `Q ∈ {Q9..Q14}`.
- Theorem 1(c): any graph homomorphically equivalent to a settled core satisfies `χ_∞(G) = ϑ(Gᶜ)`.
-/

open scoped BigOperators InfoTheory.Known
open InfoTheory InfoTheory.Known
open InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-! ## Definitions of `W5`, `C5JoinK2`, and `Q9`–`Q14` -/

/-- Helper: adjacency of two vertices in `C_5` on `Fin 5`. -/
def c5AdjFin (i j : Fin 5) : Bool :=
  (i.val + 1) % 5 == j.val || (j.val + 1) % 5 == i.val

/-- The five-wheel `W_5` on `Fin 6` (rim `0..4`, apex `5`). -/
def W5 : SimpleGraph (Fin 6) where
  Adj u v :=
    if h : u.val < 5 ∧ v.val < 5 then
      c5AdjFin ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ = true
    else
      u ≠ v
  symm := ⟨by
    intro u v h
    by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5
    · simp only [hu, hv, and_self, dite_true, c5AdjFin, Bool.or_eq_true, beq_iff_eq] at h ⊢
      exact h.symm
    · simp only [hu, hv, and_false, dite_false] at h
      simp only [hv, hu, false_and, dite_false]
      exact h.symm
    · simp only [hu, hv, false_and, dite_false] at h
      simp only [hv, hu, and_false, dite_false]
      exact h.symm
    · simp only [hu, hv, and_self, dite_false] at h ⊢
      exact h.symm⟩
  loopless := ⟨by
    intro u
    by_cases hu : u.val < 5
    · simp only [hu, and_self, dite_true, c5AdjFin, Bool.or_eq_true, beq_iff_eq]
      omega
    · simp [hu]⟩

instance (u v : Fin 6) : Decidable (W5.Adj u v) := by
  unfold W5; dsimp only; split_ifs <;> infer_instance

instance : DecidableRel W5.Adj := fun u v => inferInstance

/-- `C_5 ∨ K_2` as a graph join on `ZMod 5 ⊕ Fin 2`. -/
def C5JoinK2 : SimpleGraph (ZMod 5 ⊕ Fin 2) :=
  graphJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 2))

/-- Generic split-apex pentagon graph `C_5 + x + y` (`x ≁ y`) on `Fin 7`:
vertices `0..4` form `C_5`, vertex `5` is `x` with cycle neighbors `Nx`,
vertex `6` is `y` with cycle neighbors `Ny`. -/
def splitApexGraph (Nx Ny : Fin 5 → Bool) : SimpleGraph (Fin 7) where
  Adj u v :=
    if hu : u.val < 5 then
      if hv : v.val < 5 then
        c5AdjFin ⟨u.val, hu⟩ ⟨v.val, hv⟩ = true
      else if v.val = 5 then
        Nx ⟨u.val, hu⟩ = true
      else
        Ny ⟨u.val, hu⟩ = true
    else if hv : v.val < 5 then
      if u.val = 5 then
        Nx ⟨v.val, hv⟩ = true
      else
        Ny ⟨v.val, hv⟩ = true
    else
      False
  symm := ⟨by
    intro u v h
    by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5
    · simp only [hu, hv, dite_true, c5AdjFin, Bool.or_eq_true, beq_iff_eq] at h ⊢
      exact h.symm
    · simp only [hu, hv, dite_true, dite_false] at h ⊢
      exact h
    · simp only [hu, hv, dite_true, dite_false] at h ⊢
      exact h
    · simp only [hu, hv, dite_false] at h⟩
  loopless := ⟨by
    intro u
    by_cases hu : u.val < 5
    · simp only [hu, dite_true, c5AdjFin, Bool.or_eq_true, beq_iff_eq]
      omega
    · simp [hu]⟩

instance (Nx Ny : Fin 5 → Bool) (u v : Fin 7) : Decidable ((splitApexGraph Nx Ny).Adj u v) := by
  unfold splitApexGraph; dsimp only; split_ifs <;> infer_instance

instance (Nx Ny : Fin 5 → Bool) : DecidableRel (splitApexGraph Nx Ny).Adj :=
  fun u v => inferInstance

instance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (p q : V ⊕ W) :
    Decidable ((graphJoin G H).Adj p q) := by
  cases p <;> cases q <;> unfold graphJoin <;> dsimp only <;> infer_instance

instance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (graphJoin G H).Adj :=
  fun p q => inferInstance

/-- The six seven-vertex split-apex pentagon cores from Table II. -/
def Q9 : SimpleGraph (Fin 7) :=
  splitApexGraph (fun i => i == 4 || i == 0 || i == 1) (fun i => i == 1 || i == 2 || i == 3)

def Q10 : SimpleGraph (Fin 7) :=
  splitApexGraph (fun i => i == 0 || i == 2 || i == 3 || i == 4) (fun i => i == 1 || i == 2 || i == 3)

def Q11 : SimpleGraph (Fin 7) :=
  splitApexGraph (fun i => i == 0 || i == 2 || i == 3 || i == 4) (fun i => i == 0 || i == 1 || i == 2)

def Q12 : SimpleGraph (Fin 7) :=
  splitApexGraph (fun i => i == 0 || i == 2 || i == 3 || i == 4) (fun i => i == 1 || i == 3 || i == 4)

def Q13 : SimpleGraph (Fin 7) :=
  splitApexGraph (fun i => i == 0 || i == 2 || i == 3 || i == 4) (fun i => i == 0 || i == 1 || i == 2 || i == 4)

def Q14 : SimpleGraph (Fin 7) :=
  splitApexGraph (fun i => i == 0 || i == 2 || i == 3 || i == 4) (fun i => i == 0 || i == 1 || i == 3 || i == 4)

instance (u v : Fin 7) : Decidable (Q9.Adj u v) := inferInstanceAs (Decidable ((splitApexGraph _ _).Adj u v))
instance (u v : Fin 7) : Decidable (Q10.Adj u v) := inferInstanceAs (Decidable ((splitApexGraph _ _).Adj u v))
instance (u v : Fin 7) : Decidable (Q11.Adj u v) := inferInstanceAs (Decidable ((splitApexGraph _ _).Adj u v))
instance (u v : Fin 7) : Decidable (Q12.Adj u v) := inferInstanceAs (Decidable ((splitApexGraph _ _).Adj u v))
instance (u v : Fin 7) : Decidable (Q13.Adj u v) := inferInstanceAs (Decidable ((splitApexGraph _ _).Adj u v))
instance (u v : Fin 7) : Decidable (Q14.Adj u v) := inferInstanceAs (Decidable ((splitApexGraph _ _).Adj u v))
instance : DecidableRel Q9.Adj := fun u v => inferInstance
instance : DecidableRel Q10.Adj := fun u v => inferInstance
instance : DecidableRel Q11.Adj := fun u v => inferInstance
instance : DecidableRel Q12.Adj := fun u v => inferInstance
instance : DecidableRel Q13.Adj := fun u v => inferInstance
instance : DecidableRel Q14.Adj := fun u v => inferInstance

/-- Explicit homomorphism `f : Q →g W5` sending `c_i ↦ i` and `x, y ↦ 5` (apex). -/
def homSplitApexToW5 (Nx Ny : Fin 5 → Bool) : splitApexGraph Nx Ny →g W5 where
  toFun u := if h : u.val < 5 then ⟨u.val, by omega⟩ else 5
  map_rel' := by
    intro u v hadj
    by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5
    · simp only [splitApexGraph, hu, hv, dite_true] at hadj
      simp only [W5, hu, hv, dite_true, and_self]
      exact hadj
    · simp only [hu, hv, dite_true, dite_false]
      simp only [W5, hu, show ¬ (5 : Fin 6).val < 5 by decide, and_false, dite_false]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · simp only [hu, hv, dite_true, dite_false]
      simp only [W5, hv, show ¬ (5 : Fin 6).val < 5 by decide, false_and, dite_false]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · simp only [splitApexGraph, hu, hv, dite_false] at hadj

/-- Isomorphism `W5 ≃g graphJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 1))`. -/
def W5IsoJoin : W5 ≃g graphJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 1)) where
  toFun u := if h : u.val < 5 then Sum.inl (u.val : ZMod 5) else Sum.inr 0
  invFun p := match p with
    | Sum.inl i => ⟨i.val, by have := ZMod.val_lt i; omega⟩
    | Sum.inr _ => 5
  left_inv := by
    intro u
    fin_cases u <;> rfl
  right_inv := by
    intro p
    rcases p with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-! ## Non-existence of homomorphisms `W_5 →g Q` (Theorem 1(b)) -/

/-- General max-degree / clique-free obstruction: if `ω(Q) ≤ 3` (no `K_4`) and every vertex of `Q`
has degree at most `4`, then `IsEmpty (W5 →g Q)`. -/
theorem isEmpty_hom_W5_of_deg_le_four_and_no_K4 {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (hdeg : ∀ v : V, (Finset.univ.filter fun w => Q.Adj v w).card ≤ 4)
    (hK4 : ∀ a b c d : V,
      Q.Adj a b → Q.Adj a c → Q.Adj a d → Q.Adj b c → Q.Adj b d → Q.Adj c d → False) :
    IsEmpty (W5 →g Q) := by
  refine ⟨fun g => ?_⟩
  -- `g` must be injective on the 5-cycle rim `{0,1,2,3,4}`:
  have hinj : ∀ i j : Fin 5, g ⟨i.val, by omega⟩ = g ⟨j.val, by omega⟩ → i = j := by
    intro i j hij
    by_contra hne
    -- Either `i` and `j` are adjacent in `W5` (impossible since `g` preserves edges and `Q` is loopless),
    -- or they are non-adjacent in `C5`, in which case there is an edge `{k, l}` in `C5` adjacent to both
    -- `i` and `j`? Wait: in `C5`, two non-adjacent vertices `i, j` have a common path of length 3:
    -- `i ~ k ~ l ~ j` where `i ~ k`, `k ~ l`, `l ~ j`! If `g(i) = g(j)`, then `{g(i), g(k), g(l), g(5)}`
    -- is a `K_4` in `Q`!
    have hcase : ∀ a b : Fin 5, a ≠ b → c5AdjFin a b = true ∨
        ∃ k l : Fin 5, c5AdjFin a k = true ∧ c5AdjFin k l = true ∧ c5AdjFin l b = true := by
      decide
    rcases hcase i j hne with hadj | ⟨k, l, hik, hkl, hlj⟩
    · have hW : W5.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
        simp [W5, i.isLt, j.isLt, hadj]
      have hQ := g.map_adj hW
      rw [hij] at hQ
      exact Q.irrefl hQ
    · have hW1 : W5.Adj ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ := by
        simp [W5, i.isLt, k.isLt, hik]
      have hW2 : W5.Adj ⟨k.val, by omega⟩ ⟨l.val, by omega⟩ := by
        simp [W5, k.isLt, l.isLt, hkl]
      have hW3 : W5.Adj ⟨l.val, by omega⟩ ⟨j.val, by omega⟩ := by
        simp [W5, l.isLt, j.isLt, hlj]
      have hW4 : W5.Adj ⟨i.val, by omega⟩ 5 := by
        simp only [W5, show ¬ (5 : Fin 6).val < 5 by decide, and_false, dite_false]
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hW5 : W5.Adj ⟨k.val, by omega⟩ 5 := by
        simp only [W5, show ¬ (5 : Fin 6).val < 5 by decide, and_false, dite_false]
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hW6 : W5.Adj ⟨l.val, by omega⟩ 5 := by
        simp only [W5, show ¬ (5 : Fin 6).val < 5 by decide, and_false, dite_false]
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hQ1 := g.map_adj hW1
      have hQ2 := g.map_adj hW2
      have hQ3 : Q.Adj (g ⟨i.val, by omega⟩) (g ⟨l.val, by omega⟩) := by
        rw [hij]; exact (g.map_adj hW3).symm
      exact hK4 (g ⟨i.val, by omega⟩) (g ⟨k.val, by omega⟩) (g ⟨l.val, by omega⟩) (g 5)
        hQ1 hQ3 (g.map_adj hW4) hQ2 (g.map_adj hW5) (g.map_adj hW6)
  -- Therefore the 5 rim images are 5 distinct neighbors of `g 5`, contradicting `deg(g 5) ≤ 4`!
  let rimImg : Finset V := Finset.univ.image (fun i : Fin 5 => g ⟨i.val, by omega⟩)
  have hcard : rimImg.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsub : rimImg ⊆ Finset.univ.filter fun w => Q.Adj (g 5) w := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact g.map_adj (by
      simp only [W5, show ¬ (5 : Fin 6).val < 5 by decide, false_and, dite_false]
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
  have hle := (Finset.card_le_card hsub).trans (hdeg (g 5))
  omega

theorem no_hom_W5_to_Q9 : IsEmpty (W5 →g Q9) :=
  isEmpty_hom_W5_of_deg_le_four_and_no_K4 Q9 (by decide) (by decide)

theorem no_hom_W5_to_Q10 : IsEmpty (W5 →g Q10) :=
  isEmpty_hom_W5_of_deg_le_four_and_no_K4 Q10 (by decide) (by decide)

theorem no_hom_W5_to_Q11 : IsEmpty (W5 →g Q11) :=
  isEmpty_hom_W5_of_deg_le_four_and_no_K4 Q11 (by decide) (by decide)

theorem no_hom_W5_to_Q12 : IsEmpty (W5 →g Q12) :=
  isEmpty_hom_W5_of_deg_le_four_and_no_K4 Q12 (by decide) (by decide)

theorem no_hom_W5_to_Q13 : IsEmpty (W5 →g Q13) :=
  isEmpty_hom_W5_of_deg_le_four_and_no_K4 Q13 (by decide) (by decide)

theorem no_hom_W5_to_Q14 : IsEmpty (W5 →g Q14) :=
  isEmpty_hom_W5_of_deg_le_four_and_no_K4 Q14 (by decide) (by decide)

/-! ## Exact `χ_∞` and `ϑ(Gᶜ)` on all 12 settled cores (Theorem 1(b)–(c)) -/

/-- For every `m ≥ 1`, `χ_∞(K_m) = ϑ(K_mᶜ) = m`. -/
theorem chiInf_and_theta_complete (m : ℕ) (hm : 0 < m) :
    chiInf (⊤ : SimpleGraph (Fin m)) = (m : ℝ) ∧
    lovaszTheta (⊤ : SimpleGraph (Fin m))ᶜ = (m : ℝ) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hchi : chiInf (⊤ : SimpleGraph (Fin m)) = (m : ℝ) := by
    unfold chiInf
    rw [witsenhausenRate_top, Fintype.card_fin]
    exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hmR
  have htheta : lovaszTheta (⊤ : SimpleGraph (Fin m))ᶜ = (m : ℝ) := by
    refine le_antisymm ?_ ?_
    · exact lovaszTheta_compl_le_of_coloring (⊤ : SimpleGraph (Fin m)) hm id (fun _ _ h => h)
    · have h1 := indepNumber_le_lovaszTheta (⊤ : SimpleGraph (Fin m))ᶜ
      have h2 : m ≤ indepNumber (⊤ : SimpleGraph (Fin m))ᶜ := by
        have hI : IsIndepSet (⊤ : SimpleGraph (Fin m))ᶜ Finset.univ := by
          intro x _ y _ hxy
          exact hxy.2 hxy.1
        simpa using card_le_indepNumber hI
      exact (by exact_mod_cast h2 : (m : ℝ) ≤ _).trans h1
  exact ⟨hchi, htheta⟩

/-- For `C_5`: `χ_∞(C_5) = ϑ(C_5ᶜ) = √5`. -/
theorem chiInf_and_theta_cycle5 :
    chiInf (cycleGraph 5) = Real.sqrt 5 ∧
    lovaszTheta (cycleGraph 5)ᶜ = Real.sqrt 5 := by
  have hchi : chiInf (cycleGraph 5) = Real.sqrt 5 := by
    unfold chiInf
    rw [witsenhausenRate_cycle5]
    exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by positivity)
  -- `cycleGraph 5 ≃g (cycleGraph 5)ᶜ` via `x ↦ 2 * x`
  let isoC5 : cycleGraph 5 ≃g (cycleGraph 5)ᶜ :=
    { toFun := fun x => 2 * x
      invFun := fun x => 3 * x
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := by decide }
  have htheta : lovaszTheta (cycleGraph 5)ᶜ = Real.sqrt 5 := by
    rw [← lovaszTheta_relabel isoC5, lovaszTheta_cycle5]
  exact ⟨hchi, htheta⟩

/-- **3D Lovász-umbrella orthonormal representation on `C_5`:**
`u_i = (r cos(2πi/5), r sin(2πi/5), h)` with `h = 5^{-1/4}`, `r = √(1 - h²)`, handle `d = (0,0,1)`. -/
private noncomputable def umbrellaVec (i : Fin 5) : Fin 3 → ℝ :=
  let h := Real.sqrt (1 / Real.sqrt 5)
  let r := Real.sqrt (1 - 1 / Real.sqrt 5)
  let θ := 2 * Real.pi * (i.val : ℝ) / 5
  ![r * Real.cos θ, r * Real.sin θ, h]

private theorem umbrellaVec_norm (i : Fin 5) :
    ∑ k : Fin 3, (umbrellaVec i k) ^ 2 = 1 := by
  have hr5 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hh : Real.sqrt (1 / Real.sqrt 5) ^ 2 = 1 / Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have hr : Real.sqrt (1 - 1 / Real.sqrt 5) ^ 2 = 1 - 1 / Real.sqrt 5 :=
    Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by positivity)]; exact hr5.le)
  simp only [umbrellaVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [mul_pow, mul_pow, hh, hr]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (i.val : ℝ) / 5)]

private theorem umbrellaVec_orth {i j : Fin 5} (hne : i ≠ j) (hnadj : c5AdjFin i j = false) :
    ∑ k : Fin 3, umbrellaVec i k * umbrellaVec j k = 0 := by
  have hr5 : 0 < Real.sqrt 5 := by positivity
  have hr5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5gt1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hh : Real.sqrt (1 / Real.sqrt 5) ^ 2 = 1 / Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have hr : Real.sqrt (1 - 1 / Real.sqrt 5) ^ 2 = 1 - 1 / Real.sqrt 5 :=
    Real.sq_sqrt (by rw [sub_nonneg, div_le_one hr5]; exact hr5gt1.le)
  have hdiff : ((i.val : ℤ) - j.val) ∈ ({2, 3, -2, -3} : Finset ℤ) := by
    revert i j hne hnadj; decide
  have hcos : Real.cos (2 * Real.pi * (i.val : ℝ) / 5 - 2 * Real.pi * (j.val : ℝ) / 5) =
      -((1 + Real.sqrt 5) / 4) := by
    have e : 2 * Real.pi * (i.val : ℝ) / 5 - 2 * Real.pi * (j.val : ℝ) / 5 =
        2 * Real.pi * (((i.val : ℤ) - j.val : ℤ) : ℝ) / 5 := by push_cast; ring
    rw [e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
    rcases hdiff with k | k | k | k <;> rw [k] <;> push_cast
    · rw [show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_five]
    · rw [show 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_five]
    · rw [show 2 * Real.pi * (-2) / 5 = -(Real.pi - Real.pi / 5) by ring, Real.cos_neg,
        Real.cos_pi_sub, Real.cos_pi_div_five]
    · rw [show 2 * Real.pi * (-3) / 5 = -(Real.pi / 5 + Real.pi) by ring, Real.cos_neg,
        Real.cos_add_pi, Real.cos_pi_div_five]
  simp only [umbrellaVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  calc Real.sqrt (1 - 1 / Real.sqrt 5) * Real.cos (2 * Real.pi * (i.val : ℝ) / 5) *
        (Real.sqrt (1 - 1 / Real.sqrt 5) * Real.cos (2 * Real.pi * (j.val : ℝ) / 5)) +
      Real.sqrt (1 - 1 / Real.sqrt 5) * Real.sin (2 * Real.pi * (i.val : ℝ) / 5) *
        (Real.sqrt (1 - 1 / Real.sqrt 5) * Real.sin (2 * Real.pi * (j.val : ℝ) / 5)) +
      Real.sqrt (1 / Real.sqrt 5) * Real.sqrt (1 / Real.sqrt 5)
      = Real.sqrt (1 - 1 / Real.sqrt 5) ^ 2 *
          Real.cos (2 * Real.pi * (i.val : ℝ) / 5 - 2 * Real.pi * (j.val : ℝ) / 5) +
        Real.sqrt (1 / Real.sqrt 5) ^ 2 := by rw [Real.cos_sub]; ring
    _ = 0 := by
        rw [hcos, hr, hh]
        field_simp
        nlinarith [hr5sq]

private def idx5Fin7 : Fin 7 → Fin 5 := ![0, 1, 2, 3, 4, 1, 1]

private theorem nonedge_Q11_Q13_class :
    ∀ v w : Fin 7, v ≠ w → (¬ Q11.Adj v w ∨ ¬ Q13.Adj v w) →
      (v = 5 ∧ (w = 1 ∨ w = 6)) ∨ (w = 5 ∧ (v = 1 ∨ v = 6)) ∨
      (v ≠ 5 ∧ w ≠ 5 ∧ idx5Fin7 v ≠ idx5Fin7 w ∧ c5AdjFin (idx5Fin7 v) (idx5Fin7 w) = false) := by
  intro v w
  fin_cases v <;> fin_cases w <;> decide

/-- **3D Lovász-umbrella projection for `Q11` and `Q13` (Theorem 1(b)):**
Assign `v_{c_i} = u_i`, `v_y = u_1`, `v_x = (d - (dᵀ u_1) u_1) / ‖d - (dᵀ u_1) u_1‖`,
giving `∑_v (dᵀ v)² = 1 + √5 ≤ ϑ(Qᶜ), χ_∞(Q)` unconditionally. -/
private theorem umbrella_lower_Q11_Q13 {Q : SimpleGraph (Fin 7)}
    (hQ : Q = Q11 ∨ Q = Q13) :
    1 + Real.sqrt 5 ≤ lovaszTheta Qᶜ ∧ 1 + Real.sqrt 5 ≤ chiInf Q := by
  have hr5 : 0 < Real.sqrt 5 := by positivity
  have hr5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5gt1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set h := Real.sqrt (1 / Real.sqrt 5)
  set r := Real.sqrt (1 - 1 / Real.sqrt 5)
  have hh2 : h ^ 2 = 1 / Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = 1 - 1 / Real.sqrt 5 :=
    Real.sq_sqrt (by rw [sub_nonneg, div_le_one hr5]; exact hr5gt1.le)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by rw [sub_pos, div_lt_one hr5]; exact hr5gt1)
  let d : Fin 3 → ℝ := ![0, 0, 1]
  -- `v_x = (d - h * u_1) / r = (-h * cos(2π/5), -h * sin(2π/5), r)`
  let vx : Fin 3 → ℝ :=
    ![-h * Real.cos (2 * Real.pi * (1 : ℝ) / 5), -h * Real.sin (2 * Real.pi * (1 : ℝ) / 5), r]
  let vec : Fin 7 → Fin 3 → ℝ := fun v =>
    if hv : v.val < 5 then umbrellaVec ⟨v.val, hv⟩
    else if v.val = 5 then vx
    else umbrellaVec 1
  have hvx_norm : ∑ k : Fin 3, (vx k) ^ 2 = 1 := by
    simp only [vx, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * (1 : ℝ) / 5)
    nlinarith [hh2, hr2]
  have hvx_orth_u1 : ∑ k : Fin 3, vx k * umbrellaVec 1 k = 0 := by
    simp only [vx, umbrellaVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_one, Nat.cast_one]
    have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * 1 / 5)
    dsimp only [h, r]
    linear_combination -(Real.sqrt (1 / Real.sqrt 5) * Real.sqrt (1 - 1 / Real.sqrt 5)) * htrig
  have hnorm : ∀ v : Fin 7, ∑ k : Fin 3, (vec v k) ^ 2 = 1 := by
    intro v
    by_cases hv : v.val < 5
    · simp only [vec, hv, dite_true]; exact umbrellaVec_norm ⟨v.val, hv⟩
    · by_cases h5 : v.val = 5
      · simp only [vec, hv, dite_false, h5, ite_true]; exact hvx_norm
      · simp only [vec, hv, dite_false, h5, ite_false]; exact umbrellaVec_norm 1
  have hvec_ne5 : ∀ v : Fin 7, v ≠ 5 → vec v = umbrellaVec (idx5Fin7 v) := by
    intro v hv5
    fin_cases v <;> simp_all [vec, idx5Fin7]
  have hvec_5 : vec 5 = vx := by simp [vec]
  have horth : ∀ v w : Fin 7, v ≠ w → ¬ Q.Adj v w → ∑ k : Fin 3, vec v k * vec w k = 0 := by
    have hsymm : ∀ a b : Fin 3 → ℝ, ∑ k : Fin 3, a k * b k = ∑ k : Fin 3, b k * a k :=
      fun a b => Finset.sum_congr rfl fun k _ => mul_comm _ _
    intro v w hne hnadj
    have hdisj : ¬ Q11.Adj v w ∨ ¬ Q13.Adj v w := by
      rcases hQ with rfl | rfl
      · exact Or.inl hnadj
      · exact Or.inr hnadj
    rcases nonedge_Q11_Q13_class v w hne hdisj with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨hv5, hw5, hne5, hnadj5⟩
    · rw [hvec_5, hvec_ne5 1 (by decide)]; exact hvx_orth_u1
    · rw [hvec_5, hvec_ne5 6 (by decide)]; exact hvx_orth_u1
    · rw [hsymm, hvec_5, hvec_ne5 1 (by decide)]; exact hvx_orth_u1
    · rw [hsymm, hvec_5, hvec_ne5 6 (by decide)]; exact hvx_orth_u1
    · rw [hvec_ne5 v hv5, hvec_ne5 w hw5]; exact umbrellaVec_orth hne5 hnadj5
  have hh_norm : ∑ k : Fin 3, (d k) ^ 2 = 1 := by simp [d, Fin.sum_univ_three]
  have hsum : ∑ v : Fin 7, (∑ k : Fin 3, d k * vec v k) ^ 2 = 1 + Real.sqrt 5 := by
    have hterm : ∀ v : Fin 7, (∑ k : Fin 3, d k * vec v k) ^ 2 =
        if v = 5 then 1 - 1 / Real.sqrt 5 else 1 / Real.sqrt 5 := by
      intro v
      by_cases hv5 : v = 5
      · subst hv5
        simp [d, vec, vx, Fin.sum_univ_three, hr2]
      · rw [if_neg hv5, hvec_ne5 v hv5]
        simp only [d, umbrellaVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, one_mul]
        exact Real.sq_sqrt (by positivity)
    simp only [hterm, Fin.sum_univ_seven, show (0 : Fin 7) ≠ 5 by decide,
      show (1 : Fin 7) ≠ 5 by decide, show (2 : Fin 7) ≠ 5 by decide,
      show (3 : Fin 7) ≠ 5 by decide, show (4 : Fin 7) ≠ 5 by decide,
      show (6 : Fin 7) ≠ 5 by decide, ite_true, ite_false]
    have h5inv : 5 * (1 / Real.sqrt 5) = Real.sqrt 5 := by
      field_simp [hr5.ne']
      nlinarith [hr5sq]
    linarith
  have hres := lovaszTheta_compl_and_chiInf_ge_of_ortho_rep Q vec d hnorm horth hh_norm
  rwa [hsum] at hres

/-- Exact values on `W_5`, `Q_11`, `Q_13`, and `C_5 ∨ K_2` (Theorem 1(b), unconditional). -/
theorem chiInf_and_theta_W5 :
    chiInf W5 = 1 + Real.sqrt 5 ∧ lovaszTheta W5ᶜ = 1 + Real.sqrt 5 := by
  have hchi_le : chiInf W5 ≤ 1 + Real.sqrt 5 := by
    calc chiInf W5 = chiInf (graphJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 1))) :=
          chiInf_eq_of_hom_equiv W5IsoJoin.toHom W5IsoJoin.symm.toHom
      _ ≤ chiInf (cycleGraph 5) + chiInf (⊤ : SimpleGraph (Fin 1)) :=
          chiInf_join_le _ _
      _ = 1 + Real.sqrt 5 := by
          rw [chiInf_and_theta_cycle5.1, (chiInf_and_theta_complete 1 one_pos).1]
          push_cast; ring
  have htheta_le : lovaszTheta W5ᶜ ≤ 1 + Real.sqrt 5 := by
    -- Pull back from `chiInf`? No, prove directly via `Q11 →g W5`? That gives `≤ W5`.
    -- Actually, we can give an explicit 4D orthonormal rep of `W5ᶜ` (orthogonal on edges of `W5`),
    -- OR use `lovaszTheta_compl_mono_hom`? No, `W5ᶜ = C5ᶜ + K1`!
    -- Even simpler: direct 4D orthonormal rep of `W5ᶜ` from `lovaszTheta_cycle5_le` + 1 orthogonal coord!
    have hr5 : 0 < Real.sqrt 5 := by positivity
    have hr5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    set t := 1 + Real.sqrt 5
    have htpos : 0 < t := by positivity
    -- On `C5ᶜ`, `umbrellaVec` has `‖u_i‖=1`, `u_i ⊥ u_j` for `i ~_{C5} j`? Wait: `umbrellaVec` has
    -- `u_i ⊥ u_j` for NON-edges of `C5`. Apply the isomorphism `i ↦ 2i mod 5` to get `u'_i ⊥ u'_j` for EDGES of `C5`!
    let α := Real.sqrt (Real.sqrt 5 / t)
    let β := Real.sqrt (1 / t)
    have hα2 : α ^ 2 = Real.sqrt 5 / t := Real.sq_sqrt (by positivity)
    have hβ2 : β ^ 2 = 1 / t := Real.sq_sqrt (by positivity)
    let u : Fin 6 → Fin 4 → ℝ := fun v =>
      if hv : v.val < 5 then
        let j : Fin 5 := ⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩
        ![umbrellaVec j 0, umbrellaVec j 1, umbrellaVec j 2, 0]
      else
        ![0, 0, 0, 1]
    let c : Fin 4 → ℝ := ![0, 0, α, β]
    refine csInf_le (lovaszTheta_set_bddBelow W5ᶜ) ⟨4, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro v
      by_cases hv : v.val < 5
      · simp only [u, hv, dite_true, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        have := umbrellaVec_norm ⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩
        simpa [Fin.sum_univ_three] using this
      · simp [u, hv, Fin.sum_univ_four]
    · intro v w hne hnot
      have hadj : W5.Adj v w := by
        by_contra h1; exact hnot ⟨hne, h1⟩
      by_cases hv : v.val < 5 <;> by_cases hw : w.val < 5
      · simp only [W5, hv, hw, and_self, dite_true] at hadj
        simp only [u, hv, hw, dite_true, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        have hne' : (⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ≠
            ⟨(2 * w.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
          revert v w hv hw hadj; decide
        have hnadj' : c5AdjFin ⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩
            ⟨(2 * w.val) % 5, Nat.mod_lt _ (by decide)⟩ = false := by
          revert v w hv hw hadj; decide
        have := umbrellaVec_orth hne' hnadj'
        simpa [Fin.sum_univ_three] using this
      · simp [u, hv, hw, Fin.sum_univ_four]
      · simp [u, hv, hw, Fin.sum_univ_four]
      · omega
    · simp only [c, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, hα2, hβ2]
      field_simp [htpos.ne']
      ring
    · intro v
      by_cases hv : v.val < 5
      · simp only [c, u, hv, dite_true, umbrellaVec, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add, add_zero]
        have hαpos : 0 < α := Real.sqrt_pos.2 (by positivity)
        have hhpos : 0 < Real.sqrt (1 / Real.sqrt 5) := Real.sqrt_pos.2 (by positivity)
        refine ⟨(mul_pos hαpos hhpos).ne', ?_⟩
        rw [mul_pow, hα2, Real.sq_sqrt (by positivity)]
        have heq : Real.sqrt 5 / t * (1 / Real.sqrt 5) = 1 / t := by field_simp [hr5.ne']
        rw [heq, one_div_one_div]
      · simp only [c, u, hv, dite_false, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add, mul_one]
        have hβpos : 0 < β := Real.sqrt_pos.2 (by positivity)
        refine ⟨hβpos.ne', ?_⟩
        rw [hβ2, one_div_one_div]
  have hQ11 := umbrella_lower_Q11_Q13 (Or.inl rfl)
  have hhom : Q11 →g W5 := homSplitApexToW5 _ _
  have hchi_ge : 1 + Real.sqrt 5 ≤ chiInf W5 := hQ11.2.trans (chiInf_mono_hom hhom)
  have htheta_ge : 1 + Real.sqrt 5 ≤ lovaszTheta W5ᶜ := hQ11.1.trans (lovaszTheta_compl_mono_hom hhom)
  exact ⟨le_antisymm hchi_le hchi_ge, le_antisymm htheta_le htheta_ge⟩

theorem chiInf_and_theta_Q11 :
    chiInf Q11 = 1 + Real.sqrt 5 ∧ lovaszTheta Q11ᶜ = 1 + Real.sqrt 5 := by
  have hlow := umbrella_lower_Q11_Q13 (Or.inl rfl)
  have hhom : Q11 →g W5 := homSplitApexToW5 _ _
  exact ⟨le_antisymm ((chiInf_mono_hom hhom).trans chiInf_and_theta_W5.1.le) hlow.2,
    le_antisymm ((lovaszTheta_compl_mono_hom hhom).trans chiInf_and_theta_W5.2.le) hlow.1⟩

theorem chiInf_and_theta_Q13 :
    chiInf Q13 = 1 + Real.sqrt 5 ∧ lovaszTheta Q13ᶜ = 1 + Real.sqrt 5 := by
  have hlow := umbrella_lower_Q11_Q13 (Or.inr rfl)
  have hhom : Q13 →g W5 := homSplitApexToW5 _ _
  exact ⟨le_antisymm ((chiInf_mono_hom hhom).trans chiInf_and_theta_W5.1.le) hlow.2,
    le_antisymm ((lovaszTheta_compl_mono_hom hhom).trans chiInf_and_theta_W5.2.le) hlow.1⟩

theorem chiInf_and_theta_C5JoinK2 :
    chiInf C5JoinK2 = 2 + Real.sqrt 5 ∧ lovaszTheta C5JoinK2ᶜ = 2 + Real.sqrt 5 := by
  have hr5 : 0 < Real.sqrt 5 := by positivity
  have hr5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hchi_le : chiInf C5JoinK2 ≤ 2 + Real.sqrt 5 := by
    calc chiInf C5JoinK2 ≤ chiInf (cycleGraph 5) + chiInf (⊤ : SimpleGraph (Fin 2)) :=
          chiInf_join_le _ _
      _ = 2 + Real.sqrt 5 := by
          rw [chiInf_and_theta_cycle5.1, (chiInf_and_theta_complete 2 two_pos).1]
          push_cast; ring
  -- Lower bound `2 + √5 ≤ ϑ(C5JoinK2ᶜ), χ_∞(C5JoinK2)` via 3D umbrella + 2 copies of `d`
  have hlow : 2 + Real.sqrt 5 ≤ lovaszTheta C5JoinK2ᶜ ∧ 2 + Real.sqrt 5 ≤ chiInf C5JoinK2 := by
    let d : Fin 3 → ℝ := ![0, 0, 1]
    let vec : ZMod 5 ⊕ Fin 2 → Fin 3 → ℝ := fun v =>
      match v with
      | Sum.inl i => umbrellaVec ⟨i.val, ZMod.val_lt i⟩
      | Sum.inr _ => d
    have hnorm : ∀ v, ∑ k : Fin 3, (vec v k) ^ 2 = 1 := by
      intro v
      rcases v with i | j
      · exact umbrellaVec_norm _
      · simp [vec, d, Fin.sum_univ_three]
    have horth : ∀ v w, v ≠ w → ¬ C5JoinK2.Adj v w → ∑ k : Fin 3, vec v k * vec w k = 0 := by
      intro v w hne hnadj
      rcases v with i | j <;> rcases w with i' | j'
      · have hne' : (⟨i.val, ZMod.val_lt i⟩ : Fin 5) ≠ ⟨i'.val, ZMod.val_lt i'⟩ := by
          intro h; exact hne (congrArg Sum.inl ((ZMod.val_injective 5) (congrArg Fin.val h)))
        have hnadj' : c5AdjFin ⟨i.val, ZMod.val_lt i⟩ ⟨i'.val, ZMod.val_lt i'⟩ = false := by
          have hnot : ¬ (cycleGraph 5).Adj i i' := hnadj
          have hdec : ∀ a b : ZMod 5, ¬ (cycleGraph 5).Adj a b →
              c5AdjFin ⟨a.val, ZMod.val_lt a⟩ ⟨b.val, ZMod.val_lt b⟩ = false := by decide
          exact hdec i i' hnot
        exact umbrellaVec_orth hne' hnadj'
      · exact absurd trivial hnadj
      · exact absurd trivial hnadj
      · exfalso
        apply hnadj
        intro h; exact hne (congrArg Sum.inr h)
    have hh_norm : ∑ k : Fin 3, (d k) ^ 2 = 1 := by simp [d, Fin.sum_univ_three]
    have hsum : ∑ v : ZMod 5 ⊕ Fin 2, (∑ k : Fin 3, d k * vec v k) ^ 2 = 2 + Real.sqrt 5 := by
      rw [Fintype.sum_sum_type]
      have hL : ∑ i : ZMod 5, (∑ k : Fin 3, d k * vec (Sum.inl i) k) ^ 2 = Real.sqrt 5 := by
        have hterm : ∀ i : ZMod 5, (∑ k : Fin 3, d k * vec (Sum.inl i) k) ^ 2 = 1 / Real.sqrt 5 := by
          intro i
          simp only [vec, d, umbrellaVec, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            zero_mul, zero_add, one_mul]
          exact Real.sq_sqrt (by positivity)
        simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast
        field_simp [hr5.ne']
        nlinarith [hr5sq]
      have hR : ∑ j : Fin 2, (∑ k : Fin 3, d k * vec (Sum.inr j) k) ^ 2 = 2 := by
        simp [vec, d, Fin.sum_univ_three]
      rw [hL, hR]; ring
    have hres := lovaszTheta_compl_and_chiInf_ge_of_ortho_rep C5JoinK2 vec d hnorm horth hh_norm
    rwa [hsum] at hres
  -- Upper bound `ϑ(C5JoinK2ᶜ) ≤ 2 + √5` via 5D orthonormal rep of `C5JoinK2ᶜ`
  have htheta_le : lovaszTheta C5JoinK2ᶜ ≤ 2 + Real.sqrt 5 := by
    set t := 2 + Real.sqrt 5
    have htpos : 0 < t := by positivity
    let α := Real.sqrt (Real.sqrt 5 / t)
    let β := Real.sqrt (1 / t)
    have hα2 : α ^ 2 = Real.sqrt 5 / t := Real.sq_sqrt (by positivity)
    have hβ2 : β ^ 2 = 1 / t := Real.sq_sqrt (by positivity)
    let u : ZMod 5 ⊕ Fin 2 → Fin 5 → ℝ := fun v =>
      match v with
      | Sum.inl i =>
        let j : Fin 5 := ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
        ![umbrellaVec j 0, umbrellaVec j 1, umbrellaVec j 2, 0, 0]
      | Sum.inr j => if j.val = 0 then ![0, 0, 0, 1, 0] else ![0, 0, 0, 0, 1]
    let c : Fin 5 → ℝ := ![0, 0, α, β, β]
    refine csInf_le (lovaszTheta_set_bddBelow C5JoinK2ᶜ) ⟨5, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro v
      rcases v with i | j
      · simp only [u, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        have := umbrellaVec_norm ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
        simpa [Fin.sum_univ_three] using this
      · fin_cases j <;> simp [u, Fin.sum_univ_five]
    · intro v w hne hnot
      have hadj : C5JoinK2.Adj v w := by
        by_contra h1; exact hnot ⟨hne, h1⟩
      rcases v with i | j <;> rcases w with i' | j'
      · simp only [u, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        have hne' : (⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ≠
            ⟨(2 * i'.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
          have hC : (cycleGraph 5).Adj i i' := hadj
          have hdec : ∀ a b : ZMod 5, (cycleGraph 5).Adj a b →
              (⟨(2 * a.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ≠
              ⟨(2 * b.val) % 5, Nat.mod_lt _ (by decide)⟩ := by decide
          exact hdec i i' hC
        have hnadj' : c5AdjFin ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
            ⟨(2 * i'.val) % 5, Nat.mod_lt _ (by decide)⟩ = false := by
          have hC : (cycleGraph 5).Adj i i' := hadj
          have hdec : ∀ a b : ZMod 5, (cycleGraph 5).Adj a b →
              c5AdjFin ⟨(2 * a.val) % 5, Nat.mod_lt _ (by decide)⟩
                ⟨(2 * b.val) % 5, Nat.mod_lt _ (by decide)⟩ = false := by decide
          exact hdec i i' hC
        have := umbrellaVec_orth hne' hnadj'
        simpa [Fin.sum_univ_three] using this
      · fin_cases j' <;> simp [u, Fin.sum_univ_five]
      · fin_cases j <;> simp [u, Fin.sum_univ_five]
      · fin_cases j <;> fin_cases j' <;> simp_all [u, Fin.sum_univ_five]
    · simp only [c, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, hα2, hβ2]
      field_simp [htpos.ne']
      ring
    · intro v
      rcases v with i | j
      · simp only [c, u, umbrellaVec, Fin.sum_univ_five, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add, add_zero]
        have hαpos : 0 < α := Real.sqrt_pos.2 (by positivity)
        have hhpos : 0 < Real.sqrt (1 / Real.sqrt 5) := Real.sqrt_pos.2 (by positivity)
        refine ⟨(mul_pos hαpos hhpos).ne', ?_⟩
        rw [mul_pow, hα2, Real.sq_sqrt (by positivity)]
        have heq : Real.sqrt 5 / t * (1 / Real.sqrt 5) = 1 / t := by field_simp [hr5.ne']
        rw [heq, one_div_one_div]
      · have hβpos : 0 < β := Real.sqrt_pos.2 (by positivity)
        have hdot : ∑ k : Fin 5, c k * u (Sum.inr j) k = β := by
          fin_cases j <;> simp [c, u, Fin.sum_univ_five]
        rw [hdot]
        refine ⟨hβpos.ne', ?_⟩
        rw [hβ2, one_div_one_div]
  exact ⟨le_antisymm hchi_le hlow.2, le_antisymm htheta_le hlow.1⟩

/-- **Theorem 1(c) (Homomorphic transfer):** Any finite nonempty graph `G` homomorphically
equivalent to a core `H` with `χ_∞(H) = ϑ(Hᶜ)` satisfies `χ_∞(G) = ϑ(Gᶜ)`. -/
theorem chiInf_eq_theta_of_hom_equiv_settled {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (g : H →g G) (hH : chiInf H = lovaszTheta Hᶜ) :
    chiInf G = lovaszTheta Gᶜ := by
  rw [chiInf_eq_of_hom_equiv f g, lovaszTheta_compl_eq_of_hom_equiv f g, hH]

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus
