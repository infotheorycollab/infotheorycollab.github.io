import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Compactness.Compact

/-!
# Finite-Dimensional Compact-Convex Bilinear Minimax Theorem

Proves the bilinear minimax identity (von Neumann / Sion 1958 for finite-dimensional compact
convex sets):
for nonempty compact convex sets `A ⊆ (Fin m → ℝ)` and `B ⊆ (Fin n → ℝ)` and any bilinear
(affine-affine) function `L : (Fin m → ℝ) → (Fin n → ℝ) → ℝ`,
`sSup { sInf { L x y | y ∈ B } | x ∈ A } = sInf { sSup { L x y | x ∈ A } | y ∈ B }`.

Used in Theorem 1(c) ($w_0 < 0$ minimax reduction) and Theorem 4 (two-erasure converse bracket).
-/

open scoped BigOperators

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- A finite-dimensional affine-affine minimax theorem via Hahn–Banach separation.
    Let `A ⊆ E` and `B ⊆ F` be nonempty compact convex sets in finite-dimensional real normed
    spaces, and `L : E → F → ℝ` be continuous and affine in each argument (in fact, concave in `x`
    and convex in `y` is enough, and we state it for affine/bilinear `L` on `Fin m → ℝ` and
    `Fin n → ℝ`). -/
theorem bilinear_minimax
    {m n : ℕ}
    (A : Set (Fin m → ℝ)) (B : Set (Fin n → ℝ))
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAcmp : IsCompact A) (hBcmp : IsCompact B)
    (hAcvx : Convex ℝ A) (hBcvx : Convex ℝ B)
    (L : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hL_cont : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) => L p.1 p.2))
    (hL_affL : ∀ y ∈ B, ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L (a • x₁ + b • x₂) y = a * L x₁ y + b * L x₂ y)
    (hL_affR : ∀ x ∈ A, ∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L x (a • y₁ + b • y₂) = a * L x y₁ + b * L x y₂) :
    sSup { sInf { L x y | y ∈ B } | x ∈ A } = sInf { sSup { L x y | x ∈ A } | y ∈ B } := by
  -- Weak duality: sup_x inf_y L(x,y) ≤ inf_y sup_x L(x,y)
  have hcont_y : ∀ x, Continuous (fun y => L x y) := fun x =>
    hL_cont.comp (continuous_const.prodMk continuous_id)
  have hcont_x : ∀ y, Continuous (fun x => L x y) := fun y =>
    hL_cont.comp (continuous_id.prodMk continuous_const)
  have hB_bddBelow : ∀ x, BddBelow { L x y | y ∈ B } := fun x => by
    have hcmp := hBcmp.image (hcont_y x)
    exact hcmp.bddBelow
  have hA_bddAbove : ∀ y, BddAbove { L x y | x ∈ A } := fun y => by
    have hcmp := hAcmp.image (hcont_x y)
    exact hcmp.bddAbove
  have hweak : ∀ x ∈ A, ∀ y ∈ B, sInf { L x y' | y' ∈ B } ≤ sSup { L x' y | x' ∈ A } := by
    intro x hx y hy
    calc sInf { L x y' | y' ∈ B } ≤ L x y := csInf_le (hB_bddBelow x) ⟨y, hy, rfl⟩
      _ ≤ sSup { L x' y | x' ∈ A } := le_csSup (hA_bddAbove y) ⟨x, hx, rfl⟩
  have hLHS_ne : { sInf { L x y | y ∈ B } | x ∈ A }.Nonempty :=
    let ⟨x, hx⟩ := hAne; ⟨_, x, hx, rfl⟩
  have hRHS_ne : { sSup { L x y | x ∈ A } | y ∈ B }.Nonempty :=
    let ⟨y, hy⟩ := hBne; ⟨_, y, hy, rfl⟩
  have hLHS_le_RHS :
      sSup { sInf { L x y | y ∈ B } | x ∈ A } ≤ sInf { sSup { L x y | x ∈ A } | y ∈ B } := by
    refine csSup_le hLHS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf hRHS_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hweak x hx y hy
  -- Reverse inequality: for every γ < inf_y sup_x L(x,y), show γ ≤ sup_x inf_y L(x,y).
  suffices hstrong : ∀ γ : ℝ,
      γ < sInf { sSup { L x y | x ∈ A } | y ∈ B } →
      γ ≤ sSup { sInf { L x y | y ∈ B } | x ∈ A } by
    refine le_antisymm hLHS_le_RHS ?_
    by_contra hlt
    push_neg at hlt
    set γ := (sSup { sInf { L x y | y ∈ B } | x ∈ A } + sInf { sSup { L x y | x ∈ A } | y ∈ B }) / 2
    have h1 : γ < sInf { sSup { L x y | x ∈ A } | y ∈ B } := by
      dsimp only [γ]; linarith
    have h2 : γ ≤ sSup { sInf { L x y | y ∈ B } | x ∈ A } := hstrong γ h1
    dsimp only [γ] at h2; linarith
  intro γ hγ
  -- For every y ∈ B, ∃ x ∈ A, γ < L x y.
  -- Since B is compact and {y | γ < L x y} is open, finitely many x_1, ..., x_k ∈ A cover B.
  have hRHS_bddBelow : BddBelow { sSup { L x y | x ∈ A } | y ∈ B } := by
    obtain ⟨x₀, hx₀⟩ := hAne
    exact ⟨sInf { L x₀ y' | y' ∈ B }, by rintro _ ⟨y', hy', rfl⟩; exact hweak x₀ hx₀ y' hy'⟩
  have hcover : B ⊆ ⋃ x ∈ A, { y : Fin n → ℝ | γ < L x y } := by
    intro y hy
    have hlt : γ < sSup { L x y | x ∈ A } :=
      lt_of_lt_of_le hγ (csInf_le hRHS_bddBelow ⟨y, hy, rfl⟩)
    have hne_y : { L x y | x ∈ A }.Nonempty := let ⟨x₀, hx₀⟩ := hAne; ⟨L x₀ y, x₀, hx₀, rfl⟩
    obtain ⟨val, hval, hxy⟩ := exists_lt_of_lt_csSup hne_y hlt
    rcases hval with ⟨x, hx, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hxy⟩
  obtain ⟨Fset, hFsetA, hFfin, hFsetCover⟩ := hBcmp.elim_finite_subcover_image
    (fun x _ => isOpen_lt continuous_const (hcont_y x)) hcover
  let F : Finset (Fin m → ℝ) := hFfin.toFinset
  have hFA : ∀ x ∈ F, x ∈ A := fun x hx => hFsetA (hFfin.mem_toFinset.mp hx)
  have hFcover : B ⊆ ⋃ x ∈ F, { y : Fin n → ℝ | γ < L x y } := by
    intro y hy
    have hy' := hFsetCover hy
    rw [Set.mem_iUnion₂] at hy' ⊢
    rcases hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hFfin.mem_toFinset.mpr hx, hxy⟩
  -- Consider the compact convex set K ⊆ (F → ℝ) defined by
  -- K = { (fun x : F => L x.1 y - γ) | y ∈ B }.
  -- By hFcover, K is disjoint from the closed convex cone C = { u : F → ℝ | ∀ x : F, u x ≤ 0 }.
  let φ : (Fin n → ℝ) → (F → ℝ) := fun y x => L x.1 y - γ
  have hφ_cont : Continuous φ :=
    continuous_pi fun x => (hcont_y x.1).sub continuous_const
  let K : Set (F → ℝ) := φ '' B
  let C : Set (F → ℝ) := { u | ∀ x : F, u x ≤ 0 }
  have hK_cmp : IsCompact K := hBcmp.image hφ_cont
  have hK_cvx : Convex ℝ K := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hBcvx hy₁ hy₂ ha hb hab, ?_⟩
    funext x
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hL_affR x.1 (hFA x.1 x.2) y₁ hy₁ y₂ hy₂ a b ha hb hab]
    linear_combination γ * hab
  have hC_closed : IsClosed C := by
    have hCeq : C = ⋂ x : F, { u : F → ℝ | u x ≤ 0 } := by ext u; simp [C]
    rw [hCeq]
    exact isClosed_iInter fun x => isClosed_le (continuous_apply x) continuous_const
  have hC_cvx : Convex ℝ C := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb _ x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hu₁ x, hu₂ x]
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hu
    have hy' := hFcover hy
    rw [Set.mem_iUnion₂] at hy'
    rcases hy' with ⟨x, hxF, hxy⟩
    have hle := hu ⟨x, hxF⟩
    simp only [φ, Set.mem_setOf_eq] at hle hxy
    linarith
  -- Apply geometric Hahn–Banach separation between compact convex K and closed convex C.
  obtain ⟨f, s, tsep, hfK, hst, hfC⟩ :=
    geometric_hahn_banach_compact_closed hK_cvx hK_cmp hC_cvx hC_closed hdisj
  -- Represent the continuous linear functional f : (F → ℝ) →L[ℝ] ℝ by weights w x = f (Pi.single x 1).
  let w : F → ℝ := fun x => f (Pi.single x 1)
  have hf_eq : ∀ u : F → ℝ, f u = ∑ x : F, w x * u x := fun u => by
    have hu : u = ∑ x : F, u x • Pi.single x (1 : ℝ) := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h0C : (0 : F → ℝ) ∈ C := fun _ => le_rfl
  have ht_lt_0 : tsep < 0 := by simpa using hfC 0 h0C
  have hs_lt_0 : s < 0 := lt_trans hst ht_lt_0
  -- For every x : F, -t • Pi.single x 1 ∈ C for all t ≥ 0, so tsep < -t * w x, hence w x ≤ 0.
  have hw_nonpos : ∀ x : F, w x ≤ 0 := by
    intro x
    by_contra hpos
    push Not at hpos
    set t := (|tsep| + 1) / w x
    have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
    have hmem : (-t) • Pi.single x (1 : ℝ) ∈ C := by
      intro z
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> nlinarith
    have hlt := hfC _ hmem
    rw [map_smul, smul_eq_mul] at hlt
    have hval : (-t) * w x = -(|tsep| + 1) := by
      have hne : w x ≠ 0 := hpos.ne'
      dsimp only [t]
      field_simp [hne]
    rw [show f (Pi.single x 1) = w x from rfl, hval] at hlt
    linarith [neg_abs_le tsep]
  -- Let p x = -w x ≥ 0. Since f u < s < 0 on K, ∑ x, p x > 0!
  let p : F → ℝ := fun x => -w x
  have hp_nonneg : ∀ x : F, 0 ≤ p x := fun x => neg_nonneg.mpr (hw_nonpos x)
  have hsum_pos : 0 < ∑ x : F, p x := by
    obtain ⟨y, hy⟩ := hBne
    have hfy : f (φ y) < s := hfK (φ y) ⟨y, hy, rfl⟩
    rw [hf_eq] at hfy
    by_contra hle
    push Not at hle
    have hzero : ∀ x : F, p x = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hp_nonneg z)).mp
        (le_antisymm hle (Finset.sum_nonneg fun z _ => hp_nonneg z)) x (Finset.mem_univ x)
      exact this
    have hfz : ∑ x : F, w x * φ y x = 0 := Finset.sum_eq_zero fun x _ => by
      have : w x = 0 := by linarith [hzero x]
      simp [this]
    linarith
  -- Normalize λ x = p x / ∑ p, form x* = ∑ λ x • x.1 ∈ A.
  let lam : F → ℝ := fun x => p x / ∑ z : F, p z
  have hlam_nonneg : ∀ x : F, 0 ≤ lam x := fun x => div_nonneg (hp_nonneg x) hsum_pos.le
  have hlam_sum : ∑ x : F, lam x = 1 := by
    rw [← Finset.sum_div, div_self hsum_pos.ne']
  let xstar : Fin m → ℝ := ∑ x : F, lam x • x.1
  have hxstar_mem : xstar ∈ A :=
    hAcvx.sum_mem (fun x _ => hlam_nonneg x) hlam_sum (fun x _ => hFA x.1 x.2)
  -- Show by induction on Finset that L (∑ λ x • x.1) y = ∑ λ x * L x.1 y for all y ∈ B.
  have hL_sum : ∀ y ∈ B, L xstar y = ∑ x : F, lam x * L x.1 y := by
    intro y hy
    have haff : ∀ (s : Finset F) (c : F → ℝ),
        (∀ x ∈ s, 0 ≤ c x) → ∑ x ∈ s, c x = 1 →
        L (∑ x ∈ s, c x • x.1) y = ∑ x ∈ s, c x * L x.1 y := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => intro c _ h1; simp at h1
      | @insert a s ha ih =>
        intro c hc h1
        rw [Finset.sum_insert ha] at h1 ⊢
        rw [Finset.sum_insert ha]
        by_cases hs0 : ∑ x ∈ s, c x = 0
        · have hc0 : ∀ x ∈ s, c x = 0 := fun x hx =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => hc z (Finset.mem_insert_of_mem hz))).mp
              hs0 x hx
          have hca : c a = 1 := by linarith
          have hsum1 : ∑ x ∈ s, c x • x.1 = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hc0 x hx]
          have hsum2 : ∑ x ∈ s, c x * L x.1 y = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hc0 x hx]
          rw [hsum1, hsum2, hca, one_smul, add_zero, one_mul, add_zero]
        · have hs_pos : 0 < ∑ x ∈ s, c x :=
            lt_of_le_of_ne (Finset.sum_nonneg fun x hx => hc x (Finset.mem_insert_of_mem hx))
              (Ne.symm hs0)
          set S := ∑ x ∈ s, c x
          let c' : F → ℝ := fun x => c x / S
          have hc' : ∀ x ∈ s, 0 ≤ c' x := fun x hx =>
            div_nonneg (hc x (Finset.mem_insert_of_mem hx)) hs_pos.le
          have hc'1 : ∑ x ∈ s, c' x = 1 := by
            rw [← Finset.sum_div, div_self hs_pos.ne']
          have hx_s : ∑ x ∈ s, c' x • x.1 ∈ A :=
            hAcvx.sum_mem hc' hc'1 (fun x _ => hFA x.1 x.2)
          have hrew : ∑ x ∈ s, c x • x.1 = S • ∑ x ∈ s, c' x • x.1 := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
          rw [hrew, hL_affL y hy a.1 (hFA a.1 a.2) _ hx_s (c a) S (hc a (Finset.mem_insert_self a s))
            hs_pos.le h1, ih c' hc' hc'1, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [c']
          field_simp [hs_pos.ne']
    exact haff Finset.univ lam (fun x _ => hlam_nonneg x) hlam_sum
  -- For every y ∈ B, L xstar y > γ, hence sInf { L xstar y | y ∈ B } ≥ γ.
  have hge_y : ∀ y ∈ B, γ ≤ L xstar y := by
    intro y hy
    have hfy : f (φ y) < s := hfK (φ y) ⟨y, hy, rfl⟩
    rw [hf_eq] at hfy
    have hpos_sum : 0 < ∑ x : F, p x * (L x.1 y - γ) := by
      have : ∑ x : F, p x * (L x.1 y - γ) = -∑ x : F, w x * φ y x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [p, φ]; ring
      linarith
    have hdiv : 0 < ∑ x : F, lam x * (L x.1 y - γ) := by
      have : ∑ x : F, lam x * (L x.1 y - γ) = (∑ x : F, p x * (L x.1 y - γ)) / ∑ z : F, p z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [lam]; ring
      rw [this]
      exact div_pos hpos_sum hsum_pos
    rw [hL_sum y hy]
    have hexp : ∑ x : F, lam x * (L x.1 y - γ) = (∑ x : F, lam x * L x.1 y) - γ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
    linarith
  have hinf_ge : γ ≤ sInf { L xstar y | y ∈ B } := by
    refine le_csInf (let ⟨y, hy⟩ := hBne; ⟨_, y, hy, rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hge_y y hy
  have hLHS_bdd : BddAbove { sInf { L x y | y ∈ B } | x ∈ A } := by
    obtain ⟨y₀, hy₀⟩ := hBne
    exact ⟨sSup { L x' y₀ | x' ∈ A }, by rintro _ ⟨x, hx, rfl⟩; exact hweak x hx y₀ hy₀⟩
  exact le_trans hinf_ge (le_csSup hLHS_bdd ⟨xstar, hxstar_mem, rfl⟩)

end InfoTheory.PaperProofs.FourSourceEntropyBinning
