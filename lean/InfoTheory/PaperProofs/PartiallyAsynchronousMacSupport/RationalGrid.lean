import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterExact2
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalShortInformation

/-! Rational lower approximations for the finite dyadic grids in the multi-letter ray formula. -/

open scoped BigOperators Topology
open Filter InfoTheory InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
variable [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
variable [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private theorem dyadicCounts_nonempty_for_evaluation (A : Type)
    [Fintype A] [DecidableEq A] [Nonempty A] (N : ℕ) : (dyadicCounts A N).Nonempty := by
  classical
  let a₀ : A := Classical.arbitrary A
  let f : A → ℕ := fun a => if a = a₀ then 2 ^ N else 0
  refine ⟨f, ?_⟩
  rw [dyadicCounts, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun a => ?_, by simp [f]⟩
  rw [Finset.mem_range]
  dsimp only [f]
  have hpow := Nat.two_pow_pos N
  split_ifs <;> omega

private def dyadicRational {A : Type} (N : ℕ) (f : A → ℕ) (a : A) : ℚ :=
  (f a : ℚ) / (2 : ℚ) ^ N

private theorem dyadicRational_cast {A : Type} [Fintype A] (N : ℕ) (f : A → ℕ)
    (hf : ∑ a, f a = 2 ^ N) (a : A) :
    (dyadicRational N f a : ℝ) = (dyadicProbDist N f hf).pmf a := by
  simp [dyadicRational, dyadicProbDist]

private theorem dyadicRational_membership {A : Type} [Fintype A] [DecidableEq A]
    {N : ℕ} {f : A → ℕ} (hf : f ∈ dyadicCounts A N) :
    dyadicProbDist N f (Finset.mem_filter.mp hf).2 ∈ dyadicProbDists A N := by
  classical
  exact Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩

private theorem exists_dyadic_counts {A : Type} [Fintype A] [DecidableEq A]
    {N : ℕ} {P : ProbDist A} (hP : P ∈ dyadicProbDists A N) :
    ∃ (f : A → ℕ) (hf : f ∈ dyadicCounts A N),
      P = dyadicProbDist N f (Finset.mem_filter.mp hf).2 := by
  classical
  obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hP
  exact ⟨f, hf, rfl⟩

/-- Exact rational lower evaluation of the grid at length `k * b`. -/
def rationalGridAtK (w : X₁ × X₂ → Y → ℚ) (a b : ℕ) (hab : a < b) (w₁ w₂ : ℚ)
    (N k : ℕ) (hk : 1 ≤ k) : ℚ :=
  let hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  let G := dyadicCounts (Fin (k * b) → X₁) N ×ˢ dyadicCounts (Fin (k * b) → X₂) N
  let hG := (dyadicCounts_nonempty_for_evaluation (Fin (k * b) → X₁) N).product
    (dyadicCounts_nonempty_for_evaluation (Fin (k * b) → X₂) N)
  let eval (f : ((Fin (k * b) → X₁) → ℕ) × ((Fin (k * b) → X₂) → ℕ)) :=
    rationalShortRateLower (N + 1) w (dyadicRational N f.1) (dyadicRational N f.2) hd w₁ w₂
  (G.image eval).max' (hG.image eval)

theorem rationalGridAtK_bounds
    (W : MACChannel X₁ X₂ Y) (w : X₁ × X₂ → Y → ℚ) (hW : ∀ x y, (w x y : ℝ) = W.trans x y)
    (a b : ℕ) (hab : a < b) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (N k : ℕ) (hk : 1 ≤ k) :
    let G := multiLetterGridAtK W a b hab (w₁ : ℝ) (w₂ : ℝ) N k hk
    let L := rationalGridAtK w a b hab w₁ w₂ N k hk
    G - 8 / ((N + 1 : ℕ) * min (w₁ : ℝ) (w₂ : ℝ)) ≤ (L : ℝ) ∧ (L : ℝ) ≤ G := by
  classical
  let hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  let L (f : (Fin (k * b) → X₁) → ℕ) (g : (Fin (k * b) → X₂) → ℕ) :=
    rationalShortRateLower (N + 1) w (dyadicRational N f) (dyadicRational N g) hd w₁ w₂
  let G := dyadicCounts (Fin (k * b) → X₁) N ×ˢ dyadicCounts (Fin (k * b) → X₂) N
  have hG : G.Nonempty := (dyadicCounts_nonempty_for_evaluation (Fin (k * b) → X₁) N).product
    (dyadicCounts_nonempty_for_evaluation (Fin (k * b) → X₂) N)
  let M := G.image (fun fg => L fg.1 fg.2)
  have hM : M.Nonempty := hG.image _
  have hgrid : rationalGridAtK w a b hab w₁ w₂ N k hk = M.max' hM := rfl
  have hlocal {f : (Fin (k * b) → X₁) → ℕ} {g : (Fin (k * b) → X₂) → ℕ}
      (hf : f ∈ dyadicCounts (Fin (k * b) → X₁) N) (hg : g ∈ dyadicCounts (Fin (k * b) → X₂) N) :=
    rationalShortRateLower_bounds W
      (dyadicProbDist N f (Finset.mem_filter.mp hf).2) (dyadicProbDist N g (Finset.mem_filter.mp hg).2)
      w (dyadicRational N f) (dyadicRational N g) hW
      (dyadicRational_cast N f _) (dyadicRational_cast N g _) (Nat.succ_pos N) hd hw₁ hw₂
  constructor
  · dsimp only [multiLetterGridAtK]
    rw [sub_le_iff_le_add]
    apply Finset.max'_le
    intro x hx
    obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hPQ
    obtain ⟨f, hf, rfl⟩ := exists_dyadic_counts hP
    obtain ⟨g, hg, rfl⟩ := exists_dyadic_counts hQ
    have hb := (hlocal hf hg).1
    have hfg : (f, g) ∈ G := Finset.mem_product.mpr ⟨hf, hg⟩
    have hleQ : L f g ≤ M.max' hM :=
      Finset.le_max' M _ (Finset.mem_image.mpr ⟨(f, g), hfg, rfl⟩)
    have hle : (L f g : ℝ) ≤ (rationalGridAtK w a b hab w₁ w₂ N k hk : ℝ) := by
      rw [hgrid]
      exact Rat.cast_le.mpr hleQ
    exact sub_le_iff_le_add.mp (hb.trans hle)
  · rw [hgrid]
    obtain ⟨⟨f, g⟩, hfg, heq⟩ := Finset.mem_image.mp (Finset.max'_mem M hM)
    rw [← heq]
    obtain ⟨hf, hg⟩ := Finset.mem_product.mp hfg
    apply (hlocal hf hg).2.trans
    unfold multiLetterGridAtK
    apply Finset.le_max'
    exact Finset.mem_image.mpr
      ⟨⟨_, _⟩, Finset.mem_product.mpr ⟨dyadicRational_membership hf, dyadicRational_membership hg⟩, rfl⟩

/-- Stage `N` examines all lengths `b, 2b, …, (N+1)b` on the denominator-`2^N` grid. -/
def rationalGridStage (w : X₁ × X₂ → Y → ℚ) (a b : ℕ) (hab : a < b) (w₁ w₂ : ℚ)
    (N : ℕ) : ℚ :=
  ((Finset.univ : Finset (Fin (N + 1))).sup' Finset.univ_nonempty fun k =>
    rationalGridAtK w a b hab w₁ w₂ N (k.val + 1) (Nat.succ_pos k.val))

theorem rationalGridStage_bounds
    (W : MACChannel X₁ X₂ Y) (w : X₁ × X₂ → Y → ℚ) (hW : ∀ x y, (w x y : ℝ) = W.trans x y)
    (a b : ℕ) (hab : a < b) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (N : ℕ) :
    let G := multiLetterGridLower W a b hab (w₁ : ℝ) (w₂ : ℝ) N
    let L := rationalGridStage w a b hab w₁ w₂ N
    G - 8 / ((N + 1 : ℕ) * min (w₁ : ℝ) (w₂ : ℝ)) ≤ (L : ℝ) ∧ (L : ℝ) ≤ G := by
  classical
  constructor
  · dsimp only [multiLetterGridLower]
    rw [sub_le_iff_le_add]
    apply Finset.max'_le
    intro x hx
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    let i : Fin (N + 1) := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    have hle : (rationalGridAtK w a b hab w₁ w₂ N k hk₁ : ℝ) ≤
        (rationalGridStage w a b hab w₁ w₂ N : ℝ) := by
      have hi_le : (rationalGridAtK w a b hab w₁ w₂ N (i.val + 1) (Nat.succ_pos i.val) : ℝ) ≤
          (rationalGridStage w a b hab w₁ w₂ N : ℝ) := by
        apply Rat.cast_le.mpr
        unfold rationalGridStage
        exact Finset.le_sup'
          (fun j : Fin (N + 1) => rationalGridAtK w a b hab w₁ w₂ N (j.val + 1) (Nat.succ_pos j.val))
          (Finset.mem_univ i)
      simpa only [hi] using hi_le
    exact sub_le_iff_le_add.mp ((rationalGridAtK_bounds W w hW a b hab hw₁ hw₂ N k hk₁).1.trans hle)
  · unfold rationalGridStage
    obtain ⟨i, _, heq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (N + 1))).Nonempty)
        (fun k => rationalGridAtK w a b hab w₁ w₂ N (k.val + 1) (Nat.succ_pos k.val))
    rw [heq]
    apply (rationalGridAtK_bounds W w hW a b hab hw₁ hw₂ N _ (Nat.succ_pos i.val)).2.trans
    unfold multiLetterGridLower
    apply Finset.le_max'
    exact Finset.mem_image.mpr
      ⟨⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩


/-- Running maximum of the executable rational stage bounds. -/
def rationalGridLowerSequence (w : X₁ × X₂ → Y → ℚ) (a b : ℕ) (hab : a < b) (w₁ w₂ : ℚ) :
    ℕ → ℚ
  | 0 => rationalGridStage w a b hab w₁ w₂ 0
  | N + 1 => max (rationalGridLowerSequence w a b hab w₁ w₂ N) (rationalGridStage w a b hab w₁ w₂ (N + 1))

/-- The explicit finite-search rational sequence tends monotonically to the operational ray. -/
theorem theorem1_rational_grid_lower_sequence (hmc : McDiarmid1989Input)
    (W : MACChannel X₁ X₂ Y) (w : X₁ × X₂ → Y → ℚ) (hW : ∀ x y, (w x y : ℝ) = W.trans x y)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let c := partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) (w₁ : ℝ) (w₂ : ℝ)
    let q := rationalGridLowerSequence w a b hab w₁ w₂
    Monotone q ∧ (∀ N, (q N : ℝ) ≤ c) ∧ Tendsto (fun N => (q N : ℝ)) atTop (𝓝 c) := by
  let c := partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) (w₁ : ℝ) (w₂ : ℝ)
  let q := rationalGridLowerSequence w a b hab w₁ w₂
  let G := multiLetterGridLower W a b hab (w₁ : ℝ) (w₂ : ℝ)
  let L := rationalGridStage w a b hab w₁ w₂
  have hw₁R : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast hw₁
  have hw₂R : (0 : ℝ) < (w₂ : ℝ) := by exact_mod_cast hw₂
  obtain ⟨_, hG_upper, hG_lim, _⟩ := theorem1_lower_semicomputable hmc W a b ha hab hw₁R hw₂R
  have hN : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hδ : Tendsto (fun N : ℕ => 8 / ((N + 1 : ℕ) * min (w₁ : ℝ) (w₂ : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hN.atTop_mul_const (lt_min hw₁R hw₂R))
  have hstage N := rationalGridStage_bounds W w hW a b hab hw₁ hw₂ N
  have hL_upper (N : ℕ) : (L N : ℝ) ≤ c := (hstage N).2.trans (hG_upper N)
  have hq_upper (N : ℕ) : (q N : ℝ) ≤ c := by
    induction N with
    | zero => exact hL_upper 0
    | succ N hN =>
        change (↑(max (q N) (L (N + 1))) : ℝ) ≤ c
        rw [Rat.cast_max]
        exact max_le hN (hL_upper _)
  refine ⟨monotone_nat_of_le_succ (fun N => le_max_left _ _), hq_upper, ?_⟩
  have hlow : ∀ N : ℕ, G N - 8 / ((N + 1 : ℕ) * min (w₁ : ℝ) (w₂ : ℝ)) ≤ (q N : ℝ) := by
    intro N
    apply (hstage N).1.trans
    cases N with
    | zero => exact le_rfl
    | succ N => exact_mod_cast (le_max_right (q N) (L (N + 1)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hG_lim.sub hδ) tendsto_const_nhds hlow hq_upper

open Lean Elab Command in
run_cmd do
  for decl in #[``rationalGridAtK_bounds, ``rationalGridStage_bounds, ``theorem1_rational_grid_lower_sequence] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
