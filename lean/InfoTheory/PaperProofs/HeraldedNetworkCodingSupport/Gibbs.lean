import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import InfoTheory.Bridge.CoverThomas

/-!
# Heralded network coding: the Gibbs–Markov principle

For a heralded restriction `H`, the catalyst-conditional entropy profile of its Gibbs measure
(`Net.profile H hq`) is a polymatroid with wire caps `log D`, message caps `log q`, joint message
entropy at least `a log q - log r`, and it satisfies the Markov equality across every vertex
bipartition (`profileProps`).

The proof uses a small toolkit on pushforwards of finite distributions:
* functional dependence on the support gives entropy inequalities (`ent_le_of_det`);
* factorization of a law on a "rectangle" gives conditional independence
  (`condMutualInfo_eq_zero_of_factor`, `ent_CI_of_rect`);
* a law that is constant on its support has entropy `log` of the support size.
-/

open scoped BigOperators
open Finset InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.Gibbs

/-! ### General toolkit on finite distributions -/

section General

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

lemma probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

open Classical in
lemma map_pmf (P : ProbDist Ω) (f : Ω → α) (a : α) :
    (P.map f).pmf a = ∑ ω, if f ω = a then P.pmf ω else 0 := by
  unfold ProbDist.map; convert rfl

lemma map_congr_support (P : ProbDist Ω) {f g : Ω → α}
    (h : ∀ ω, P.pmf ω ≠ 0 → f ω = g ω) : P.map f = P.map g := by
  classical
  apply probDist_ext; intro a
  rw [map_pmf, map_pmf]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hω : P.pmf ω = 0
  · simp [hω]
  · rw [h ω hω]

lemma nonempty_of_probDist (P : ProbDist Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.sum_one
  simp at this

/-- `f` determines `g` on the support of `P`. -/
def Determines (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : Prop :=
  ∀ ω ω', P.pmf ω ≠ 0 → P.pmf ω' ≠ 0 → f ω = f ω' → g ω = g ω'

theorem ent_le_of_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Determines P f g) :
    shannonEntropy (P.map g) ≤ shannonEntropy (P.map f) := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_probDist P
  let φ : α → β := fun a =>
    if hx : ∃ ω, f ω = a ∧ P.pmf ω ≠ 0 then g hx.choose else g ω₀
  have hφ : ∀ ω, P.pmf ω ≠ 0 → g ω = φ (f ω) := by
    intro ω hω
    have hx : ∃ ω', f ω' = f ω ∧ P.pmf ω' ≠ 0 := ⟨ω, rfl, hω⟩
    simp only [φ, dif_pos hx]
    exact h ω _ hω hx.choose_spec.2 hx.choose_spec.1.symm
  rw [map_congr_support P hφ]
  have : P.map (fun ω => φ (f ω)) = (P.map f).map φ := (map_comp_eq P f φ).symm
  rw [this]
  exact shannonEntropy_map_le φ _

theorem ent_eq_of_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h₁ : Determines P f g)
    (h₂ : Determines P g f) : shannonEntropy (P.map f) = shannonEntropy (P.map g) :=
  le_antisymm (ent_le_of_det P g f h₂) (ent_le_of_det P f g h₁)

/-- Global version: the kernels of `f` and `g` agree. -/
theorem ent_eq_of_ker (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω ω', f ω = f ω' ↔ g ω = g ω') : shannonEntropy (P.map f) = shannonEntropy (P.map g) :=
  ent_eq_of_det P f g (fun ω ω' _ _ e => (h ω ω').1 e) (fun ω ω' _ _ e => (h ω ω').2 e)

lemma snd_map_pair (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    (P.map (fun ω => (f ω, g ω))).snd = P.map g := by
  classical
  apply probDist_ext; intro b
  show ∑ a, (P.map (fun ω => (f ω, g ω))).pmf (a, b) = _
  simp_rw [map_pmf]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hb : g ω = b
  · simp [hb]
  · simp [hb]

/-- `H(f, g) - H(g) ≤ log |α|`. -/
theorem ent_pair_sub_le [Nonempty α] (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    shannonEntropy (P.map (fun ω => (f ω, g ω))) - shannonEntropy (P.map g) ≤
      log2 (Fintype.card α : ℝ) := by
  have := condEntropy_le_log2_card (P.map (fun ω => (f ω, g ω)))
  unfold condEntropy at this
  rwa [snd_map_pair] at this

/-- A law that is constant (`c`) on a finite set `T` and zero off it has entropy `log |T|`. -/
theorem ent_of_const_on (P : ProbDist α) (T : Finset α) (c : ℝ)
    (hT : ∀ a ∈ T, P.pmf a = c) (h0 : ∀ a ∉ T, P.pmf a = 0) :
    shannonEntropy P = log2 (T.card : ℝ) := by
  classical
  have hsum : c * T.card = 1 := by
    rw [← P.sum_one, ← Finset.sum_subset (Finset.subset_univ T) (fun a _ ha => h0 a ha)]
    rw [Finset.sum_congr rfl hT]; simp [mul_comm]
  have hc : 0 < c := by
    rcases lt_trichotomy c 0 with h | h | h
    · exfalso
      have : c * (T.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      linarith
    · rw [h] at hsum; simp at hsum
    · exact h
  have hterm : ∀ a, negPLogP (P.pmf a) = P.pmf a * (-log2 c) := by
    intro a
    by_cases ha : a ∈ T
    · rw [hT a ha]; simp [negPLogP, not_le.mpr hc]
    · rw [h0 a ha]; simp [negPLogP]
  unfold shannonEntropy
  simp_rw [hterm]
  rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hcard : (T.card : ℝ) = c⁻¹ := by
    rw [eq_inv_iff_mul_eq_one₀ hc.ne', mul_comm]; exact hsum
  rw [hcard]
  unfold log2; rw [Real.log_inv]; ring

lemma map_pmf_three_fst (P : ProbDist (α × β × γ)) (x : α) (z : γ) :
    (P.map (fun t => (t.1, t.2.2))).pmf (x, z) = ∑ y, P.pmf (x, y, z) := by
  classical
  rw [map_pmf, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single z]
    · simp
    · intro z' hz; simp [hz]
  · intro x' hx
    exact Finset.sum_eq_zero fun p _ => by simp [hx]

lemma map_pmf_three_snd (P : ProbDist (α × β × γ)) (y : β) (z : γ) :
    (P.map (fun t => (t.2.1, t.2.2))).pmf (y, z) = ∑ x, P.pmf (x, y, z) := by
  classical
  rw [map_pmf, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single y]
  · rw [Fintype.sum_eq_single z]
    · simp
    · intro z' hz; simp [hz]
  · intro y' hy
    exact Finset.sum_eq_zero fun p _ => by simp [hy]

lemma map_pmf_three_z (P : ProbDist (α × β × γ)) (z : γ) :
    (P.map (fun t => t.2.2)).pmf z = ∑ x, ∑ y, P.pmf (x, y, z) := by
  classical
  rw [map_pmf, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single z]
  · simp
  · intro z' hz; simp [hz]

/-- Factorization implies conditional independence (Lauritzen, *Graphical Models*, Prop. 3.8). -/
theorem condMutualInfo_eq_zero_of_factor (P : ProbDist (α × β × γ)) (F : α → γ → ℝ)
    (G : β → γ → ℝ) (hP : ∀ x y z, P.pmf (x, y, z) = F x z * G y z) : condMutualInfo P = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  apply probDist_ext
  rintro ⟨x, y, z⟩
  have hxz := map_pmf_three_fst P x z
  have hyz := map_pmf_three_snd P y z
  have hz := map_pmf_three_z P z
  simp only [condIndepDist]
  rw [hxz, hyz, hz]
  simp_rw [hP]
  split_ifs with h0
  · -- the slice has zero mass
    have hle : P.pmf (x, y, z) ≤ ∑ x', ∑ y', P.pmf (x', y', z) := by
      calc P.pmf (x, y, z) ≤ ∑ y', P.pmf (x, y', z) :=
            Finset.single_le_sum (f := fun y' => P.pmf (x, y', z)) (fun _ _ => P.nonneg _)
              (Finset.mem_univ y)
        _ ≤ ∑ x', ∑ y', P.pmf (x', y', z) :=
            Finset.single_le_sum (f := fun x' => ∑ y', P.pmf (x', y', z))
              (fun _ _ => Finset.sum_nonneg fun _ _ => P.nonneg _) (Finset.mem_univ x)
    simp_rw [hP] at hle
    have := P.nonneg (x, y, z)
    rw [hP] at this
    linarith
  · have hfac : ∑ x', ∑ y', F x' z * G y' z = (∑ x', F x' z) * ∑ y', G y' z := by
      rw [Finset.sum_mul_sum]
    rw [hfac] at h0 ⊢
    have hF : (∑ x', F x' z) ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hG : (∑ y', G y' z) ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    field_simp

/-- Conditional independence for a factorizing law whose coordinate map has rectangular range. -/
theorem ent_CI_of_rect (P : ProbDist Ω) (fX : Ω → α) (fY : Ω → β) (fZ : Ω → γ)
    (hinj : ∀ ω ω', fX ω = fX ω' → fY ω = fY ω' → fZ ω = fZ ω' → ω = ω')
    (hrect : ∀ ω₁ ω₂, ∃ ω, fX ω = fX ω₁ ∧ fY ω = fY ω₂ ∧ fZ ω = fZ ω₁)
    (F G : Ω → ℝ) (hFG : ∀ ω, P.pmf ω = F ω * G ω)
    (hF : ∀ ω ω', fX ω = fX ω' → fZ ω = fZ ω' → F ω = F ω')
    (hG : ∀ ω ω', fY ω = fY ω' → fZ ω = fZ ω' → G ω = G ω') :
    shannonEntropy (P.map fun ω => (fX ω, fZ ω)) + shannonEntropy (P.map fun ω => (fY ω, fZ ω)) =
      shannonEntropy (P.map fun ω => (fX ω, fY ω, fZ ω)) + shannonEntropy (P.map fZ) := by
  classical
  let Q := P.map fun ω => (fX ω, fY ω, fZ ω)
  let F' : α → γ → ℝ := fun x z =>
    if h : ∃ ω, fX ω = x ∧ fZ ω = z then F h.choose else 0
  let G' : β → γ → ℝ := fun y z =>
    if h : ∃ ω, fY ω = y ∧ fZ ω = z then G h.choose else 0
  have hQ : ∀ x y z, Q.pmf (x, y, z) = F' x z * G' y z := by
    intro x y z
    show (P.map fun ω => (fX ω, fY ω, fZ ω)).pmf (x, y, z) = _
    rw [map_pmf]
    by_cases hex : ∃ ω₀, fX ω₀ = x ∧ fY ω₀ = y ∧ fZ ω₀ = z
    · obtain ⟨ω₀, hx, hy, hz⟩ := hex
      rw [Fintype.sum_eq_single ω₀]
      · have h1 : ∃ ω, fX ω = x ∧ fZ ω = z := ⟨ω₀, hx, hz⟩
        have h2 : ∃ ω, fY ω = y ∧ fZ ω = z := ⟨ω₀, hy, hz⟩
        simp only [hx, hy, hz, if_true, F', G', dif_pos h1, dif_pos h2, hFG]
        congr 1
        · exact hF _ _ (hx.trans h1.choose_spec.1.symm) (hz.trans h1.choose_spec.2.symm)
        · exact hG _ _ (hy.trans h2.choose_spec.1.symm) (hz.trans h2.choose_spec.2.symm)
      · intro ω hω
        rw [if_neg]
        intro he
        simp only [Prod.mk.injEq] at he
        exact hω (hinj _ _ (he.1.trans hx.symm) (he.2.1.trans hy.symm) (he.2.2.trans hz.symm))
    · rw [Finset.sum_eq_zero]
      · simp only [F', G']
        split_ifs with h1 h2
        · exfalso
          obtain ⟨ω, h₁, h₂, h₃⟩ := hrect h1.choose h2.choose
          exact hex ⟨ω, h₁.trans h1.choose_spec.1, h₂.trans h2.choose_spec.1,
            h₃.trans h1.choose_spec.2⟩
        · simp
        · simp
        · simp
      · intro ω _
        rw [if_neg]
        intro he
        simp only [Prod.mk.injEq] at he
        exact hex ⟨ω, he.1, he.2.1, he.2.2⟩
  have hci := condMutualInfo_eq_zero_of_factor Q F' G' hQ
  unfold condMutualInfo at hci
  dsimp only at hci
  have e1 : Q.map (fun t => (t.1, t.2.2)) = P.map fun ω => (fX ω, fZ ω) := map_comp_eq _ _ _
  have e2 : Q.map (fun t => (t.2.1, t.2.2)) = P.map fun ω => (fY ω, fZ ω) := map_comp_eq _ _ _
  have e3 : Q.map (fun t => t.2.2) = P.map fZ := map_comp_eq _ _ _
  rw [e1, e2, e3] at hci
  linarith

end General

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Gibbs
