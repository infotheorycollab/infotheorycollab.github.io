import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Proposition 1: Asymmetric Tripartite Vandermonde Lift

Formalizes Proposition 1 (and Table 2 / eq. (6)) of `main.tex`:
Given a finite discrete random triple `(X, Y, Z)` satisfying:
1. Triangle property on supports,
2. Pairwise determination `H(Z | X, Y) = H(Y | X, Z) = H(X | Y, Z) = 0`,
3. Endpoint symmetry `H(X) = H(Y) = r`,
an integer color-degree bound `s ≥ 2`, and a prime power `q ≥ |supp(Z)| + 2s`,
there exists a four-variable entropic vector `h ∈ Γ*_4` matching every entry of Table 2,
with `P = 4p`, `I(C;D) = 2r - e`, `V = 2a - r - 3p + log₂(1 - 1/q)`, `H = N + e + T`,
and recovering the five-parameter profile when `r = a = m`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton

open InfoTheory
open InfoTheory.Solutions.EntropyRegionSupport

/-! ### Support and pairwise-determination helpers -/

/-- Support of a `ProbDist α` as a `Finset α`. -/
noncomputable def probSupp {α : Type*} [Fintype α] (P : ProbDist α) : Finset α := by
  classical exact Finset.univ.filter fun a => 0 < P.pmf a

lemma mem_probSupp_iff {α : Type*} [Fintype α] (P : ProbDist α) (a : α) :
    a ∈ probSupp P ↔ 0 < P.pmf a := by
  classical simp [probSupp]

lemma probSupp_map_iff {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (b : β) :
    b ∈ probSupp (P.map f) ↔ ∃ a ∈ probSupp P, f a = b := by
  classical
  simp only [mem_probSupp_iff, ProbDist.map]
  constructor
  · intro hpos
    by_contra hnone
    push_neg at hnone
    have hzero : (∑ a : α, if f a = b then P.pmf a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      split_ifs with hfa
      · have hle : P.pmf a ≤ 0 := by
          by_contra hlt; push Not at hlt
          exact hnone a hlt hfa
        exact le_antisymm hle (P.nonneg a)
      · rfl
    linarith
  · rintro ⟨a, ha, rfl⟩
    have hle : P.pmf a ≤ ∑ a' : α, if f a' = f a then P.pmf a' else 0 := by
      have := Finset.single_le_sum (f := fun a' => if f a' = f a then P.pmf a' else 0)
        (fun a' _ => by split_ifs; exact P.nonneg a'; exact le_rfl) (Finset.mem_univ a)
      simpa using this
    linarith

lemma shannonEntropy_eq_ent {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P = EntropyOperations.ent P.pmf := by
  unfold shannonEntropy EntropyOperations.ent
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact LTSBridge.negPLogP_eq (P.nonneg a)

lemma shannonEntropy_map_eq_obs {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) :
    shannonEntropy (P.map f) = EntropyOperations.obs P.pmf f := by
  rw [shannonEntropy_eq_ent]
  rfl

/-- Data-processing / zero conditional entropy implies injectivity on support:
if `H(f(X)) = H(X)`, then `f` is injective on `supp(X)`. -/
lemma injOn_supp_of_shannonEntropy_map_eq {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β)
    (heq : shannonEntropy (P.map f) = shannonEntropy P) :
    ∀ a₁ ∈ probSupp P, ∀ a₂ ∈ probSupp P, f a₁ = f a₂ → a₁ = a₂ := by
  classical
  intro a₁ ha₁ a₂ ha₂ hfeq
  by_contra hne
  rw [mem_probSupp_iff] at ha₁ ha₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For every b, negPLogP (P.map f b) ≤ ∑_{a : f a = b} negPLogP (P a),
  -- with strict inequality at b = f a₁.
  have hle_fiber : ∀ b : β,
      negPLogP ((P.map f).pmf b) ≤
        ∑ a ∈ Finset.univ.filter (fun a => f a = b), negPLogP (P.pmf a) := by
    intro b
    set S := Finset.univ.filter (fun a => f a = b)
    have hsum : (P.map f).pmf b = ∑ a ∈ S, P.pmf a := by
      simp [ProbDist.map, S, Finset.sum_filter]
    rw [hsum]
    by_cases hSpos : 0 < ∑ a ∈ S, P.pmf a
    · rw [negPLogP, if_neg (not_le.mpr hSpos)]
      have h1 : -(∑ a ∈ S, P.pmf a) * log2 (∑ a ∈ S, P.pmf a) =
          ∑ a ∈ S, (-P.pmf a * log2 (∑ a' ∈ S, P.pmf a')) := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [h1]
      apply Finset.sum_le_sum
      intro a ha
      by_cases hpa : P.pmf a ≤ 0
      · have hp0 : P.pmf a = 0 := le_antisymm hpa (P.nonneg a)
        simp [negPLogP, hp0]
      · push_neg at hpa
        rw [negPLogP, if_neg (not_le.mpr hpa)]
        have hale : P.pmf a ≤ ∑ a' ∈ S, P.pmf a' :=
          Finset.single_le_sum (fun a' _ => P.nonneg a') ha
        have hlogle : log2 (P.pmf a) ≤ log2 (∑ a' ∈ S, P.pmf a') :=
          div_le_div_of_nonneg_right (Real.log_le_log hpa hale) hlog2.le
        nlinarith
    · have hS0 : ∑ a ∈ S, P.pmf a = 0 :=
        le_antisymm (not_lt.mp hSpos) (Finset.sum_nonneg fun a _ => P.nonneg a)
      rw [hS0, negPLogP, if_pos le_rfl]
      apply Finset.sum_nonneg
      intro a ha
      have hpa0 : P.pmf a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => P.nonneg a')).mp hS0 a ha
      simp [negPLogP, hpa0]
  have hlt_fiber : negPLogP ((P.map f).pmf (f a₁)) <
      ∑ a ∈ Finset.univ.filter (fun a => f a = f a₁), negPLogP (P.pmf a) := by
    set S := Finset.univ.filter (fun a => f a = f a₁)
    have hsum : (P.map f).pmf (f a₁) = ∑ a ∈ S, P.pmf a := by
      simp [ProbDist.map, S, Finset.sum_filter]
    have ha₁S : a₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have ha₂S : a₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq.symm⟩
    have h12le : P.pmf a₁ + P.pmf a₂ ≤ ∑ a ∈ S, P.pmf a := by
      have hsub : ({a₁, a₂} : Finset α) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => P.nonneg a)
      simpa [Finset.sum_pair hne] using this
    have hSpos : 0 < ∑ a ∈ S, P.pmf a := by linarith
    rw [hsum, negPLogP, if_neg (not_le.mpr hSpos)]
    have h1 : -(∑ a ∈ S, P.pmf a) * log2 (∑ a ∈ S, P.pmf a) =
        ∑ a ∈ S, (-P.pmf a * log2 (∑ a' ∈ S, P.pmf a')) := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [h1]
    apply Finset.sum_lt_sum
    · intro a ha
      by_cases hpa : P.pmf a ≤ 0
      · have hp0 : P.pmf a = 0 := le_antisymm hpa (P.nonneg a)
        simp [negPLogP, hp0]
      · push_neg at hpa
        rw [negPLogP, if_neg (not_le.mpr hpa)]
        have hale : P.pmf a ≤ ∑ a' ∈ S, P.pmf a' :=
          Finset.single_le_sum (fun a' _ => P.nonneg a') ha
        have hlogle : log2 (P.pmf a) ≤ log2 (∑ a' ∈ S, P.pmf a') :=
          div_le_div_of_nonneg_right (Real.log_le_log hpa hale) hlog2.le
        nlinarith
    · refine ⟨a₁, ha₁S, ?_⟩
      rw [negPLogP, if_neg (not_le.mpr ha₁)]
      have hlt : P.pmf a₁ < ∑ a' ∈ S, P.pmf a' := by linarith
      have hloglt : log2 (P.pmf a₁) < log2 (∑ a' ∈ S, P.pmf a') :=
        div_lt_div_of_pos_right (Real.log_lt_log ha₁ hlt) hlog2
      nlinarith
  have hsum_lt : shannonEntropy (P.map f) < shannonEntropy P := by
    unfold shannonEntropy
    calc
      ∑ b : β, negPLogP ((P.map f).pmf b)
          < ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), negPLogP (P.pmf a) :=
        Finset.sum_lt_sum (fun b _ => hle_fiber b) ⟨f a₁, Finset.mem_univ _, hlt_fiber⟩
      _ = ∑ a : α, negPLogP (P.pmf a) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  linarith

/-! ### Uniform fiber-entropy lemma -/

open Classical in
/-- General uniform-fiber entropy identity:
If `Ω₁` has distribution `P` and `Ω₂` is uniform, and `f : Ω₁ × Ω₂ → Y` is a map such that
on `supp(P) × Ω₂`:
1. `f(ω₁, ω₂)` determines `g(ω₁)` (for some `g : Ω₁ → U`),
2. the image `{f(ω₁, ω₂) : ω₂ ∈ Ω₂}` depends only on `g(ω₁)`,
3. every fiber `{ω₂' : f(ω₁, ω₂') = f(ω₁, ω₂)}` has constant cardinality `F > 0`,
then `H(f(X₁, X₂)) = H(g(X₁)) + log₂(|Ω₂| / F)`. -/
lemma shannonEntropy_uniform_fiber {Ω₁ Ω₂ U Y : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂] [Fintype U] [Fintype Y]
    (P : ProbDist Ω₁) (f : Ω₁ × Ω₂ → Y) (g : Ω₁ → U) (F : ℕ) (hF : 0 < F)
    (hdet : ∀ ω₁ ∈ probSupp P, ∀ ω₁' ∈ probSupp P, ∀ ω₂ ω₂',
      f (ω₁, ω₂) = f (ω₁', ω₂') → g ω₁ = g ω₁')
    (himg : ∀ ω₁ ∈ probSupp P, ∀ ω₁' ∈ probSupp P, g ω₁ = g ω₁' →
      Finset.univ.image (fun ω₂ => f (ω₁, ω₂)) = Finset.univ.image (fun ω₂ => f (ω₁', ω₂)))
    (hfib : ∀ ω₁ ∈ probSupp P, ∀ ω₂ : Ω₂,
      (Finset.univ.filter fun ω₂' : Ω₂ => f (ω₁, ω₂') = f (ω₁, ω₂)).card = F) :
    shannonEntropy ((P.prod ProbDist.uniform).map f) =
      shannonEntropy (P.map g) + log2 ((Fintype.card Ω₂ : ℝ) / (F : ℝ)) := by
  classical
  set N2 : ℕ := Fintype.card Ω₂
  have hN2pos : 0 < N2 := Fintype.card_pos
  have hN2R : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast hN2pos
  have hFR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For each u ∈ supp(P.map g), pick a representative ω₁(u) ∈ supp(P) with g ω₁ = u,
  -- and let Im(u) = univ.image (fun ω₂ => f (ω₁(u), ω₂)).
  -- Note |Im(u)| * F = N2.
  have hcard_im : ∀ ω₁ ∈ probSupp P,
      (Finset.univ.image (fun ω₂ : Ω₂ => f (ω₁, ω₂))).card * F = N2 := by
    intro ω₁ hω₁
    have hc := Finset.card_eq_sum_card_image (fun ω₂ : Ω₂ => f (ω₁, ω₂)) Finset.univ
    have hsum : ∑ y ∈ Finset.univ.image (fun ω₂ : Ω₂ => f (ω₁, ω₂)),
        (Finset.univ.filter fun ω₂ : Ω₂ => f (ω₁, ω₂) = y).card =
        ∑ _y ∈ Finset.univ.image (fun ω₂ : Ω₂ => f (ω₁, ω₂)), F := by
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨ω₂, _, rfl⟩ := Finset.mem_image.mp hy
      exact hfib ω₁ hω₁ ω₂
    rw [hsum, Finset.sum_const, smul_eq_mul] at hc
    simpa [N2] using hc.symm
  -- Compute ((P.prod uniform).map f).pmf y for every y : Y.
  have hpmf_zero : ∀ y : Y,
      (¬ ∃ ω₁ ∈ probSupp P, ∃ ω₂ : Ω₂, f (ω₁, ω₂) = y) →
        ((P.prod ProbDist.uniform).map f).pmf y = 0 := by
    intro y hy
    simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro ω₁ _
    apply Finset.sum_eq_zero; intro ω₂ _
    split_ifs with hfeq
    · have hle : P.pmf ω₁ ≤ 0 := by
        by_contra hlt; push_neg at hlt
        exact hy ⟨ω₁, (mem_probSupp_iff P ω₁).mpr hlt, ω₂, hfeq⟩
      have hp0 : P.pmf ω₁ = 0 := le_antisymm hle (P.nonneg ω₁)
      simp [hp0]
    · rfl
  have hpmf_pos : ∀ ω₁ ∈ probSupp P, ∀ ω₂ : Ω₂,
      ((P.prod ProbDist.uniform).map f).pmf (f (ω₁, ω₂)) =
        (P.map g).pmf (g ω₁) * ((F : ℝ) / (N2 : ℝ)) := by
    intro ω₁ hω₁ ω₂
    set y := f (ω₁, ω₂)
    set u := g ω₁
    simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
    have hinner : ∀ ω₁' : Ω₁,
        (∑ ω₂' : Ω₂, if f (ω₁', ω₂') = y then P.pmf ω₁' * (1 / (N2 : ℝ)) else 0) =
          (if g ω₁' = u then P.pmf ω₁' else 0) * ((F : ℝ) / (N2 : ℝ)) := by
      intro ω₁'
      by_cases hp' : ω₁' ∈ probSupp P
      · by_cases hgu : g ω₁' = u
        · rw [if_pos hgu]
          have hyim : y ∈ Finset.univ.image (fun ω₂' => f (ω₁', ω₂')) := by
            rw [himg ω₁' hp' ω₁ hω₁ hgu]
            exact Finset.mem_image.mpr ⟨ω₂, Finset.mem_univ _, rfl⟩
          obtain ⟨ω₂'', _, hfeq''⟩ := Finset.mem_image.mp hyim
          have hcard := hfib ω₁' hp' ω₂''
          rw [hfeq''] at hcard
          rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
          ring
        · rw [if_neg hgu, zero_mul]
          apply Finset.sum_eq_zero; intro ω₂' _
          split_ifs with hfeq
          · exfalso; exact hgu (hdet ω₁' hp' ω₁ hω₁ ω₂' ω₂ hfeq)
          · rfl
      · have hp0 : P.pmf ω₁' = 0 :=
          le_antisymm (not_lt.mp (by simpa [mem_probSupp_iff] using hp')) (P.nonneg ω₁')
        simp only [hp0, zero_mul, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun ω₁' _ => hinner ω₁', ← Finset.sum_mul]
  -- Now partition the support of ((P.prod uniform).map f) by u ∈ probSupp (P.map g).
  -- For each y, define uOf y := g ω₁ if ∃ ω₁ ∈ probSupp P, ∃ ω₂, f (ω₁, ω₂) = y.
  -- Better: rewrite ∑ y : Y as ∑ u ∈ probSupp (P.map g), ∑ y ∈ Im(u).
  have hrep : ∀ u ∈ probSupp (P.map g), ∃ ω₁ ∈ probSupp P, g ω₁ = u := fun u hu =>
    (probSupp_map_iff P g u).mp hu
  choose rep hrep_mem hrep_eq using hrep
  let Im (u : U) : Finset Y :=
    if hu : u ∈ probSupp (P.map g) then Finset.univ.image (fun ω₂ => f (rep u hu, ω₂)) else ∅
  have hdisj : (probSupp (P.map g) : Set U).PairwiseDisjoint Im := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hu₁' : u₁ ∈ probSupp (P.map g) := Finset.mem_coe.mp hu₁
    have hu₂' : u₂ ∈ probSupp (P.map g) := Finset.mem_coe.mp hu₂
    change Disjoint (Im u₁) (Im u₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Im, dif_pos hu₁', dif_pos hu₂', Finset.mem_image] at hy₁ hy₂
    obtain ⟨ω₂₁, _, rfl⟩ := hy₁
    obtain ⟨ω₂₂, _, hfeq⟩ := hy₂
    have := hdet _ (hrep_mem u₁ hu₁') _ (hrep_mem u₂ hu₂') ω₂₁ ω₂₂ hfeq.symm
    rw [hrep_eq u₁ hu₁', hrep_eq u₂ hu₂'] at this
    exact hne this
  -- Every y with positive mass lies in Im u for some u ∈ probSupp (P.map g).
  have hsupp_sub : ∀ y : Y, y ∉ (probSupp (P.map g)).biUnion Im →
      ((P.prod ProbDist.uniform).map f).pmf y = 0 := by
    intro y hy
    apply hpmf_zero
    rintro ⟨ω₁, hω₁, ω₂, rfl⟩
    apply hy
    rw [Finset.mem_biUnion]
    have hu : g ω₁ ∈ probSupp (P.map g) := (probSupp_map_iff P g (g ω₁)).mpr ⟨ω₁, hω₁, rfl⟩
    refine ⟨g ω₁, hu, ?_⟩
    simp only [Im, dif_pos hu]
    rw [himg (rep (g ω₁) hu) (hrep_mem _ hu) ω₁ hω₁ (hrep_eq _ hu)]
    exact Finset.mem_image.mpr ⟨ω₂, Finset.mem_univ _, rfl⟩
  -- Rewrite LHS entropy
  have hlhs : shannonEntropy ((P.prod ProbDist.uniform).map f) =
      ∑ u ∈ probSupp (P.map g), ∑ y ∈ Im u, negPLogP (((P.prod ProbDist.uniform).map f).pmf y) := by
    unfold shannonEntropy
    rw [← Finset.sum_subset (Finset.subset_univ ((probSupp (P.map g)).biUnion Im))]
    · exact Finset.sum_biUnion hdisj
    · intro y _ hy
      rw [hsupp_sub y hy, negPLogP, if_pos le_rfl]
  rw [hlhs]
  -- Evaluate each inner sum over y ∈ Im u.
  have hterm : ∀ u ∈ probSupp (P.map g),
      ∑ y ∈ Im u, negPLogP (((P.prod ProbDist.uniform).map f).pmf y) =
        negPLogP ((P.map g).pmf u) + (P.map g).pmf u * log2 ((N2 : ℝ) / (F : ℝ)) := by
    intro u hu
    have hpu : 0 < (P.map g).pmf u := (mem_probSupp_iff (P.map g) u).mp hu
    have hconst : ∀ y ∈ Im u,
        ((P.prod ProbDist.uniform).map f).pmf y = (P.map g).pmf u * ((F : ℝ) / (N2 : ℝ)) := by
      intro y hy
      simp only [Im, dif_pos hu, Finset.mem_image] at hy
      obtain ⟨ω₂, _, rfl⟩ := hy
      have := hpmf_pos (rep u hu) (hrep_mem u hu) ω₂
      rwa [hrep_eq u hu] at this
    have hsum_eq : ∑ y ∈ Im u, negPLogP (((P.prod ProbDist.uniform).map f).pmf y) =
        ((Im u).card : ℝ) * negPLogP ((P.map g).pmf u * ((F : ℝ) / (N2 : ℝ))) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hconst y hy]), Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hcardu : ((Im u).card : ℝ) * (F : ℝ) = (N2 : ℝ) := by
      have hc := hcard_im (rep u hu) (hrep_mem u hu)
      have hIm : (Im u).card = (Finset.univ.image (fun ω₂ => f (rep u hu, ω₂))).card := by
        simp [Im, dif_pos hu]
      rw [hIm]
      exact_mod_cast hc
    have hcard_eq : ((Im u).card : ℝ) = (N2 : ℝ) / (F : ℝ) := by
      rw [eq_div_iff hFR.ne']; exact hcardu
    have hprod_pos : 0 < (P.map g).pmf u * ((F : ℝ) / (N2 : ℝ)) := by positivity
    rw [hcard_eq, negPLogP, if_neg (not_le.mpr hprod_pos), negPLogP, if_neg (not_le.mpr hpu)]
    unfold log2
    rw [Real.log_mul hpu.ne' (div_pos hFR hN2R).ne', Real.log_div hFR.ne' hN2R.ne',
      Real.log_div hN2R.ne' hFR.ne']
    field_simp [hFR.ne', hN2R.ne', hlog2.ne']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_supp : ∑ u ∈ probSupp (P.map g), negPLogP ((P.map g).pmf u) = shannonEntropy (P.map g) := by
    unfold shannonEntropy
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    have hu0 : (P.map g).pmf u = 0 :=
      le_antisymm (not_lt.mp (by simpa [mem_probSupp_iff] using hu)) ((P.map g).nonneg u)
    simp [negPLogP, hu0]
  have hsum_one : ∑ u ∈ probSupp (P.map g), (P.map g).pmf u = 1 := by
    rw [← (P.map g).sum_one]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    exact le_antisymm (not_lt.mp (by simpa [mem_probSupp_iff] using hu)) ((P.map g).nonneg u)
  rw [hsum_supp, hsum_one, one_mul]

/-! ### Helper: Realizing any 4-tuple of random variables as `IsEntropicVector 4` -/

lemma isEntropicVector_of_four {Ω X : Type*} [Fintype Ω] [Fintype X]
    (P : ProbDist Ω) (r : Ω → Fin 4 → X) (h : Finset (Fin 4) → ℝ)
    (h0 : h ∅ = 0)
    (hval : ∀ S : Finset (Fin 4), S.Nonempty →
      h S = shannonEntropy (P.map (fun ω (i : S) => r ω i.1))) :
    IsEntropicVector 4 h := by
  rw [isEntropicVector_iff_mem_entropicVectors]
  refine ⟨h0, ?_⟩
  have hr := EntropyOfficial.realize P.pmf r P.nonneg P.sum_one
  have heq : restrictNE h = EntropyOfficial.vec P.pmf r := by
    funext S
    rw [restrictNE, hval S.1 S.2, shannonEntropy_map_eq_obs]
    rfl
  rwa [heq]

/-! ### Finite field Vandermonde construction for Proposition 1 -/

private lemma vandermonde_lift_profile_eq
    (h : Finset (Fin 4) → ℝ) (r a e Q T N : ℝ) (s : ℕ) (hs : 1 ≤ s)
    (hN : N = (2 * (s : ℝ) - 1) * Q)
    (h_empty : h ∅ = 0) (h_A : h {0} = N) (h_B : h {1} = N)
    (h_AB : h {0, 1} = N + a + T)
    (h_C : h {2} = r + N - (s : ℝ) * Q) (h_D : h {3} = r + N - (s : ℝ) * Q)
    (h_AC : h {0, 2} = N + r) (h_BC : h {1, 2} = N + r)
    (h_AD : h {0, 3} = N + r) (h_BD : h {1, 3} = N + r)
    (h_CD : h {2, 3} = e + N - Q)
    (h_ACD : h {0, 2, 3} = N + e) (h_BCD : h {1, 2, 3} = N + e)
    (h_ABC : h {0, 1, 2} = N + e + T) (h_ABD : h {0, 1, 3} = N + e + T)
    (h_ABCD : h {0, 1, 2, 3} = N + e + T)
    (hra : r = a) :
    h = profile4 (((s - 1 : ℕ) : ℝ) * Q) (Q - a) a (r + a - e) (a - 3 * (r + a - e) + (T - Q)) := by
  have hsm1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub hs, Nat.cast_one]
  funext S
  have hS_eq : S = EntropyFixtures.decode (EntropyFixtures.code S) :=
    (EntropyFixtures.decode_code S).symm
  rw [hS_eq]
  simp only [profile4, EntropyFixtures.code_decode]
  generalize EntropyFixtures.code S = i
  have hdec0 : EntropyFixtures.decode ⟨0, by decide⟩ = ∅ := by decide
  have hdec1 : EntropyFixtures.decode ⟨1, by decide⟩ = {0} := by decide
  have hdec2 : EntropyFixtures.decode ⟨2, by decide⟩ = {1} := by decide
  have hdec3 : EntropyFixtures.decode ⟨3, by decide⟩ = {0, 1} := by decide
  have hdec4 : EntropyFixtures.decode ⟨4, by decide⟩ = {2} := by decide
  have hdec5 : EntropyFixtures.decode ⟨5, by decide⟩ = {0, 2} := by decide
  have hdec6 : EntropyFixtures.decode ⟨6, by decide⟩ = {1, 2} := by decide
  have hdec7 : EntropyFixtures.decode ⟨7, by decide⟩ = {0, 1, 2} := by decide
  have hdec8 : EntropyFixtures.decode ⟨8, by decide⟩ = {3} := by decide
  have hdec9 : EntropyFixtures.decode ⟨9, by decide⟩ = {0, 3} := by decide
  have hdec10 : EntropyFixtures.decode ⟨10, by decide⟩ = {1, 3} := by decide
  have hdec11 : EntropyFixtures.decode ⟨11, by decide⟩ = {0, 1, 3} := by decide
  have hdec12 : EntropyFixtures.decode ⟨12, by decide⟩ = {2, 3} := by decide
  have hdec13 : EntropyFixtures.decode ⟨13, by decide⟩ = {0, 2, 3} := by decide
  have hdec14 : EntropyFixtures.decode ⟨14, by decide⟩ = {1, 2, 3} := by decide
  have hdec15 : EntropyFixtures.decode ⟨15, by decide⟩ = {0, 1, 2, 3} := by decide
  rcases i with ⟨v, hv⟩
  interval_cases v <;>
    simp only [hdec0, hdec1, hdec2, hdec3, hdec4, hdec5, hdec6, hdec7,
      hdec8, hdec9, hdec10, hdec11, hdec12, hdec13, hdec14, hdec15,
      EntropySlice.profile, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h_empty, h_A, h_B, h_AB, h_C, h_D,
      h_AC, h_BC, h_AD, h_BD, h_CD, h_ACD, h_BCD, h_ABC, h_ABD, h_ABCD,
      hN, hsm1, hra] <;> ring

private lemma probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) : P.map id = P := by
  cases P
  simp only [ProbDist.map, ProbDist.mk.injEq]
  funext b
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ b) h

section FieldLift

variable {α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [Fintype K]

set_option maxHeartbeats 800000 in
open Classical in
/-- Core Proposition 1 over an explicit finite field `K` of cardinality `q`. -/
theorem prop_asymmetric_vandermonde_lift_field
    (μ : ProbDist (α × β × γ))
    (htri : ∀ x y z,
      (x, y) ∈ probSupp (μ.map (fun t => (t.1, t.2.1))) →
      (x, z) ∈ probSupp (μ.map (fun t => (t.1, t.2.2))) →
      (y, z) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2))) →
      (x, y, z) ∈ probSupp μ)
    (hdetZ : shannonEntropy (μ.map (fun t => (t.1, t.2.1))) = shannonEntropy μ)
    (hdetY : shannonEntropy (μ.map (fun t => (t.1, t.2.2))) = shannonEntropy μ)
    (hdetX : shannonEntropy (μ.map (fun t => (t.2.1, t.2.2))) = shannonEntropy μ)
    (hsym : shannonEntropy (μ.map (fun t => t.1)) = shannonEntropy (μ.map (fun t => t.2.1)))
    (s : ℕ) (hs : 2 ≤ s)
    (hdegX : ∀ x ∈ probSupp (μ.map (fun t => t.1)),
      (Finset.univ.filter fun z : γ => (x, z) ∈ probSupp (μ.map (fun t => (t.1, t.2.2)))).card ≤ s)
    (hdegY : ∀ y ∈ probSupp (μ.map (fun t => t.2.1)),
      (Finset.univ.filter fun z : γ => (y, z) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2)))).card ≤ s)
    (hq : (probSupp (μ.map (fun t => t.2.2))).card + 2 * s ≤ Fintype.card K) :
    let r := shannonEntropy (μ.map (fun t => t.1))
    let a := shannonEntropy (μ.map (fun t => t.2.2))
    let e := shannonEntropy μ
    let p := r + a - e
    let q : ℕ := Fintype.card K
    let Q := log2 (q : ℝ)
    let T := log2 ((q : ℝ) - 1)
    let N := ((2 * s - 1 : ℕ) : ℝ) * Q
    ∃ h : Finset (Fin 4) → ℝ, IsEntropicVector 4 h ∧
      h ∅ = 0 ∧
      h {0} = N ∧ h {1} = N ∧
      h {0, 1} = N + a + T ∧
      h {2} = r + N - (s : ℝ) * Q ∧ h {3} = r + N - (s : ℝ) * Q ∧
      h {0, 2} = N + r ∧ h {1, 2} = N + r ∧ h {0, 3} = N + r ∧ h {1, 3} = N + r ∧
      h {2, 3} = e + N - Q ∧
      h {0, 2, 3} = N + e ∧ h {1, 2, 3} = N + e ∧
      h {0, 1, 2} = N + e + T ∧ h {0, 1, 3} = N + e + T ∧ h {0, 1, 2, 3} = N + e + T ∧
      P4 h = 4 * p ∧
      Icd4 h = 2 * r - e ∧
      V4 h = 2 * a - r - 3 * p + log2 (1 - 1 / (q : ℝ)) ∧
      H4 h = N + e + T ∧
      (r = a → h = profile4 (((s - 1 : ℕ) : ℝ) * Q) (Q - a) a p
        (a - 3 * p + log2 (1 - 1 / (q : ℝ)))) := by
  classical
  dsimp only
  set q : ℕ := Fintype.card K
  have hq5 : 5 ≤ q := by
    have hZpos : 1 ≤ (probSupp (μ.map (fun t => t.2.2))).card := by
      have hne : (probSupp (μ.map (fun t => t.2.2))).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsum0 : ∑ z : γ, (μ.map (fun t => t.2.2)).pmf z = 0 := by
          apply Finset.sum_eq_zero; intro z _
          have hz : z ∉ probSupp (μ.map (fun t => t.2.2)) := by simp [hempty]
          exact le_antisymm (not_lt.mp (by simpa [mem_probSupp_iff] using hz)) ((μ.map _).nonneg z)
        linarith [(μ.map (fun t => t.2.2)).sum_one]
      exact Finset.one_le_card.mpr hne
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1R : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hcardK : Nat.card K = q := Nat.card_eq_fintype_card
  have hcardUnits : Fintype.card Kˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, hcardK]
  -- Step 1: Partition a subset of K into distinct color labels {b_z : z ∈ supp(Z)}, R_L, R_R.
  set suppZ := probSupp (μ.map (fun t => t.2.2))
  let dom : Type := (suppZ : Type) ⊕ Fin s ⊕ Fin s
  have hcard_dom : Fintype.card dom ≤ Fintype.card K := by
    simp only [dom, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_dom
  let bZ (z : γ) : K := if hz : z ∈ suppZ then emb (Sum.inl ⟨z, hz⟩) else 0
  let R_L : Finset K := Finset.univ.image (fun i : Fin s => emb (Sum.inr (Sum.inl i)))
  let R_R : Finset K := Finset.univ.image (fun i : Fin s => emb (Sum.inr (Sum.inr i)))
  have hRL_card : R_L.card = s := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (emb.injective h))),
      Finset.card_univ, Fintype.card_fin]
  have hRR_card : R_R.card = s := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj (emb.injective h))),
      Finset.card_univ, Fintype.card_fin]
  have hbZ_inj : ∀ z₁ ∈ suppZ, ∀ z₂ ∈ suppZ, bZ z₁ = bZ z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    simp only [bZ, dif_pos hz₁, dif_pos hz₂] at heq
    have := Sum.inl.inj (emb.injective heq)
    exact congrArg Subtype.val this
  have hdisj_Z_RL : ∀ z ∈ suppZ, bZ z ∉ R_L := by
    intro z hz hmem
    simp only [R_L, Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    simp only [bZ, dif_pos hz] at hi
    exact Sum.inr_ne_inl (emb.injective hi)
  have hdisj_Z_RR : ∀ z ∈ suppZ, bZ z ∉ R_R := by
    intro z hz hmem
    simp only [R_R, Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    simp only [bZ, dif_pos hz] at hi
    exact Sum.inr_ne_inl (emb.injective hi)
  have hdisj_RL_RR : Disjoint R_L R_R := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    simp only [R_L, R_R, Finset.mem_image] at hkL hkR
    obtain ⟨i, _, rfl⟩ := hkL
    obtain ⟨j, _, hj⟩ := hkR
    exact Sum.inr_ne_inl (Sum.inr.inj (emb.injective hj))
  -- Step 2: Construct S_L(x) and S_R(y) of size s by padding with R_L and R_R.
  let cX (x : α) : Finset K :=
    (Finset.univ.filter fun z : γ => (x, z) ∈ probSupp (μ.map (fun t => (t.1, t.2.2)))).image bZ
  let cY (y : β) : Finset K :=
    (Finset.univ.filter fun z : γ => (y, z) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2)))).image bZ
  have hcX_sub_suppZ : ∀ x z, (x, z) ∈ probSupp (μ.map (fun t => (t.1, t.2.2))) → z ∈ suppZ := by
    intro x z hxz
    obtain ⟨⟨x', y', z'⟩, hmem, hpair⟩ := (probSupp_map_iff μ _ _).mp hxz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact (probSupp_map_iff μ _ _).mpr ⟨(x', y', z'), hmem, rfl⟩
  have hcY_sub_suppZ : ∀ y z, (y, z) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2))) → z ∈ suppZ := by
    intro y z hyz
    obtain ⟨⟨x', y', z'⟩, hmem, hpair⟩ := (probSupp_map_iff μ _ _).mp hyz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact (probSupp_map_iff μ _ _).mpr ⟨(x', y', z'), hmem, rfl⟩
  have hpad : ∀ (A B : Finset K), Disjoint A B → A.card ≤ s → B.card = s →
      ∃ P : Finset K, A ⊆ P ∧ P ⊆ A ∪ B ∧ P.card = s := by
    intro A B hdisj hAle hBcard
    have hle : s - A.card ≤ B.card := by omega
    obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨A ∪ T, Finset.subset_union_left, Finset.union_subset_union_right hTB, ?_⟩
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hTB hdisj), hTcard]
    omega
  have hSL_ex : ∀ x : α, ∃ S : Finset K,
      (x ∈ probSupp (μ.map (fun t => t.1)) → cX x ⊆ S ∧ S ⊆ cX x ∪ R_L ∧ S.card = s) := by
    intro x
    by_cases hx : x ∈ probSupp (μ.map (fun t => t.1))
    · have hdisj : Disjoint (cX x) R_L := by
        rw [Finset.disjoint_left]
        intro k hk
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
        exact hdisj_Z_RL z (hcX_sub_suppZ x z (Finset.mem_filter.mp hz).2)
      have hle : (cX x).card ≤ s := Finset.card_image_le.trans (hdegX x hx)
      obtain ⟨P, h1, h2, h3⟩ := hpad (cX x) R_L hdisj hle hRL_card
      exact ⟨P, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨R_L, fun h => absurd h hx⟩
  have hSR_ex : ∀ y : β, ∃ S : Finset K,
      (y ∈ probSupp (μ.map (fun t => t.2.1)) → cY y ⊆ S ∧ S ⊆ cY y ∪ R_R ∧ S.card = s) := by
    intro y
    by_cases hy : y ∈ probSupp (μ.map (fun t => t.2.1))
    · have hdisj : Disjoint (cY y) R_R := by
        rw [Finset.disjoint_left]
        intro k hk
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
        exact hdisj_Z_RR z (hcY_sub_suppZ y z (Finset.mem_filter.mp hz).2)
      have hle : (cY y).card ≤ s := Finset.card_image_le.trans (hdegY y hy)
      obtain ⟨P, h1, h2, h3⟩ := hpad (cY y) R_R hdisj hle hRR_card
      exact ⟨P, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨R_R, fun h => absurd h hy⟩
  choose S_L hSL using hSL_ex
  choose S_R hSR using hSR_ex
  -- Pairwise determination on support
  have huniqZ := injOn_supp_of_shannonEntropy_map_eq μ (fun t => (t.1, t.2.1)) hdetZ
  have huniqY := injOn_supp_of_shannonEntropy_map_eq μ (fun t => (t.1, t.2.2)) hdetY
  have huniqX := injOn_supp_of_shannonEntropy_map_eq μ (fun t => (t.2.1, t.2.2)) hdetX
  -- Key intersection property: S_L(x) ∩ S_R(y) = {bZ z} for (x,y,z) ∈ supp μ
  have hinter : ∀ x y z, (x, y, z) ∈ probSupp μ → S_L x ∩ S_R y = {bZ z} := by
    intro x y z hxyz
    have hx : x ∈ probSupp (μ.map (fun t => t.1)) := (probSupp_map_iff μ _ _).mpr ⟨(x, y, z), hxyz, rfl⟩
    have hy : y ∈ probSupp (μ.map (fun t => t.2.1)) := (probSupp_map_iff μ _ _).mpr ⟨(x, y, z), hxyz, rfl⟩
    have hxy : (x, y) ∈ probSupp (μ.map (fun t => (t.1, t.2.1))) :=
      (probSupp_map_iff μ _ _).mpr ⟨(x, y, z), hxyz, rfl⟩
    have hxz : (x, z) ∈ probSupp (μ.map (fun t => (t.1, t.2.2))) :=
      (probSupp_map_iff μ _ _).mpr ⟨(x, y, z), hxyz, rfl⟩
    have hyz : (y, z) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2))) :=
      (probSupp_map_iff μ _ _).mpr ⟨(x, y, z), hxyz, rfl⟩
    ext k
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hkL, hkR⟩
      have hkL' := (hSL x hx).2.1 hkL
      have hkR' := (hSR y hy).2.1 hkR
      rw [Finset.mem_union] at hkL' hkR'
      rcases hkL' with hkL' | hkL'
      · obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hkL'
        have hz₁s := (Finset.mem_filter.mp hz₁).2
        have hz₁Z := hcX_sub_suppZ x z₁ hz₁s
        rcases hkR' with hkR' | hkR'
        · obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp hkR'
          have hz₂s := (Finset.mem_filter.mp hz₂).2
          have hz₂Z := hcY_sub_suppZ y z₂ hz₂s
          have hz12 : z₂ = z₁ := hbZ_inj z₂ hz₂Z z₁ hz₁Z heq
          subst hz12
          have hmem' : (x, y, z₂) ∈ probSupp μ := htri x y z₂ hxy hz₁s hz₂s
          have heqt : (x, y, z₂) = (x, y, z) := huniqZ _ hmem' _ hxyz rfl
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj heqt
          rfl
        · exfalso; exact hdisj_Z_RR z₁ hz₁Z hkR'
      · rcases hkR' with hkR' | hkR'
        · obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hkR'
          exfalso; exact hdisj_Z_RL z₂ (hcY_sub_suppZ y z₂ (Finset.mem_filter.mp hz₂).2) hkL'
        · exfalso; exact Finset.disjoint_left.mp hdisj_RL_RR hkL' hkR'
    · rintro rfl
      refine ⟨(hSL x hx).1 ?_, (hSR y hy).1 ?_⟩
      · exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩, rfl⟩
  -- Step 3: Vandermonde spans in G = Fin (2s - 1) → K
  let n : ℕ := 2 * s - 1
  have hn3 : 3 ≤ n := by omega
  let G := Fin n → K
  let uVec (b : K) : G := EntropyVandermonde.v n id b
  let L_sub (x : α) : Submodule K G := EntropyVandermonde.block n id (S_L x)
  let R_sub (y : β) : Submodule K G := EntropyVandermonde.block n id (S_R y)
  have hL_dim : ∀ x ∈ probSupp (μ.map (fun t => t.1)), Module.finrank K (L_sub x) = s := by
    intro x hx
    have hcard := (hSL x hx).2.2
    exact (EntropyVandermonde.rank_block (Function.Embedding.refl K) (S_L x) (by omega)).trans hcard
  have hR_dim : ∀ y ∈ probSupp (μ.map (fun t => t.2.1)), Module.finrank K (R_sub y) = s := by
    intro y hy
    have hcard := (hSR y hy).2.2
    exact (EntropyVandermonde.rank_block (Function.Embedding.refl K) (S_R y) (by omega)).trans hcard
  have hL_card : ∀ x ∈ probSupp (μ.map (fun t => t.1)), Nat.card (L_sub x) = q ^ s := by
    intro x hx
    rw [EntropyVandermonde.card_block, hL_dim x hx, hcardK]
  have hR_card : ∀ y ∈ probSupp (μ.map (fun t => t.2.1)), Nat.card (R_sub y) = q ^ s := by
    intro y hy
    rw [EntropyVandermonde.card_block, hR_dim y hy, hcardK]
  have hLR_card : ∀ x y z, (x, y, z) ∈ probSupp μ →
      Nat.card (↥(L_sub x ⊓ R_sub y)) = q := by
    intro x y z hxyz
    have hx : x ∈ probSupp (μ.map (fun t => t.1)) := (probSupp_map_iff μ _ _).mpr ⟨(x, y, z), hxyz, rfl⟩
    have hy : y ∈ probSupp (μ.map (fun t => t.2.1)) := (probSupp_map_iff μ _ _).mpr ⟨(x, y, z), hxyz, rfl⟩
    have hu : (S_L x ∪ S_R y).card = n := by
      have eq := Finset.card_union_add_card_inter (S_L x) (S_R y)
      rw [hinter x y z hxyz, Finset.card_singleton, (hSL x hx).2.2, (hSR y hy).2.2] at eq
      omega
    have hsup : L_sub x ⊔ R_sub y = EntropyVandermonde.block n id (S_L x ∪ S_R y) := by
      change Submodule.span K _ ⊔ Submodule.span K _ = Submodule.span K _
      rw [← Submodule.span_union, ← Set.image_union, Finset.coe_union]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (L_sub x) (R_sub y)
    rw [hsup] at hdim
    change Module.finrank K ↥(EntropyVandermonde.block n (Function.Embedding.refl K) (S_L x ∪ S_R y)) +
      Module.finrank K ↥(L_sub x ⊓ R_sub y) = Module.finrank K ↥(L_sub x) + Module.finrank K ↥(R_sub y) at hdim
    rw [EntropyVandermonde.rank_block (Function.Embedding.refl K) _ hu.le, hu,
      hL_dim x hx, hR_dim y hy] at hdim
    have h1 : Module.finrank K ↥(L_sub x ⊓ R_sub y) = 1 := by omega
    rw [EntropyVandermonde.card_block, h1, pow_one, hcardK]
  have hu_mem_L : ∀ x y z, (x, y, z) ∈ probSupp μ → ∀ Λ : Kˣ, (Λ : K) • uVec (bZ z) ∈ L_sub x := by
    intro x y z hxyz Λ
    apply (L_sub x).smul_mem
    apply Submodule.subset_span
    have hmem : bZ z ∈ S_L x := by
      have := hinter x y z hxyz
      have h1 : bZ z ∈ S_L x ∩ S_R y := by rw [this]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp h1).1
    exact ⟨bZ z, hmem, rfl⟩
  have hu_mem_R : ∀ x y z, (x, y, z) ∈ probSupp μ → ∀ Λ : Kˣ, (Λ : K) • uVec (bZ z) ∈ R_sub y := by
    intro x y z hxyz Λ
    apply (R_sub y).smul_mem
    apply Submodule.subset_span
    have hmem : bZ z ∈ S_R y := by
      have := hinter x y z hxyz
      have h1 : bZ z ∈ S_L x ∩ S_R y := by rw [this]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp h1).2
    exact ⟨bZ z, hmem, rfl⟩
  -- Injectivity of (z, Λ) ↦ Λ • uVec (bZ z) on suppZ × Kˣ
  have hshift_inj : ∀ z₁ ∈ suppZ, ∀ z₂ ∈ suppZ, ∀ Λ₁ Λ₂ : Kˣ,
      (Λ₁ : K) • uVec (bZ z₁) = (Λ₂ : K) • uVec (bZ z₂) → z₁ = z₂ ∧ Λ₁ = Λ₂ := by
    intro z₁ hz₁ z₂ hz₂ Λ₁ Λ₂ heq
    have h0 := congrFun heq ⟨0, by omega⟩
    change (Λ₁ : K) * bZ z₁ ^ 0 = (Λ₂ : K) * bZ z₂ ^ 0 at h0
    simp only [pow_zero, mul_one] at h0
    have hΛ : Λ₁ = Λ₂ := Units.ext h0
    subst hΛ
    have h1 := congrFun heq ⟨1, by omega⟩
    change (Λ₁ : K) * bZ z₁ ^ 1 = (Λ₁ : K) * bZ z₂ ^ 1 at h1
    simp only [pow_one] at h1
    have hb : bZ z₁ = bZ z₂ := mul_left_cancel₀ Λ₁.ne_zero h1
    exact ⟨hbZ_inj z₁ hz₁ z₂ hz₂ hb, rfl⟩
  -- Step 4: Construct the joint distribution on Ω = (α × β × γ) × (G × Kˣ)
  let Ω₂ := G × Kˣ
  letI : Nonempty G := ⟨0⟩
  letI : Nonempty Ω₂ := ⟨(0, 1)⟩
  let P_joint : ProbDist ((α × β × γ) × Ω₂) := μ.prod ProbDist.uniform
  let cos (W : Submodule K G) (a : G) : Set G := EntropyCosetRows.cos W.toAddSubgroup a
  letI : Fintype (Set G) := inferInstance
  let Alph := G ⊕ (α × Set G) ⊕ (β × Set G)
  let rv (ω : (α × β × γ) × Ω₂) (i : Fin 4) : Alph :=
    let x := ω.1.1
    let y := ω.1.2.1
    let z := ω.1.2.2
    let A := ω.2.1
    let Λ := ω.2.2
    let B := A + (Λ : K) • uVec (bZ z)
    match i.val with
    | 0 => Sum.inl A
    | 1 => Sum.inl B
    | 2 => Sum.inr (Sum.inl (x, cos (L_sub x) A))
    | _ => Sum.inr (Sum.inr (y, cos (R_sub y) A))
  -- Card of Ω₂
  have hcardΩ₂ : Fintype.card Ω₂ = q ^ n * (q - 1) := by
    simp only [Ω₂, G, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hcardUnits, q]
  -- Useful log2 identities
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hQ_pos : log2 (q : ℝ) = log2 (Fintype.card K : ℝ) := rfl
  have hlog_pow (k : ℕ) : log2 ((q : ℝ) ^ k) = (k : ℝ) * log2 (q : ℝ) := by
    unfold log2; rw [Real.log_pow]; ring
  have hlog_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : log2 (a / b) = log2 a - log2 b := by
    unfold log2; rw [Real.log_div ha.ne' hb.ne']; ring
  have hlog_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : log2 (a * b) = log2 a + log2 b := by
    unfold log2; rw [Real.log_mul ha.ne' hb.ne']; ring
  have hcardΩ₂_R : (Fintype.card Ω₂ : ℝ) = (q : ℝ) ^ n * ((q : ℝ) - 1) := by
    rw [hcardΩ₂]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
  have hN_eq : log2 ((q : ℝ) ^ n) = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) := hlog_pow n
  -- Also note entropy of constant map is 0
  have hH_const : shannonEntropy (μ.map (fun _ => ())) = 0 := by
    have h1 : (μ.map (fun _ => ())).pmf () = 1 := by
      simp [ProbDist.map, μ.sum_one]
    simp [shannonEntropy, h1, negPLogP, log2]
  -- Helper: compute entropy of any subset S via shannonEntropy_uniform_fiber!
  let h : Finset (Fin 4) → ℝ := fun S =>
    if S.Nonempty then shannonEntropy (P_joint.map (fun ω (i : S) => rv ω i.1)) else 0
  have hh_ent : IsEntropicVector 4 h :=
    isEntropicVector_of_four P_joint rv h (by simp [h]) (fun S hS => by simp [h, hS])
  -- Helper to rewrite shannonEntropy of a map using equivalence on supp(P_joint)
  have hH_same : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂]
      (f₁ : (α × β × γ) × Ω₂ → Y₁) (f₂ : (α × β × γ) × Ω₂ → Y₂),
      (∀ ω₁ ω₂, ω₁.1 ∈ probSupp μ → ω₂.1 ∈ probSupp μ → (f₁ ω₁ = f₁ ω₂ ↔ f₂ ω₁ = f₂ ω₂)) →
      shannonEntropy (P_joint.map f₁) = shannonEntropy (P_joint.map f₂) := by
    intro Y₁ Y₂ _ _ f₁ f₂ hiff
    let g₁ (ω : (α × β × γ) × Ω₂) : Option Y₁ := if ω.1 ∈ probSupp μ then some (f₁ ω) else none
    let g₂ (ω : (α × β × γ) × Ω₂) : Option Y₂ := if ω.1 ∈ probSupp μ then some (f₂ ω) else none
    have hsame_g : ∀ ω₁ ω₂, g₁ ω₁ = g₁ ω₂ ↔ g₂ ω₁ = g₂ ω₂ := by
      intro ω₁ ω₂
      by_cases h1 : ω₁.1 ∈ probSupp μ <;> by_cases h2 : ω₂.1 ∈ probSupp μ <;>
        simp [g₁, g₂, h1, h2]
      exact hiff ω₁ ω₂ h1 h2
    have hdrop : ∀ {Y : Type} [Fintype Y] (f : (α × β × γ) × Ω₂ → Y),
        shannonEntropy (P_joint.map f) =
          shannonEntropy (P_joint.map (fun ω => if ω.1 ∈ probSupp μ then some (f ω) else none)) := by
      intro Y _ f
      unfold shannonEntropy
      rw [Fintype.sum_option]
      have hnone' : (P_joint.map (fun ω => if ω.1 ∈ probSupp μ then some (f ω) else none)).pmf none = 0 := by
        simp only [ProbDist.map, P_joint, ProbDist.prod]
        apply Finset.sum_eq_zero; intro ω _
        by_cases hm : ω.1 ∈ probSupp μ
        · simp [hm]
        · have hp0 : μ.pmf ω.1 = 0 :=
            le_antisymm (not_lt.mp (by simpa [mem_probSupp_iff] using hm)) (μ.nonneg ω.1)
          simp [hp0]
      rw [hnone', negPLogP, if_pos le_rfl, zero_add]
      refine Finset.sum_congr rfl fun y _ => congrArg negPLogP ?_
      simp only [ProbDist.map, P_joint, ProbDist.prod]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hm : ω.1 ∈ probSupp μ
      · simp [hm]
      · have hp0 : μ.pmf ω.1 = 0 :=
          le_antisymm (not_lt.mp (by simpa [mem_probSupp_iff] using hm)) (μ.nonneg ω.1)
        simp [hp0]
    rw [hdrop f₁, hdrop f₂, shannonEntropy_map_eq_obs, shannonEntropy_map_eq_obs]
    exact EntropyMaskLaws.obs_same P_joint.pmf g₁ g₂ hsame_g
  -- Helper for coset equality
  have hcos_eq : ∀ (W : Submodule K G) (a b : G), cos W a = cos W b ↔ a - b ∈ W :=
    fun W a b => EntropyCosetRows.cos_eq W.toAddSubgroup a b
  have hcos_card : ∀ (W : Submodule K G) (a : G),
      (Finset.univ.filter fun b : G => cos W b = cos W a).card = Nat.card W := by
    intro W a
    have h1 := EntropyCosetRows.single W.toAddSubgroup a
    simpa only [EntropyRegularRows.mult, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Submodule.mem_toAddSubgroup, cos] using h1
  have hrv0 (ω) : rv ω 0 = Sum.inl ω.2.1 := rfl
  have hrv1 (ω) : rv ω 1 = Sum.inl (ω.2.1 + (ω.2.2 : K) • uVec (bZ ω.1.2.2)) := rfl
  have hrv2 (ω) : rv ω 2 = Sum.inr (Sum.inl (ω.1.1, cos (L_sub ω.1.1) ω.2.1)) := rfl
  have hrv3 (ω) : rv ω 3 = Sum.inr (Sum.inr (ω.1.2.1, cos (R_sub ω.1.2.1) ω.2.1)) := rfl
  -- Compute all 15 subset entropies using `shannonEntropy_uniform_fiber`!
  -- 1. h {0} = N
  have h_A : h {0} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) := by
    have hne : ({0} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ (fun ω => ω.2.1) (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_singleton, forall_eq, hrv0,
        Sum.inl_injective.eq_iff])]
    have hfib := shannonEntropy_uniform_fiber μ (fun ω : (α × β × γ) × Ω₂ => ω.2.1)
      (fun _ => ()) (q - 1) (by omega)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (by
        intro _ _ ⟨A, Λ⟩
        refine (congrArg Finset.card (?_ : _ = Finset.univ.image (fun Λ' : Kˣ => (A, Λ')))).trans ?_
        · ext ⟨A', Λ'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨Λ', Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => (congrArg Prod.fst h).symm⟩
        · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_univ, hcardUnits])
    rw [hfib, hH_const, zero_add, hcardΩ₂_R]
    have hdiv : ((q : ℝ) ^ n * ((q : ℝ) - 1)) / ((q - 1 : ℕ) : ℝ) = (q : ℝ) ^ n := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp [hqm1R.ne']
    rw [hdiv, hN_eq]
  -- 2. h {1} = N
  have h_B : h {1} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) := by
    have hne : ({1} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    let fB (ω : (α × β × γ) × Ω₂) : G := ω.2.1 + (ω.2.2 : K) • uVec (bZ ω.1.2.2)
    rw [hH_same _ fB (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_singleton, forall_eq, hrv1,
        Sum.inl_injective.eq_iff, fB])]
    have hfib := shannonEntropy_uniform_fiber μ fB (fun _ => ()) (q - 1) (by omega)
      (fun _ _ _ _ _ _ _ => rfl)
      (by
        intro ω₁ _ ω₁' _ _
        ext g
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ => ⟨(g - (1 : Kˣ) • uVec (bZ ω₁'.2.2), 1), by simp [fB]⟩,
               fun _ => ⟨(g - (1 : Kˣ) • uVec (bZ ω₁.2.2), 1), by simp [fB]⟩⟩)
      (by
        intro t _ ⟨A, Λ⟩
        set b := fB (t, (A, Λ))
        refine (congrArg Finset.card (?_ : _ =
            Finset.univ.image (fun Λ' : Kˣ => (b - (Λ' : K) • uVec (bZ t.2.2), Λ')))).trans ?_
        · ext ⟨A', Λ'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fB]
          constructor
          · intro h; exact ⟨Λ', Prod.ext (eq_sub_of_add_eq h).symm rfl⟩
          · rintro ⟨_, h1⟩
            have hA' := congrArg Prod.fst h1
            have hΛ' := congrArg Prod.snd h1
            dsimp only at hA' hΛ'
            rw [← hA', ← hΛ', sub_add_cancel]
        · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_univ, hcardUnits])
    rw [hfib, hH_const, zero_add, hcardΩ₂_R]
    have hdiv : ((q : ℝ) ^ n * ((q : ℝ) - 1)) / ((q - 1 : ℕ) : ℝ) = (q : ℝ) ^ n := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; field_simp [hqm1R.ne']
    rw [hdiv, hN_eq]
  -- 3. h {0, 1} = N + a + T
  have h_AB : h {0, 1} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) +
      shannonEntropy (μ.map (fun t => t.2.2)) + log2 ((q : ℝ) - 1) := by
    have hne : ({0, 1} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    let fAB (ω : (α × β × γ) × Ω₂) : γ × Ω₂ := (ω.1.2.2, ω.2)
    rw [hH_same _ fAB (by
      intro ω₁ ω₂ h1 h2
      have hz1 : ω₁.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₁.1, h1, rfl⟩
      have hz2 : ω₂.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₂.1, h2, rfl⟩
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv0, hrv1, Sum.inl_injective.eq_iff, fAB, Prod.mk.injEq]
      constructor
      · rintro ⟨hA, hB⟩
        rw [hA] at hB
        have hsh := add_left_cancel hB
        obtain ⟨hz, hΛ⟩ := hshift_inj _ hz1 _ hz2 _ _ hsh
        exact ⟨hz, Prod.ext hA hΛ⟩
      · rintro ⟨hz, hΩ⟩
        have hA := congrArg Prod.fst hΩ
        have hΛ := congrArg Prod.snd hΩ
        simp [hA, hΛ, hz])]
    have hfib := shannonEntropy_uniform_fiber μ fAB (fun t => t.2.2) 1 one_pos
      (fun _ _ _ _ _ _ h => (Prod.mk.inj h).1)
      (fun ω₁ _ ω₁' _ hz => by simp [fAB, hz])
      (fun t _ ω₂ => by
        refine (congrArg Finset.card (?_ : _ = {ω₂})).trans (Finset.card_singleton ω₂)
        ext ω₂'; simp [fAB])
    rw [hfib, hcardΩ₂_R, Nat.cast_one, div_one, hlog_mul _ _ (pow_pos hqR n) hqm1R, hN_eq]
    ring
  -- 4. h {2} = r + N - s Q
  have h_C : h {2} = shannonEntropy (μ.map (fun t => t.1)) +
      ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) - (s : ℝ) * log2 (q : ℝ) := by
    have hne : ({2} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    let fC (ω : (α × β × γ) × Ω₂) : α × Set G := (ω.1.1, cos (L_sub ω.1.1) ω.2.1)
    rw [hH_same _ fC (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_singleton, forall_eq, hrv2,
        Sum.inr_injective.eq_iff, Sum.inl_injective.eq_iff, fC])]
    have hfib := shannonEntropy_uniform_fiber μ fC (fun t => t.1) (q ^ s * (q - 1))
      (Nat.mul_pos (pow_pos (by omega) s) (by omega))
      (fun _ _ _ _ _ _ h => (Prod.mk.inj h).1)
      (fun ω₁ _ ω₁' _ hx => by simp [fC, hx])
      (by
        intro t ht ⟨A, Λ⟩
        have hx : t.1 ∈ probSupp (μ.map (fun t => t.1)) := (probSupp_map_iff μ _ _).mpr ⟨t, ht, rfl⟩
        refine (congrArg Finset.card (?_ : _ =
            (Finset.univ.filter fun A' : G => cos (L_sub t.1) A' = cos (L_sub t.1) A) ×ˢ
              (Finset.univ : Finset Kˣ))).trans ?_
        · ext ⟨A', Λ'⟩; rw [Finset.mem_product]; simp [fC]
        · rw [Finset.card_product, hcos_card, hL_card t.1 hx, Finset.card_univ, hcardUnits])
    rw [hfib, hcardΩ₂_R]
    have hdiv : ((q : ℝ) ^ n * ((q : ℝ) - 1)) / (((q ^ s * (q - 1) : ℕ) : ℝ)) =
        (q : ℝ) ^ n / (q : ℝ) ^ s := by
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp [hqm1R.ne', (pow_pos hqR s).ne']
    rw [hdiv, hlog_div _ _ (pow_pos hqR n) (pow_pos hqR s), hN_eq, hlog_pow s]
    ring
  -- 5. h {3} = r + N - s Q
  have h_D : h {3} = shannonEntropy (μ.map (fun t => t.1)) +
      ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) - (s : ℝ) * log2 (q : ℝ) := by
    have hne : ({3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    let fD (ω : (α × β × γ) × Ω₂) : β × Set G := (ω.1.2.1, cos (R_sub ω.1.2.1) ω.2.1)
    rw [hH_same _ fD (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_singleton, forall_eq, hrv3,
        Sum.inr_injective.eq_iff, fD])]
    have hfib := shannonEntropy_uniform_fiber μ fD (fun t => t.2.1) (q ^ s * (q - 1))
      (Nat.mul_pos (pow_pos (by omega) s) (by omega))
      (fun _ _ _ _ _ _ h => (Prod.mk.inj h).1)
      (fun ω₁ _ ω₁' _ hy => by simp [fD, hy])
      (by
        intro t ht ⟨A, Λ⟩
        have hy : t.2.1 ∈ probSupp (μ.map (fun t => t.2.1)) := (probSupp_map_iff μ _ _).mpr ⟨t, ht, rfl⟩
        refine (congrArg Finset.card (?_ : _ =
            (Finset.univ.filter fun A' : G => cos (R_sub t.2.1) A' = cos (R_sub t.2.1) A) ×ˢ
              (Finset.univ : Finset Kˣ))).trans ?_
        · ext ⟨A', Λ'⟩; rw [Finset.mem_product]; simp [fD]
        · rw [Finset.card_product, hcos_card, hR_card t.2.1 hy, Finset.card_univ, hcardUnits])
    rw [hfib, ← hsym, hcardΩ₂_R]
    have hdiv : ((q : ℝ) ^ n * ((q : ℝ) - 1)) / (((q ^ s * (q - 1) : ℕ) : ℝ)) =
        (q : ℝ) ^ n / (q : ℝ) ^ s := by
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp [hqm1R.ne', (pow_pos hqR s).ne']
    rw [hdiv, hlog_div _ _ (pow_pos hqR n) (pow_pos hqR s), hN_eq, hlog_pow s]
    ring
  -- Helper for (A, X), (B, X), (A, Y), (B, Y), (A, X, Y), (B, X, Y)
  have h_point_tag : ∀ {U : Type} [Fintype U] (g : α × β × γ → U)
      (useB : Bool),
      shannonEntropy (P_joint.map (fun ω =>
        (g ω.1, if useB then ω.2.1 + (ω.2.2 : K) • uVec (bZ ω.1.2.2) else ω.2.1))) =
        ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy (μ.map g) := by
    intro U _ g useB
    let f (ω : (α × β × γ) × Ω₂) : U × G :=
      (g ω.1, if useB then ω.2.1 + (ω.2.2 : K) • uVec (bZ ω.1.2.2) else ω.2.1)
    have hfib := shannonEntropy_uniform_fiber μ f g (q - 1) (by omega)
      (fun _ _ _ _ _ _ h => (Prod.mk.inj h).1)
      (by
        intro ω₁ _ ω₁' _ hgu
        ext ⟨u, a⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, f, Prod.mk.injEq, hgu]
        cases useB
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          constructor
          · rintro ⟨⟨A, Λ⟩, hu, _⟩
            exact ⟨(a - (1 : Kˣ) • uVec (bZ ω₁'.2.2), 1), hu, by simp⟩
          · rintro ⟨⟨A, Λ⟩, hu, _⟩
            exact ⟨(a - (1 : Kˣ) • uVec (bZ ω₁.2.2), 1), hu, by simp⟩)
      (by
        intro t _ ⟨A, Λ⟩
        set b := (f (t, (A, Λ))).2
        refine (congrArg Finset.card (?_ : _ =
            Finset.univ.image (fun Λ' : Kˣ =>
              (if useB then b - (Λ' : K) • uVec (bZ t.2.2) else b, Λ')))).trans ?_
        · ext ⟨A', Λ'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          cases useB
          · simp only [Bool.false_eq_true, ↓reduceIte, b, f]
            constructor
            · intro h; exact ⟨Λ', Prod.ext (Prod.mk.inj h).2.symm rfl⟩
            · rintro ⟨_, h1⟩
              exact Prod.ext rfl (congrArg Prod.fst h1).symm
          · simp only [↓reduceIte, b, f]
            constructor
            · intro h; exact ⟨Λ', Prod.ext (eq_sub_of_add_eq (Prod.mk.inj h).2).symm rfl⟩
            · rintro ⟨_, h1⟩
              have hA' := congrArg Prod.fst h1
              have hΛ' := congrArg Prod.snd h1
              dsimp only at hA' hΛ'
              exact Prod.ext rfl (by rw [← hA', ← hΛ', sub_add_cancel])
        · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_univ, hcardUnits])
    rw [hfib, hcardΩ₂_R]
    have hdiv : ((q : ℝ) ^ n * ((q : ℝ) - 1)) / ((q - 1 : ℕ) : ℝ) = (q : ℝ) ^ n := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; field_simp [hqm1R.ne']
    rw [hdiv, hN_eq, add_comm]
  -- 6-9. h {0,2}, h {1,2}, h {0,3}, h {1,3} = N + r
  have h_AC : h {0, 2} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy (μ.map (fun t => t.1)) := by
    have hne : ({0, 2} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ (fun ω => (ω.1.1, ω.2.1)) (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv0, hrv2, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hA, hx, _⟩; exact ⟨hx, hA⟩
      · rintro ⟨hx, hA⟩; refine ⟨hA, hx, ?_⟩; rw [hx, hA])]
    have hp := h_point_tag (fun t => t.1) false
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    exact hp
  have h_BC : h {1, 2} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy (μ.map (fun t => t.1)) := by
    have hne : ({1, 2} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ (fun ω => (ω.1.1, ω.2.1 + (ω.2.2 : K) • uVec (bZ ω.1.2.2))) (by
      intro ω₁ ω₂ h1 h2
      have hinv1 : cos (L_sub ω₁.1.1) (ω₁.2.1 + (ω₁.2.2 : K) • uVec (bZ ω₁.1.2.2)) =
          cos (L_sub ω₁.1.1) ω₁.2.1 := by
        rw [hcos_eq]; simpa using hu_mem_L _ _ _ h1 ω₁.2.2
      have hinv2 : cos (L_sub ω₂.1.1) (ω₂.2.1 + (ω₂.2.2 : K) • uVec (bZ ω₂.1.2.2)) =
          cos (L_sub ω₂.1.1) ω₂.2.1 := by
        rw [hcos_eq]; simpa using hu_mem_L _ _ _ h2 ω₂.2.2
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv1, hrv2, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hB, hx, _⟩; exact ⟨hx, hB⟩
      · rintro ⟨hx, hB⟩; refine ⟨hB, hx, ?_⟩; rw [← hinv1, ← hinv2, hx, hB])]
    have hp := h_point_tag (fun t => t.1) true
    simp only [↓reduceIte] at hp
    exact hp
  have h_AD : h {0, 3} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy (μ.map (fun t => t.1)) := by
    have hne : ({0, 3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ (fun ω => (ω.1.2.1, ω.2.1)) (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv0, hrv3, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hA, hy, _⟩; exact ⟨hy, hA⟩
      · rintro ⟨hy, hA⟩; refine ⟨hA, hy, ?_⟩; rw [hy, hA])]
    have hp := h_point_tag (fun t => t.2.1) false
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    rw [hp, hsym]
  have h_BD : h {1, 3} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy (μ.map (fun t => t.1)) := by
    have hne : ({1, 3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ (fun ω => (ω.1.2.1, ω.2.1 + (ω.2.2 : K) • uVec (bZ ω.1.2.2))) (by
      intro ω₁ ω₂ h1 h2
      have hinv1 : cos (R_sub ω₁.1.2.1) (ω₁.2.1 + (ω₁.2.2 : K) • uVec (bZ ω₁.1.2.2)) =
          cos (R_sub ω₁.1.2.1) ω₁.2.1 := by
        rw [hcos_eq]; simpa using hu_mem_R _ _ _ h1 ω₁.2.2
      have hinv2 : cos (R_sub ω₂.1.2.1) (ω₂.2.1 + (ω₂.2.2 : K) • uVec (bZ ω₂.1.2.2)) =
          cos (R_sub ω₂.1.2.1) ω₂.2.1 := by
        rw [hcos_eq]; simpa using hu_mem_R _ _ _ h2 ω₂.2.2
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv1, hrv3, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hB, hy, _⟩; exact ⟨hy, hB⟩
      · rintro ⟨hy, hB⟩; refine ⟨hB, hy, ?_⟩; rw [← hinv1, ← hinv2, hy, hB])]
    have hp := h_point_tag (fun t => t.2.1) true
    simp only [↓reduceIte] at hp
    rw [hp, hsym]
  -- 10. h {2, 3} = e + N - Q
  have h_CD : h {2, 3} = shannonEntropy μ + ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) - log2 (q : ℝ) := by
    have hne : ({2, 3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    let fCD (ω : (α × β × γ) × Ω₂) : (α × β) × Set G × Set G :=
      ((ω.1.1, ω.1.2.1), cos (L_sub ω.1.1) ω.2.1, cos (R_sub ω.1.2.1) ω.2.1)
    rw [hH_same _ fCD (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv2, hrv3, Sum.inr_injective.eq_iff,
        Sum.inl_injective.eq_iff, fCD, Prod.mk.injEq]
      tauto)]
    have hfib := shannonEntropy_uniform_fiber μ fCD (fun t => (t.1, t.2.1)) (q * (q - 1))
      (Nat.mul_pos (by omega) (by omega))
      (fun _ _ _ _ _ _ h => (Prod.mk.inj h).1)
      (fun ω₁ _ ω₁' _ hxy => by
        obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
        simp [fCD, hx, hy])
      (by
        intro t ht ⟨A, Λ⟩
        have hjoint := EntropyCosetRows.joint (L_sub t.1).toAddSubgroup (R_sub t.2.1).toAddSubgroup A
        have hcardJ : (Finset.univ.filter fun A' : G =>
            cos (L_sub t.1) A' = cos (L_sub t.1) A ∧ cos (R_sub t.2.1) A' = cos (R_sub t.2.1) A).card =
            q := by
          have h1 : (Finset.univ.filter fun A' : G =>
              (cos (L_sub t.1) A', cos (R_sub t.2.1) A') = (cos (L_sub t.1) A, cos (R_sub t.2.1) A)).card =
              Nat.card ↥(L_sub t.1 ⊓ R_sub t.2.1) := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            have hjoint' : Nat.card { b // (cos (L_sub t.1) b, cos (R_sub t.2.1) b) =
                (cos (L_sub t.1) A, cos (R_sub t.2.1) A) } =
                Nat.card ↥((L_sub t.1).toAddSubgroup ⊓ (R_sub t.2.1).toAddSubgroup) := hjoint
            exact hjoint'.trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl))
          rw [hLR_card t.1 t.2.1 t.2.2 ht] at h1
          refine (congrArg Finset.card ?_).trans h1
          ext A'; simp [Prod.mk.injEq]
        refine (congrArg Finset.card (?_ : _ =
            (Finset.univ.filter fun A' : G =>
              cos (L_sub t.1) A' = cos (L_sub t.1) A ∧ cos (R_sub t.2.1) A' = cos (R_sub t.2.1) A) ×ˢ
              (Finset.univ : Finset Kˣ))).trans ?_
        · ext ⟨A', Λ'⟩; rw [Finset.mem_product]; simp [fCD]
        · rw [Finset.card_product, hcardJ, Finset.card_univ, hcardUnits])
    rw [hfib, hdetZ, hcardΩ₂_R]
    have hdiv : ((q : ℝ) ^ n * ((q : ℝ) - 1)) / ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) ^ n / (q : ℝ) := by
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp [hqm1R.ne', hqR.ne']
    rw [hdiv, hlog_div _ _ (pow_pos hqR n) hqR, hN_eq]
    ring
  -- 11-12. h {0,2,3} and h {1,2,3} = N + e
  have h_ACD : h {0, 2, 3} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy μ := by
    have hne : ({0, 2, 3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ (fun ω => ((ω.1.1, ω.1.2.1), ω.2.1)) (by
      intro ω₁ ω₂ _ _
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv0, hrv2, hrv3, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hA, ⟨hx, _⟩, ⟨hy, _⟩⟩; exact ⟨⟨hx, hy⟩, hA⟩
      · rintro ⟨⟨hx, hy⟩, hA⟩; refine ⟨hA, ⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
        · rw [hx, hA]
        · rw [hy, hA])]
    have hp := h_point_tag (fun t => (t.1, t.2.1)) false
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    rw [hp, hdetZ]
  have h_BCD : h {1, 2, 3} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy μ := by
    have hne : ({1, 2, 3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ (fun ω => ((ω.1.1, ω.1.2.1), ω.2.1 + (ω.2.2 : K) • uVec (bZ ω.1.2.2))) (by
      intro ω₁ ω₂ h1 h2
      have hinvL1 : cos (L_sub ω₁.1.1) (ω₁.2.1 + (ω₁.2.2 : K) • uVec (bZ ω₁.1.2.2)) =
          cos (L_sub ω₁.1.1) ω₁.2.1 := by rw [hcos_eq]; simpa using hu_mem_L _ _ _ h1 ω₁.2.2
      have hinvL2 : cos (L_sub ω₂.1.1) (ω₂.2.1 + (ω₂.2.2 : K) • uVec (bZ ω₂.1.2.2)) =
          cos (L_sub ω₂.1.1) ω₂.2.1 := by rw [hcos_eq]; simpa using hu_mem_L _ _ _ h2 ω₂.2.2
      have hinvR1 : cos (R_sub ω₁.1.2.1) (ω₁.2.1 + (ω₁.2.2 : K) • uVec (bZ ω₁.1.2.2)) =
          cos (R_sub ω₁.1.2.1) ω₁.2.1 := by rw [hcos_eq]; simpa using hu_mem_R _ _ _ h1 ω₁.2.2
      have hinvR2 : cos (R_sub ω₂.1.2.1) (ω₂.2.1 + (ω₂.2.2 : K) • uVec (bZ ω₂.1.2.2)) =
          cos (R_sub ω₂.1.2.1) ω₂.2.1 := by rw [hcos_eq]; simpa using hu_mem_R _ _ _ h2 ω₂.2.2
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv1, hrv2, hrv3, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hB, ⟨hx, _⟩, ⟨hy, _⟩⟩; exact ⟨⟨hx, hy⟩, hB⟩
      · rintro ⟨⟨hx, hy⟩, hB⟩
        refine ⟨hB, ⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
        · rw [← hinvL1, ← hinvL2, hx, hB]
        · rw [← hinvR1, ← hinvR2, hy, hB])]
    have hp := h_point_tag (fun t => (t.1, t.2.1)) true
    simp only [↓reduceIte] at hp
    rw [hp, hdetZ]
  -- 13-15. h {0,1,2}, h {0,1,3}, h {0,1,2,3} = N + e + T
  have h_full_id : shannonEntropy (P_joint.map id) =
      ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) + shannonEntropy μ + log2 ((q : ℝ) - 1) := by
    have hfib := shannonEntropy_uniform_fiber μ (id : (α × β × γ) × Ω₂ → _) id 1 one_pos
      (fun _ _ _ _ _ _ h => (Prod.mk.inj h).1)
      (fun ω₁ _ ω₁' _ h => by simp only [id_eq] at h; rw [h])
      (fun t _ ω₂ => by
        refine (congrArg Finset.card (?_ : _ = {ω₂})).trans (Finset.card_singleton ω₂)
        ext ω₂'; simp)
    rw [hfib, probDist_map_id, hcardΩ₂_R, Nat.cast_one, div_one, hlog_mul _ _ (pow_pos hqR n) hqm1R, hN_eq]
    ring
  have h_ABC : h {0, 1, 2} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) +
      shannonEntropy μ + log2 ((q : ℝ) - 1) := by
    have hne : ({0, 1, 2} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ id (by
      intro ω₁ ω₂ h1 h2
      have hz1 : ω₁.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₁.1, h1, rfl⟩
      have hz2 : ω₂.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₂.1, h2, rfl⟩
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv0, hrv1, hrv2, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq, id_eq]
      constructor
      · rintro ⟨hA, hB, hx, _⟩
        rw [hA] at hB
        obtain ⟨hz, hΛ⟩ := hshift_inj _ hz1 _ hz2 _ _ (add_left_cancel hB)
        have ht : ω₁.1 = ω₂.1 := huniqY _ h1 _ h2 (Prod.ext hx hz)
        exact Prod.ext ht (Prod.ext hA hΛ)
      · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩)]
    exact h_full_id
  have h_ABD : h {0, 1, 3} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) +
      shannonEntropy μ + log2 ((q : ℝ) - 1) := by
    have hne : ({0, 1, 3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ id (by
      intro ω₁ ω₂ h1 h2
      have hz1 : ω₁.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₁.1, h1, rfl⟩
      have hz2 : ω₂.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₂.1, h2, rfl⟩
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv0, hrv1, hrv3, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq, id_eq]
      constructor
      · rintro ⟨hA, hB, hy, _⟩
        rw [hA] at hB
        obtain ⟨hz, hΛ⟩ := hshift_inj _ hz1 _ hz2 _ _ (add_left_cancel hB)
        have ht : ω₁.1 = ω₂.1 := huniqX _ h1 _ h2 (Prod.ext hy hz)
        exact Prod.ext ht (Prod.ext hA hΛ)
      · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩)]
    exact h_full_id
  have h_ABCD : h {0, 1, 2, 3} = ((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ) +
      shannonEntropy μ + log2 ((q : ℝ) - 1) := by
    have hne : ({0, 1, 2, 3} : Finset (Fin 4)).Nonempty := by decide
    simp only [h, if_pos hne]
    rw [hH_same _ id (by
      intro ω₁ ω₂ h1 h2
      have hz1 : ω₁.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₁.1, h1, rfl⟩
      have hz2 : ω₂.1.2.2 ∈ suppZ := (probSupp_map_iff μ _ _).mpr ⟨ω₂.1, h2, rfl⟩
      simp only [funext_iff, Subtype.forall, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hrv0, hrv1, hrv2, hrv3, Sum.inl_injective.eq_iff,
        Sum.inr_injective.eq_iff, Prod.mk.injEq, id_eq]
      constructor
      · rintro ⟨hA, hB, ⟨hx, _⟩, ⟨hy, _⟩⟩
        rw [hA] at hB
        obtain ⟨hz, hΛ⟩ := hshift_inj _ hz1 _ hz2 _ _ (add_left_cancel hB)
        have ht : ω₁.1 = ω₂.1 := huniqZ _ h1 _ h2 (Prod.ext hx hy)
        exact Prod.ext ht (Prod.ext hA hΛ)
      · rintro rfl; exact ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)]
    exact h_full_id
  have h_empty : h ∅ = 0 := by simp [h]
  -- Algebraic identities for P4, Icd4, V4, H4, and profile specialization
  have hlog_1m : log2 (1 - 1 / (q : ℝ)) = log2 ((q : ℝ) - 1) - log2 (q : ℝ) := by
    have h1 : (1 : ℝ) - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hqR.ne']
    rw [h1, hlog_div _ _ hqm1R hqR]
  have h2sm1 : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]; push_cast; ring
  have hsm1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; ring
  refine ⟨h, hh_ent, h_empty, h_A, h_B, h_AB, h_C, h_D, h_AC, h_BC, h_AD, h_BD,
    h_CD, h_ACD, h_BCD, h_ABC, h_ABD, h_ABCD, ?_, ?_, ?_, ?_, ?_⟩
  · -- P4 h = 4 * p
    simp only [P4, cDef4, dDef4, h_A, h_B, h_AB, h_AC, h_BC, h_AD, h_BD, h_ABC, h_ABD]
    ring
  · -- Icd4 h = 2 * r - e
    simp only [Icd4, h_C, h_D, h_CD, h2sm1]
    ring
  · -- V4 h = 2 * a - r - 3 * p + log2 (1 - 1/q)
    simp only [V4, J4, U4, W4, Icd4, h_A, h_B, h_AB, h_C, h_D, h_AC, h_BC, h_AD, h_BD,
      h_CD, h_ABC, h_ABD, hlog_1m, h2sm1]
    ring
  · -- H4 h = N + e + T
    exact h_ABCD
  · -- When r = a, h = profile4 ((s-1)Q) (Q-a) a p (a - 3p + log2(1 - 1/q))
    intro hra
    rw [hlog_1m]
    exact vandermonde_lift_profile_eq h
      (shannonEntropy (μ.map (fun t => t.1)))
      (shannonEntropy (μ.map (fun t => t.2.2)))
      (shannonEntropy μ)
      (log2 (q : ℝ)) (log2 ((q : ℝ) - 1)) (((2 * s - 1 : ℕ) : ℝ) * log2 (q : ℝ))
      s (by omega) (by rw [h2sm1])
      h_empty h_A h_B h_AB h_C h_D h_AC h_BC h_AD h_BD h_CD h_ACD h_BCD h_ABC h_ABD h_ABCD hra

end FieldLift

open Classical in
/-- **Proposition 1 (Asymmetric Tripartite Vandermonde Lift, `main.tex`).**
Works for any prime power `q` (`IsPrimePow q`) with `q ≥ |supp(Z)| + 2s`. -/
theorem prop_asymmetric_vandermonde_lift
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (μ : ProbDist (α × β × γ))
    (htri : ∀ x y z,
      (x, y) ∈ probSupp (μ.map (fun t => (t.1, t.2.1))) →
      (x, z) ∈ probSupp (μ.map (fun t => (t.1, t.2.2))) →
      (y, z) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2))) →
      (x, y, z) ∈ probSupp μ)
    (hdetZ : shannonEntropy (μ.map (fun t => (t.1, t.2.1))) = shannonEntropy μ)
    (hdetY : shannonEntropy (μ.map (fun t => (t.1, t.2.2))) = shannonEntropy μ)
    (hdetX : shannonEntropy (μ.map (fun t => (t.2.1, t.2.2))) = shannonEntropy μ)
    (hsym : shannonEntropy (μ.map (fun t => t.1)) = shannonEntropy (μ.map (fun t => t.2.1)))
    (s : ℕ) (hs : 2 ≤ s)
    (hdegX : ∀ x ∈ probSupp (μ.map (fun t => t.1)),
      (Finset.univ.filter fun z : γ => (x, z) ∈ probSupp (μ.map (fun t => (t.1, t.2.2)))).card ≤ s)
    (hdegY : ∀ y ∈ probSupp (μ.map (fun t => t.2.1)),
      (Finset.univ.filter fun z : γ => (y, z) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2)))).card ≤ s)
    (q : ℕ) (hq_pp : IsPrimePow q)
    (hq : (probSupp (μ.map (fun t => t.2.2))).card + 2 * s ≤ q) :
    let r := shannonEntropy (μ.map (fun t => t.1))
    let a := shannonEntropy (μ.map (fun t => t.2.2))
    let e := shannonEntropy μ
    let p := r + a - e
    let Q := log2 (q : ℝ)
    let T := log2 ((q : ℝ) - 1)
    let N := ((2 * s - 1 : ℕ) : ℝ) * Q
    ∃ h : Finset (Fin 4) → ℝ, IsEntropicVector 4 h ∧
      h ∅ = 0 ∧
      h {0} = N ∧ h {1} = N ∧
      h {0, 1} = N + a + T ∧
      h {2} = r + N - (s : ℝ) * Q ∧ h {3} = r + N - (s : ℝ) * Q ∧
      h {0, 2} = N + r ∧ h {1, 2} = N + r ∧ h {0, 3} = N + r ∧ h {1, 3} = N + r ∧
      h {2, 3} = e + N - Q ∧
      h {0, 2, 3} = N + e ∧ h {1, 2, 3} = N + e ∧
      h {0, 1, 2} = N + e + T ∧ h {0, 1, 3} = N + e + T ∧ h {0, 1, 2, 3} = N + e + T ∧
      P4 h = 4 * p ∧
      Icd4 h = 2 * r - e ∧
      V4 h = 2 * a - r - 3 * p + log2 (1 - 1 / (q : ℝ)) ∧
      H4 h = N + e + T ∧
      (r = a → h = profile4 (((s - 1 : ℕ) : ℝ) * Q) (Q - a) a p
        (a - 3 * p + log2 (1 - 1 / (q : ℝ)))) := by
  obtain ⟨p_nat, k_nat, hp_prime, hk_pos, hpk⟩ := (isPrimePow_nat_iff q).mp hq_pp
  haveI : Fact p_nat.Prime := ⟨hp_prime⟩
  letI : Fintype (GaloisField p_nat k_nat) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p_nat k_nat) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p_nat k_nat hk_pos.ne', hpk]
  simpa only [hcard] using
    prop_asymmetric_vandermonde_lift_field (K := GaloisField p_nat k_nat)
      μ htri hdetZ hdetY hdetX hsym s hs hdegX hdegY (hcard.symm ▸ hq)

end InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton
