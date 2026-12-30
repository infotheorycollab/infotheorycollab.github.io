import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Family
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Information
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SideEntropy
import InfoTheory.Bridge.CoverThomas
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational Packing
open scoped Classical

namespace EntropyChain

def condEnt {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  shannonEntropy (P.map (fun ω => (X ω, Y ω))) - shannonEntropy (P.map Y)

def mi {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  mutualInfo (P.map (fun ω => (X ω, Y ω)))

def cmi {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condMutualInfo (P.map (fun ω => (X ω, Y ω, Z ω)))

theorem map_comp {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply probDist_eq_of_pmf
  intro c
  simp only [ProbDist.map, Function.comp_apply]
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then P.pmf a else 0 else 0) =
      ∑ a : α, if g b = c ∧ f a = b then P.pmf a else 0 := by
    intro b; by_cases h : g b = c <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (mem_univ (f a)) h

theorem shannonEntropy_map_inj {α β : Type} [Fintype α] [Fintype β]
    (P : ProbDist α) {f : α → β} (hf : Function.Injective f) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  unfold shannonEntropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpmf : (P.map f).pmf (f a) = P.pmf a := by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [hf.ne hne]
      · intro h; exact absurd (mem_univ a) h
    rw [hpmf]
  · intro b _ hb
    have hzero : (P.map f).pmf b = 0 := by
      simp only [ProbDist.map]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, mem_univ a, h⟩)
      simp [hne]
    rw [hzero]; simp [negPLogP]

theorem shannonEntropy_map_comp_inj {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    shannonEntropy (P.map (f ∘ X)) = shannonEntropy (P.map X) := by
  rw [← map_comp, shannonEntropy_map_inj _ hf]

theorem cmi_unfold {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi P X Y Z =
      shannonEntropy (P.map (fun ω => (X ω, Z ω))) +
      shannonEntropy (P.map (fun ω => (Y ω, Z ω))) -
      shannonEntropy (P.map (fun ω => (X ω, Y ω, Z ω))) -
      shannonEntropy (P.map Z) := by
  simp only [cmi, condMutualInfo, map_comp, Function.comp_def]

theorem mi_unfold {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) :
    mi P X Y =
      shannonEntropy (P.map X) + shannonEntropy (P.map Y) -
      shannonEntropy (P.map (fun ω => (X ω, Y ω))) := by
  have hfst : (P.map (fun ω => (X ω, Y ω))).fst = P.map X := by
    apply probDist_eq_of_pmf; intro a
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (Y ω)]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ (Y ω)) h
  have hsnd : (P.map (fun ω => (X ω, Y ω))).snd = P.map Y := by
    apply probDist_eq_of_pmf; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ (X ω)) h
  simp only [mi, mutualInfo, hfst, hsnd]

theorem cmi_nonneg {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ cmi P X Y Z :=
  Bridge.condMutualInfo_nonneg _

theorem cmi_symm {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi P X Y Z = cmi P Y X Z := by
  rw [cmi_unfold, cmi_unfold]
  have h3 : shannonEntropy (P.map (fun ω => (X ω, Y ω, Z ω))) =
      shannonEntropy (P.map (fun ω => (Y ω, X ω, Z ω))) := by
    have hinj : Function.Injective (fun t : α × β × γ => (t.2.1, t.1, t.2.2)) := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
    exact (shannonEntropy_map_comp_inj P (fun ω => (X ω, Y ω, Z ω)) hinj).symm
  rw [h3]; ring

theorem cmi_const_left {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (c : α) (Y : Ω → β) (Z : Ω → γ) :
    cmi P (fun _ => c) Y Z = 0 := by
  rw [cmi_unfold]
  have h1 : shannonEntropy (P.map (fun ω => (c, Z ω))) = shannonEntropy (P.map Z) :=
    shannonEntropy_map_comp_inj P Z (f := fun z => (c, z)) (fun _ _ h => (Prod.mk.inj h).2)
  have h2 : shannonEntropy (P.map (fun ω => (c, Y ω, Z ω))) =
      shannonEntropy (P.map (fun ω => (Y ω, Z ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (Y ω, Z ω)) (f := fun yz => (c, yz.1, yz.2))
      (fun _ _ h => (Prod.mk.inj h).2)
  rw [h1, h2]; ring

theorem cmi_const_right {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (c : β) (Z : Ω → γ) :
    cmi P X (fun _ => c) Z = 0 := by
  rw [cmi_symm]; exact cmi_const_left P c X Z

theorem cmi_const_cond {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (c : γ) :
    cmi P X Y (fun _ => c) = mi P X Y := by
  rw [cmi_unfold, mi_unfold]
  have h1 : shannonEntropy (P.map (fun ω => (X ω, c))) = shannonEntropy (P.map X) :=
    shannonEntropy_map_comp_inj P X (f := fun x => (x, c)) (fun _ _ h => (Prod.mk.inj h).1)
  have h2 : shannonEntropy (P.map (fun ω => (Y ω, c))) = shannonEntropy (P.map Y) :=
    shannonEntropy_map_comp_inj P Y (f := fun y => (y, c)) (fun _ _ h => (Prod.mk.inj h).1)
  have h3 : shannonEntropy (P.map (fun ω => (X ω, Y ω, c))) =
      shannonEntropy (P.map (fun ω => (X ω, Y ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (X ω, Y ω)) (f := fun xy => (xy.1, xy.2, c))
      (fun _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
  rw [h1, h2, h3, shannonEntropy_map_const]; ring

theorem cmi_eq_condEnt_sub {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi P X Y Z = condEnt P X Z - condEnt P X (fun ω => (Y ω, Z ω)) := by
  rw [cmi_unfold, condEnt, condEnt]
  ring

theorem cmi_chain {Ω α β δ γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype δ] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → δ) (Z : Ω → γ) :
    cmi P X (fun ω => (Y ω, W ω)) Z = cmi P X Y Z + cmi P X W (fun ω => (Y ω, Z ω)) := by
  rw [cmi_unfold, cmi_unfold, cmi_unfold]
  have h1 : shannonEntropy (P.map (fun ω => (Y ω, W ω, Z ω))) =
      shannonEntropy (P.map (fun ω => (W ω, Y ω, Z ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (W ω, Y ω, Z ω))
      (f := fun t => (t.2.1, t.1, t.2.2))
      (fun a b h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
  have h2 : shannonEntropy (P.map (fun ω => (X ω, (Y ω, W ω), Z ω))) =
      shannonEntropy (P.map (fun ω => (X ω, W ω, Y ω, Z ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (X ω, W ω, Y ω, Z ω))
      (f := fun t => (t.1, (t.2.2.1, t.2.1), t.2.2.2))
      (fun a b h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1.2 (Prod.ext h.2.1.1 h.2.2)))
  have h3 : shannonEntropy (P.map (fun ω => (X ω, Y ω, Z ω))) =
      shannonEntropy (P.map (fun ω => (X ω, (Y ω, Z ω)))) := rfl
  have h4 : shannonEntropy (P.map (fun ω => ((Y ω, W ω), Z ω))) =
      shannonEntropy (P.map (fun ω => (Y ω, W ω, Z ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (Y ω, W ω, Z ω))
      (f := fun t => ((t.1, t.2.1), t.2.2))
      (fun a b h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2))
  rw [h4, h1, h2, h3]; ring

theorem gain_eq_cmi {X Y G : Type} [Fintype X] [Fintype Y] [Fintype G]
    (p : ProbDist X) (W : X → ProbDist Y) (g : X → G) :
    gain p W g = cmi (join p W) Prod.fst Prod.snd (g ∘ Prod.fst) := by
  let J := join p W
  have hJ : ∀ x y, J.pmf (x, y) = p.pmf x * (W x).pmf y := fun _ _ => rfl
  have hX : shannonEntropy (J.map (fun xy => (xy.1, g xy.1))) = shannonEntropy p := by
    have h1 : J.map (fun xy => (xy.1, g xy.1)) = p.map (fun x => (x, g x)) := by
      apply probDist_eq_of_pmf; rintro ⟨x, t⟩
      simp only [ProbDist.map, J, join, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hx : x' = x ∧ g x' = t
      · simp [hx, ← mul_sum, ProbDist.sum_one]
      · simp [hx]
    rw [h1, shannonEntropy_map_inj p (fun _ _ h => (Prod.mk.inj h).1)]
  have hXY : shannonEntropy (J.map (fun xy => (xy.1, xy.2, g xy.1))) = shannonEntropy J :=
    shannonEntropy_map_inj J (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
  have hG_pmf : ∀ t, (J.map (g ∘ Prod.fst)).pmf t = ∑ x, if g x = t then p.pmf x else 0 := by
    intro t
    simp only [ProbDist.map, Function.comp_apply, J, join, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : g x = t
    · simp [h, ← mul_sum, ProbDist.sum_one]
    · simp [h]
  have hYG_pmf : ∀ y t, (J.map (fun xy => (xy.2, g xy.1))).pmf (y, t) =
      ∑ x, if g x = t then p.pmf x * (W x).pmf y else 0 := by
    intro y t
    simp only [ProbDist.map, J, join, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y]
    · by_cases h : g x = t <;> simp [h]
    · intro y' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ y) h
  rw [cmi_unfold]
  simp only [Function.comp_apply]
  change gain p W g = shannonEntropy (J.map (fun xy => (xy.1, g xy.1))) +
    shannonEntropy (J.map (fun xy => (xy.2, g xy.1))) -
    shannonEntropy (J.map (fun xy => (xy.1, xy.2, g xy.1))) -
    shannonEntropy (J.map (g ∘ Prod.fst))
  rw [hX, hXY]
  -- Expand all four entropies as sums over (x, y) weighted by p(x) W(y|x)
  have hS1 : shannonEntropy p = ∑ x, p.pmf x * ∑ y, (W x).pmf y * (if p.pmf x = 0 then 0 else -log2 (p.pmf x)) := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_mul, ProbDist.sum_one, one_mul]
    unfold negPLogP
    by_cases hp : p.pmf x = 0
    · simp [hp]
    · have hp_pos : 0 < p.pmf x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
      simp [hp, hp_pos.not_ge]
  have hS2 : shannonEntropy J = ∑ x, p.pmf x * ∑ y, (W x).pmf y *
      (if p.pmf x * (W x).pmf y = 0 then 0 else -log2 (p.pmf x * (W x).pmf y)) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hJ]
    unfold negPLogP
    by_cases h0 : p.pmf x * (W x).pmf y = 0
    · simp [h0, mul_assoc]
    · have hpos : 0 < p.pmf x * (W x).pmf y :=
        lt_of_le_of_ne (mul_nonneg (p.nonneg x) ((W x).nonneg y)) (Ne.symm h0)
      simp [h0, hpos.not_ge]; ring
  have hS3 : shannonEntropy (J.map (g ∘ Prod.fst)) = ∑ x, p.pmf x * ∑ y, (W x).pmf y *
      (if fiber p g x = 0 then 0 else -log2 (fiber p g x)) := by
    unfold shannonEntropy
    have hpull : ∀ t, negPLogP ((J.map (g ∘ Prod.fst)).pmf t) =
        ∑ x, if g x = t then p.pmf x * (if fiber p g x = 0 then 0 else -log2 (fiber p g x)) else 0 := by
      intro t
      rw [hG_pmf t]
      unfold negPLogP
      by_cases hs : ∑ x, (if g x = t then p.pmf x else 0) ≤ 0
      · rw [if_pos hs]
        have hsum0 : ∑ x, (if g x = t then p.pmf x else 0) = 0 :=
          le_antisymm hs (sum_nonneg fun x _ => by split <;> [exact p.nonneg x; exact le_rfl])
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hg : g x = t
        · have hx0 : p.pmf x = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by
              split <;> [exact p.nonneg u; exact le_rfl])).mp hsum0 x (mem_univ x)
            simpa [hg] using this
          simp [hg, hx0]
        · simp [hg]
      · rw [if_neg hs]
        have hpos : 0 < ∑ x, (if g x = t then p.pmf x else 0) := lt_of_not_ge hs
        rw [neg_mul, sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hg : g x = t
        · have hf : fiber p g x = ∑ u, if g u = t then p.pmf u else 0 := by
            simp only [fiber, hg]
          rw [if_pos hg, if_pos hg, hf, if_neg hpos.ne']; ring
        · simp [hg]
    simp_rw [hpull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (g x)]
    · simp [← sum_mul, ProbDist.sum_one]
    · intro t _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ (g x)) h
  have hS4 : shannonEntropy (J.map (fun xy => (xy.2, g xy.1))) =
      ∑ x, p.pmf x * ∑ y, (W x).pmf y *
        (if jointMass p W g x y = 0 then 0 else -log2 (jointMass p W g x y)) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    have hpull : ∀ y t, negPLogP ((J.map (fun xy => (xy.2, g xy.1))).pmf (y, t)) =
        ∑ x, if g x = t then p.pmf x * (W x).pmf y *
          (if jointMass p W g x y = 0 then 0 else -log2 (jointMass p W g x y)) else 0 := by
      intro y t
      rw [hYG_pmf y t]
      unfold negPLogP
      by_cases hs : ∑ x, (if g x = t then p.pmf x * (W x).pmf y else 0) ≤ 0
      · rw [if_pos hs]
        have hsum0 : ∑ x, (if g x = t then p.pmf x * (W x).pmf y else 0) = 0 :=
          le_antisymm hs (sum_nonneg fun x _ => by
            split <;> [exact mul_nonneg (p.nonneg x) ((W x).nonneg y); exact le_rfl])
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hg : g x = t
        · have hx0 : p.pmf x * (W x).pmf y = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by
              split <;> [exact mul_nonneg (p.nonneg u) ((W u).nonneg y); exact le_rfl])).mp hsum0 x (mem_univ x)
            simpa [hg] using this
          simp [hg, hx0]
        · simp [hg]
      · rw [if_neg hs]
        have hpos : 0 < ∑ x, (if g x = t then p.pmf x * (W x).pmf y else 0) := lt_of_not_ge hs
        rw [neg_mul, sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hg : g x = t
        · have hf : jointMass p W g x y = ∑ u, if g u = t then p.pmf u * (W u).pmf y else 0 := by
            simp only [jointMass, hg]
          rw [if_pos hg, if_pos hg, hf, if_neg hpos.ne']; ring
        · simp [hg]
    simp_rw [hpull]
    trans ∑ y, ∑ x, p.pmf x * (W x).pmf y *
        (if jointMass p W g x y = 0 then 0 else -log2 (jointMass p W g x y))
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (g x)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (g x)) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hS1, hS2, hS3, hS4]
  unfold gain
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : p.pmf x = 0
  · simp [hp]
  have hp_pos : 0 < p.pmf x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
  have hf_pos : 0 < fiber p g x := by
    calc 0 < p.pmf x := hp_pos
      _ ≤ fiber p g x := by
        unfold fiber
        have hle := Finset.single_le_sum (f := fun u => if g u = g x then p.pmf u else 0)
          (fun u _ => by split <;> [exact p.nonneg u; exact le_rfl]) (mem_univ x)
        simpa using hle
  rw [← mul_add, ← mul_sub, ← mul_sub]
  congr 1
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hw : (W x).pmf y = 0
  · simp [hw]
  have hw_pos : 0 < (W x).pmf y := lt_of_le_of_ne ((W x).nonneg y) (Ne.symm hw)
  have hpw_pos : 0 < p.pmf x * (W x).pmf y := mul_pos hp_pos hw_pos
  have hjm_pos : 0 < jointMass p W g x y := by
    calc 0 < p.pmf x * (W x).pmf y := hpw_pos
      _ ≤ jointMass p W g x y := by
        unfold jointMass
        have hle := Finset.single_le_sum (f := fun u => if g u = g x then p.pmf u * (W u).pmf y else 0)
          (fun u _ => by split <;> [exact mul_nonneg (p.nonneg u) ((W u).nonneg y); exact le_rfl])
          (mem_univ x)
        simpa using hle
  rw [← mul_add, ← mul_sub, ← mul_sub]
  congr 1
  rw [if_neg hp, if_neg hjm_pos.ne', if_neg hpw_pos.ne', if_neg hf_pos.ne']
  rw [Bridge.log2_div_pos (mul_pos hw_pos hf_pos) hjm_pos,
      Bridge.log2_mul_pos hw_pos hf_pos, Bridge.log2_mul_pos hp_pos hw_pos]
  ring

end EntropyChain

open Lean in
run_cmd do
  for n in #[``EntropyChain.shannonEntropy_map_inj, ``EntropyChain.cmi_nonneg,
      ``EntropyChain.cmi_symm, ``EntropyChain.cmi_const_left, ``EntropyChain.cmi_const_right,
      ``EntropyChain.cmi_const_cond, ``EntropyChain.cmi_chain, ``EntropyChain.gain_eq_cmi] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
