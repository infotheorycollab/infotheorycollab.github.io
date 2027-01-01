module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Mixture
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Radius
public import Mathlib.Data.Set.Card

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real
open scoped Classical Pointwise

variable {g m k : ℕ} {r P : ℝ} {ι G : Type*} [Fintype ι] [Group G] [Fintype G]
variable {e : ι → G →* Circle}

def groupFactor (g : ℕ) := 2*weilFactor g^(g-1)
def stableCost (g : ℕ) := lead g * (scale g (g-1) * groupFactor g)
def shellCost (g : ℕ) :=
  scale g (g-1) * (3*groupFactor g) / cos (angle (g-1))

lemma groupFactor_pos (hg : 2 ≤ g) : 0 < groupFactor g := by
  unfold groupFactor
  exact mul_pos (by norm_num) (pow_pos (weilFactor_pos hg) _)

lemma phi_le (hg : 3 ≤ g) (P : ℝ) : phi g P ≤ lead g := by
  unfold phi
  split_ifs with hg3 hg4
  · subst g
    refine (min_le_left _ _).trans_eq ?_
    norm_num [lead, Real.cos_pi_div_three]
  · subst g
    refine (min_le_left _ _).trans_eq ?_
    norm_num [lead, Real.cos_pi_div_four]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact min_le_left _ _

lemma near_ncard (e : ι → G →* Circle) (L : ℝ) :
    (spectrum e L).ncard = (near e L).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [near, spectrum]

lemma size_group (D : CodeData e r g k) (hg : 2 ≤ g) (hr : Large g r)
    {T : Set G} (hT : spectrum e (threshold g (Fintype.card ι) k r) ⊆ T) :
    r^(g-1) ≤ groupFactor g * T.ncard := by
  apply (spectrum_size D hg hr).trans
  rw [← near_ncard]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_ncard hT))
    (groupFactor_pos hg).le

lemma growth_ncard {L : ℝ} (hL : 0 ≤ L)
    (hne : spectrum e L ^ m ≠ (Subgroup.closure (spectrum e L) : Set G)) :
    (m:ℝ) * (spectrum e L).ncard ≤ 3 * ((spectrum e L ^ m).ncard:ℝ) := by
  obtain ⟨_,_,_,hd⟩ := deficit_growth e hL m
  obtain ⟨ha,hb⟩ := hd hne
  have he := hb.trans (Nat.cast_le.mpr ha)
  simp only [Set.fintypeCard_eq_ncard] at he
  linarith

lemma growth_shell (D : CodeData e r g k) (hg : 3 ≤ g) (hr : Large g r)
    (hm : RadiusFacts g (Fintype.card ι) k r m)
    (hne : let B := spectrum e (threshold g (Fintype.card ι) k r)
           B ^ m ≠ (Subgroup.closure B : Set G)) :
    (Fintype.card ι:ℝ) ≤ nextLead g*r + (nextLead g+2*shellCost g)*rootConstant g *
      (rootError (Fintype.card ι) k r * r) := by
  let L := threshold g (Fintype.card ι) k r
  let B := spectrum e L
  let T := B^m
  have hl : 0 ≤ L := threshold_nonneg hr.unit _ _ _
  have h1 : (1:G) ∈ B := by show deficit e 1 ≤ L; rwa [deficit_one]
  let : Nonempty ι := ⟨D.start⟩
  let : Nonempty ↥T := ⟨⟨1, Set.one_mem_pow h1⟩⟩
  have ht : 0 < (T.ncard:ℝ) := by rw [← Set.fintypeCard_eq_ncard]; positivity
  have hr' := hr.pos
  have hc : 0 < cos (angle (g-1)) := by
    rw [← corr_first]
    exact (corr_bound _ _ (by omega)).1
  have hF := groupFactor_pos (show 2 ≤ g by omega)
  have hn : 0 ≤ (g:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ g by omega))
  have hn' : 0 ≤ nextLead g := by
    unfold nextLead
    rw [← angle_next (by omega)]
    positivity
  have hE : 0 ≤ shellCost g := by unfold shellCost scale; positivity
  apply hm.transfer le_rfl hn' hE
  have h := fejer_bound D.toTraceData (by omega) hr.unit (M := g-1) (by omega)
    (Function.Embedding.subtype (· ∈ T)) (R := (m:ℝ)^2*L) (fun b => deficit_pow e hl m b.2)
  rw [Set.fintypeCard_eq_ncard, Nat.sub_add_cancel (by omega)] at h
  rw [nextLead, ← angle_next (by omega)]
  refine h.trans (add_le_add le_rfl ?_)
  have hs : r^(g-1) ≤ groupFactor g * B.ncard := size_group D (by omega) hr (Set.Subset.refl _)
  have hp : (m:ℝ) * B.ncard ≤ 3 * (T.ncard:ℝ) := growth_ncard hl hne
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm.positive
  have hd : r^g*m ≤ 3*groupFactor g*T.ncard*r := by
    rw [show r^g = r^(g-1)*r by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    linarith [mul_le_mul_of_nonneg_right hs (mul_pos hr' hm').le,
      mul_le_mul_of_nonneg_right hp (mul_pos hF hr').le]
  have hscale : 0 ≤ scale g (g-1) := by unfold scale; positivity
  unfold shellCost
  field_simp
  linarith [mul_le_mul_of_nonneg_left hd hscale]

lemma ratio_upper (D : CodeData e r g k) (hg : 2 ≤ g) (hr : Large g r)
    {T : Set G} (hT : spectrum e (threshold g (Fintype.card ι) k r) ⊆ T) (ht : 0 < T.ncard) :
    subgroupRatio g r T.ncard ≤ weilFactor g^(g-1) + groupFactor g * loss g / r := by
  have hs := spectrum_lower D hg hr.unit hr.genus
  rw [← near_ncard] at hs
  have ht' : 0 < (T.ncard:ℝ) := by exact_mod_cast ht
  have hu := hs.trans (Nat.cast_le.mpr (Set.ncard_le_ncard hT))
  have hf := weilFactor_pos hg
  rw [div_le_iff₀ (pow_pos hf _)] at hu
  have hd := size_group D hg hr hT
  have hl : 0 ≤ loss g := by unfold loss tailFactor; positivity
  rw [subgroupRatio, div_le_iff₀ ht', add_mul, div_mul_eq_mul_div]
  rw [sub_mul, div_mul_eq_mul_div, one_mul] at hu
  have haux := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hl) hr.pos.le
  rw [mul_left_comm (loss g), ← mul_assoc] at haux
  linarith

lemma growth_stable (D : CodeData e r g k) (hg : 3 ≤ g) (hr : Large g r)
    (hm : RadiusFacts g (Fintype.card ι) k r m)
    (he : let B := spectrum e (threshold g (Fintype.card ι) k r)
          B ^ m = (Subgroup.closure B : Set G)) :
    let B := spectrum e (threshold g (Fintype.card ι) k r)
    let H := (Subgroup.closure B : Set G)
    let P := subgroupRatio g r H.ncard
    (Fintype.card ι:ℝ) ≤ phi g P*r + (lead g+2*stableCost g)*rootConstant g *
      (rootError (Fintype.card ι) k r * r) := by
  intro B H P
  let L := threshold g (Fintype.card ι) k r
  let : Nonempty ι := ⟨D.start⟩
  let : Nonempty ↥H := ⟨⟨1, (Subgroup.closure B).one_mem⟩⟩
  have ht : 0 < (H.ncard:ℝ) := by rw [← Set.fintypeCard_eq_ncard]; positivity
  have hr' := hr.pos
  have hF := groupFactor_pos (show 2 ≤ g by omega)
  have hc := lead_one hg
  have hc' : 0 < lead g := by linarith
  have hL : 0 ≤ scale g (g-1) := by unfold scale; positivity
  have hE : 0 ≤ stableCost g := by unfold stableCost; positivity
  apply hm.transfer (phi_le hg P) hc'.le hE
  let t := Function.Embedding.subtype (· ∈ H)
  have hb (i : H) : deficit e (t i) ≤ (m:ℝ)^2*L :=
    deficit_pow e (threshold_nonneg hr.unit _ _ _) m (by rw [show B^m = H from he]; exact i.2)
  have hx := mixed_bound D.toTraceData hr.unit hg t hb
  rw [Set.fintypeCard_eq_ncard] at hx
  have hp : 0 ≤ P := by unfold P subgroupRatio; positivity
  have hu := Mix.optimized hx hg hp
  rw [div_le_iff₀ (show 0 < r + scale g (g-1)*P by positivity), mul_add] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  have hB : B ⊆ H := Subgroup.subset_closure
  have hP : P ≤ groupFactor g := (div_le_iff₀ ht).mpr (size_group D (by omega) hr hB)
  have hmul : 1 ≤ r/(m:ℝ) := (one_le_div (by exact_mod_cast hm.positive : 0 < (m:ℝ))).mpr hm.upper
  refine le_trans ?_ (le_mul_of_one_le_right hE hmul)
  exact mul_le_mul (phi_le hg P) (mul_le_mul_of_nonneg_left hP hL) (by positivity) hc'.le

/-- The two alternatives of Theorem 2 with explicit genus-only remainders. -/
theorem dichotomy (D : CodeData e r g k) (hg : 3 ≤ g) (hr : Large g r)
    (hl : 1 ≤ log (r^2))
    (hh : 8*((g:ℝ)+5)*log (r^2) ≤ (min k (Fintype.card ι-k):ℕ)) :
    let n := Fintype.card ι
    let m := radius g n k r
    let B := spectrum e (threshold g n k r)
    let H := (Subgroup.closure B : Set G)
    let P := subgroupRatio g r H.ncard
    1 ≤ m ∧ (1-loss g/r)*r^(g-1) / weilFactor g^(g-1) ≤ H.ncard ∧
    P ≤ weilFactor g^(g-1) + groupFactor g * loss g / r ∧
    (B^m ≠ H → (n:ℝ) ≤ nextLead g*r + (nextLead g+2*shellCost g)*rootConstant g *
      (rootError n k r * r)) ∧
    (B^m = H → (n:ℝ) ≤ phi g P*r + (lead g+2*stableCost g)*rootConstant g *
      (rootError n k r * r)) := by
  intro n m B H P
  have hN : (n:ℝ) ≤ 3*r^2 := by
    have he := Fintype.card_le_of_injective _ D.points.injective
    rw [Fintype.card_fin] at he
    have hu : (n:ℝ) ≤ D.size 0 := Nat.cast_le.mpr he
    have h := D.weil 0
    rw [zero_add, pow_one] at h
    nlinarith [hr.unit, mul_le_mul_of_nonneg_right hr.genus hr.pos.le]
  have hm := floor_radius hr.unit hl hN hh
  have hB : B ⊆ H := Subgroup.subset_closure
  have ht : 0 < H.ncard := (Set.ncard_pos (Set.toFinite H)).mpr ⟨1,(Subgroup.closure B).one_mem⟩
  refine ⟨hm.positive, ?_, ratio_upper D (by omega) hr hB ht,
    growth_shell D hg hr hm, growth_stable D hg hr hm⟩
  have h := spectrum_lower D (by omega) hr.unit hr.genus
  rw [← near_ncard] at h
  exact h.trans (Nat.cast_le.mpr (Set.ncard_le_ncard hB))

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
