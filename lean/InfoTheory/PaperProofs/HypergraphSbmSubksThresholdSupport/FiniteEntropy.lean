import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Conditional entropy of finite weights in nats, chain rule and the
leave-one-block-out lower bound. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {S : Type*} [Fintype S]

/-- Entropy of an unnormalized weight, `X * H(x / X)` with `X = ∑ x`. For the
joint weights `x_b = P(·, b)` the sum over `b` is the conditional entropy. -/
noncomputable def weightEntropy (x : S → ℝ) : ℝ :=
  ∑ s, Real.negMulLog (x s) - Real.negMulLog (∑ s, x s)

theorem weightEntropy_eq_mul {x : S → ℝ} (hx : 0 < ∑ s, x s) :
    weightEntropy x = (∑ s, x s) * ∑ s, Real.negMulLog (x s / ∑ t, x t) := by
  set X := ∑ s, x s with hX
  have h (s : S) : X * Real.negMulLog (x s / X) = Real.negMulLog (x s) + x s * Real.log X := by
    by_cases h0 : x s = 0
    · simp [h0]
    rw [Real.negMulLog, Real.negMulLog, Real.log_div h0 hx.ne']
    field_simp
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun s _ => h s), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← hX, weightEntropy, ← hX, Real.negMulLog]
  ring

theorem weightEntropy_smul (x : S → ℝ) (c : ℝ) :
    weightEntropy (fun s => c * x s) = c * weightEntropy x := by
  unfold weightEntropy
  rw [← Finset.mul_sum]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem weightEntropy_of_sum_eq_zero {x : S → ℝ} (hx : ∀ s, 0 ≤ x s) (h : ∑ s, x s = 0) :
    weightEntropy x = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hx s)).mp h
  unfold weightEntropy
  rw [h, Finset.sum_eq_zero (fun s hs => by rw [hz s hs, Real.negMulLog_zero])]
  simp

theorem weightEntropy_nonneg {x : S → ℝ} (hx : ∀ s, 0 ≤ x s) : 0 ≤ weightEntropy x := by
  rcases (Finset.sum_nonneg (fun s (_ : s ∈ univ) => hx s)).eq_or_lt with h | h
  · rw [weightEntropy_of_sum_eq_zero hx h.symm]
  rw [weightEntropy_eq_mul h]
  refine mul_nonneg h.le (Finset.sum_nonneg fun s _ => Real.negMulLog_nonneg ?_ ?_)
  · exact div_nonneg (hx s) h.le
  · exact (div_le_one h).mpr (Finset.single_le_sum (fun t _ => hx t) (mem_univ s))

theorem weightEntropy_add_le {x y : S → ℝ} (hx : ∀ s, 0 ≤ x s) (hy : ∀ s, 0 ≤ y s) :
    weightEntropy x + weightEntropy y ≤ weightEntropy (fun s => x s + y s) := by
  rcases (Finset.sum_nonneg (fun s (_ : s ∈ univ) => hx s)).eq_or_lt with h | hX
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hx s)).mp h.symm
    have : (fun s => x s + y s) = y := by
      funext s
      rw [hz s (mem_univ s), zero_add]
    rw [weightEntropy_of_sum_eq_zero hx h.symm, this, zero_add]
  rcases (Finset.sum_nonneg (fun s (_ : s ∈ univ) => hy s)).eq_or_lt with h | hY
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hy s)).mp h.symm
    have : (fun s => x s + y s) = x := by
      funext s
      rw [hz s (mem_univ s), add_zero]
    rw [weightEntropy_of_sum_eq_zero hy h.symm, this, add_zero]
  have hs : ∑ s, (x s + y s) = (∑ s, x s) + ∑ s, y s := Finset.sum_add_distrib
  have hpos : 0 < ∑ s, (x s + y s) := by rw [hs]; positivity
  rw [weightEntropy_eq_mul hX, weightEntropy_eq_mul hY, weightEntropy_eq_mul hpos, hs]
  set X := ∑ s, x s
  set Y := ∑ s, y s
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have ha : 0 ≤ X / (X + Y) := by positivity
  have hb : 0 ≤ Y / (X + Y) := by positivity
  have hab : X / (X + Y) + Y / (X + Y) = 1 := by field_simp
  have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (div_nonneg (hx s) hX.le))
    (Set.mem_Ici.mpr (div_nonneg (hy s) hY.le)) ha hb hab
  simp only [smul_eq_mul] at hc
  have he : X / (X + Y) * (x s / X) + Y / (X + Y) * (y s / Y) = (x s + y s) / (X + Y) := by
    field_simp
  rw [he] at hc
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ X + Y)
  refine le_trans (le_of_eq ?_) hm
  field_simp

theorem sum_weightEntropy_le {B : Type*} (T : Finset B) {x : B → S → ℝ}
    (hx : ∀ b s, 0 ≤ x b s) :
    ∑ b ∈ T, weightEntropy (x b) ≤ weightEntropy (fun s => ∑ b ∈ T, x b s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [weightEntropy]
  | insert b T hb ih =>
    rw [Finset.sum_insert hb]
    simp only [Finset.sum_insert hb]
    exact (add_le_add_right ih _).trans
      (weightEntropy_add_le (hx b) (fun s => Finset.sum_nonneg fun b' _ => hx b' s))

/-- The entropy is at most the mass times the log of the support size. -/
theorem weightEntropy_le_log_card {x : S → ℝ} (hx : ∀ s, 0 ≤ x s) (T : Finset S)
    (hT : T.Nonempty) (hs : ∀ s, s ∉ T → x s = 0) :
    weightEntropy x ≤ (∑ s, x s) * Real.log T.card := by
  have hcard : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  rcases (Finset.sum_nonneg (fun s (_ : s ∈ univ) => hx s)).eq_or_lt with h | hX
  · rw [weightEntropy_of_sum_eq_zero hx h.symm, ← h, zero_mul]
  rw [weightEntropy_eq_mul hX]
  refine mul_le_mul_of_nonneg_left ?_ hX.le
  set X := ∑ s, x s with hXdef
  have hsub : ∑ s, Real.negMulLog (x s / X) = ∑ s ∈ T, Real.negMulLog (x s / X) := by
    refine (Finset.sum_subset (subset_univ T) fun s _ hsT => ?_).symm
    rw [hs s hsT, zero_div, Real.negMulLog_zero]
  have hsum : ∑ s ∈ T, x s / X = 1 := by
    rw [← Finset.sum_div, Finset.sum_subset (subset_univ T) fun s _ hsT => hs s hsT, ← hXdef,
      div_self hX.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := T) (w := fun _ => 1 / (T.card : ℝ))
    (p := fun s => x s / X) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun s _ => div_nonneg (hx s) hX.le)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hsum, mul_one] at hj
  rw [hsub]
  have he : Real.negMulLog (1 / (T.card : ℝ)) = 1 / (T.card : ℝ) * Real.log T.card := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [he] at hj
  exact le_of_mul_le_mul_left hj (by positivity)

section Partition

variable {A B C : Type*}

/-- Mass of the atom of `f` that contains `s`. -/
noncomputable def atomMass [DecidableEq A] (x : S → ℝ) (f : S → A) (s : S) : ℝ :=
  ∑ t with f t = f s, x t

/-- Entropy of `f` under the weight `x`, written as an average surprise. -/
noncomputable def mapEntropy [DecidableEq A] (x : S → ℝ) (f : S → A) : ℝ :=
  ∑ s, x s * (-Real.log (atomMass x f s))

theorem le_atomMass [DecidableEq A] {x : S → ℝ} (hx : ∀ s, 0 ≤ x s) (f : S → A) (s : S) :
    x s ≤ atomMass x f s :=
  Finset.single_le_sum (fun t _ => hx t) (by simp)

theorem atomMass_congr [DecidableEq A] [DecidableEq B] (x : S → ℝ) {f : S → A} {g : S → B}
    (h : ∀ s t, f t = f s ↔ g t = g s) (s : S) : atomMass x f s = atomMass x g s := by
  unfold atomMass
  congr 1
  ext t
  simp [h s t]

theorem mapEntropy_congr [DecidableEq A] [DecidableEq B] (x : S → ℝ) {f : S → A} {g : S → B}
    (h : ∀ s t, f t = f s ↔ g t = g s) : mapEntropy x f = mapEntropy x g :=
  Finset.sum_congr rfl fun s _ => by rw [atomMass_congr x h]

theorem mapEntropy_eq [DecidableEq A] [Fintype A] (x : S → ℝ) (f : S → A) :
    mapEntropy x f = ∑ a, Real.negMulLog (∑ s with f s = a, x s) := by
  unfold mapEntropy
  rw [← Finset.sum_fiberwise univ f]
  apply Finset.sum_congr rfl
  intro a _
  have : ∀ s ∈ univ.filter (fun s => f s = a), x s * (-Real.log (atomMass x f s)) =
      x s * (-Real.log (∑ t with f t = a, x t)) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    unfold atomMass
    rw [hs.2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, Real.negMulLog]
  ring

theorem weightEntropy_eq_mapEntropy [DecidableEq S] (x : S → ℝ) :
    weightEntropy x = mapEntropy x id - mapEntropy x (fun _ => ()) := by
  rw [mapEntropy_eq, mapEntropy_eq]
  simp [weightEntropy, Finset.filter_eq']

theorem mapEntropy_mono [DecidableEq A] [DecidableEq B] {x : S → ℝ} (hx : ∀ s, 0 ≤ x s)
    {f : S → A} {g : S → B} (h : ∀ s t, f t = f s → g t = g s) :
    mapEntropy x g ≤ mapEntropy x f := by
  apply Finset.sum_le_sum
  intro s _
  rcases (hx s).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  refine mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log ?_ ?_)) (hx s)
  · exact h0.trans_le (le_atomMass hx f s)
  · unfold atomMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hx t
    intro t ht
    simp only [Finset.mem_filter, mem_univ, true_and] at ht ⊢
    exact h s t ht

private theorem mapEntropy_pair_sub [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (x : S → ℝ) (f : S → A) (g' : S → B) :
    mapEntropy x (fun s => (f s, g' s)) - mapEntropy x g' =
      ∑ c, weightEntropy (fun a => ∑ s with (f s, g' s) = (a, c), x s) := by
  rw [mapEntropy_eq, mapEntropy_eq, Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold weightEntropy
  congr 2
  rw [← Finset.sum_fiberwise (univ.filter fun s => g' s = c) f]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.filter_filter]
  congr 1
  ext s
  simp [and_comm]

/-- Conditioning on more reduces entropy: `H(f | g) ≤ H(f | h ∘ g)`. -/
theorem mapEntropy_submodular [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A]
    [Fintype B] [Fintype C] {x : S → ℝ} (hx : ∀ s, 0 ≤ x s)
    (f : S → A) (g : S → B) (h : B → C) :
    mapEntropy x (fun s => (f s, g s)) - mapEntropy x g ≤
      mapEntropy x (fun s => (f s, h (g s))) - mapEntropy x (fun s => h (g s)) := by
  rw [mapEntropy_pair_sub x f g, mapEntropy_pair_sub x f (fun s => h (g s)), ← Finset.sum_fiberwise univ h]
  apply Finset.sum_le_sum
  intro c _
  refine (sum_weightEntropy_le _ (fun b a => Finset.sum_nonneg fun s _ => hx s)).trans
    (le_of_eq ?_)
  congr 1
  funext a
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun s => (f s, h (g s)) = (a, c))
    (t := univ.filter fun b => h b = c) (g := g) (by
      intro s hs
      simp only [Finset.mem_filter, mem_univ, true_and, Prod.mk.injEq] at hs ⊢
      exact hs.2)]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.filter_filter]
  congr 1
  ext s
  simp only [Finset.mem_filter, mem_univ, true_and, Prod.mk.injEq] at hb ⊢
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2, hb]⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

end Partition

section Blocks

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinates of `y` in `T`. -/
def restrictTo (T : Finset ι) (y : ι → κ) : ι → Option κ :=
  fun i => if i ∈ T then some (y i) else none

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem restrictTo_eq_iff (T : Finset ι) (y z : ι → κ) :
    restrictTo T z = restrictTo T y ↔ ∀ i ∈ T, z i = y i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [restrictTo, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ T
    · simp [restrictTo, hi, h i hi]
    · simp [restrictTo, hi]

/-- Mass of all configurations that agree with `y` on `T`. -/
noncomputable def agreeMass (x : (ι → κ) → ℝ) (T : Finset ι) (y : ι → κ) : ℝ :=
  ∑ z with ∀ i ∈ T, z i = y i, x z

theorem atomMass_restrictTo (x : (ι → κ) → ℝ) (T : Finset ι) (y : ι → κ) :
    atomMass x (restrictTo T) y = agreeMass x T y := by
  unfold atomMass agreeMass
  congr 1
  ext z
  simp [restrictTo_eq_iff]

private theorem block_step {x : (ι → κ) → ℝ} (hx : ∀ y, 0 ≤ x y) {T U b : Finset ι}
    (hT : T ⊆ U \ b) (hb : b ⊆ U) :
    mapEntropy x (restrictTo U) - mapEntropy x (restrictTo (U \ b)) ≤
      mapEntropy x (restrictTo (T ∪ b)) - mapEntropy x (restrictTo T) := by
  let cut : (ι → Option κ) → (ι → Option κ) := fun w i => if i ∈ T then w i else none
  have hcut (y : ι → κ) : cut (restrictTo (U \ b) y) = restrictTo T y := by
    funext i
    by_cases hi : i ∈ T
    · simp [cut, hi, restrictTo, hT hi]
    · simp [cut, hi, restrictTo]
  have h := mapEntropy_submodular hx (restrictTo b) (restrictTo (U \ b)) cut
  simp only [hcut] at h
  have h1 : mapEntropy x (restrictTo U) =
      mapEntropy x (fun y => (restrictTo b y, restrictTo (U \ b) y)) := by
    apply mapEntropy_congr
    intro y z
    simp only [Prod.mk.injEq, restrictTo_eq_iff, Finset.mem_sdiff]
    constructor
    · intro h
      exact ⟨fun i hi => h i (hb hi), fun i hi => h i hi.1⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hib : i ∈ b
      · exact h1 i hib
      · exact h2 i ⟨hi, hib⟩
  have h2 : mapEntropy x (restrictTo (T ∪ b)) =
      mapEntropy x (fun y => (restrictTo b y, restrictTo T y)) := by
    apply mapEntropy_congr
    intro y z
    simp only [Prod.mk.injEq, restrictTo_eq_iff, Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inr hi), fun i hi => h i (Or.inl hi)⟩
    · rintro ⟨h1, h2⟩ i (hi | hi)
      · exact h2 i hi
      · exact h1 i hi
  rw [h1, h2]
  exact h

private theorem block_sum {x : (ι → κ) → ℝ} (hx : ∀ y, 0 ≤ x y) {U : Finset ι}
    (P : Finset (Finset ι)) (hP : ∀ b ∈ P, b ⊆ U)
    (hd : (P : Set (Finset ι)).PairwiseDisjoint id) :
    ∑ b ∈ P, (mapEntropy x (restrictTo U) - mapEntropy x (restrictTo (U \ b))) ≤
      mapEntropy x (restrictTo (P.biUnion id)) - mapEntropy x (restrictTo ∅) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert b P hb ih =>
    rw [Finset.sum_insert hb, Finset.biUnion_insert]
    have hd' : (P : Set (Finset ι)).PairwiseDisjoint id :=
      hd.subset (by simp)
    have h1 := ih (fun c hc => hP c (mem_insert_of_mem hc)) hd'
    have hT : P.biUnion id ⊆ U \ b := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      obtain ⟨c, hc, hic⟩ := hi
      rw [Finset.mem_sdiff]
      refine ⟨hP c (mem_insert_of_mem hc) hic, fun hib => ?_⟩
      have hne : b ≠ c := fun h => hb (h ▸ hc)
      have := hd (by simp) (by simp [hc]) hne
      exact Finset.disjoint_left.mp this hib hic
    have h2 := block_step hx hT (hP b (mem_insert_self b P))
    rw [Finset.union_comm] at h2
    change _ ≤ mapEntropy x (restrictTo (b ∪ P.biUnion id)) - _
    linarith

/-- Leave-one-block-out lower bound. For disjoint blocks inside `U`, the entropy
is at least the sum over blocks of the average surprise of the block given the
other coordinates of `U`. -/
theorem weightEntropy_ge_blocks {x : (ι → κ) → ℝ} (hx : ∀ y, 0 ≤ x y) (U : Finset ι)
    (P : Finset (Finset ι)) (hP : ∀ b ∈ P, b ⊆ U)
    (hd : (P : Set (Finset ι)).PairwiseDisjoint id) :
    ∑ b ∈ P, ∑ y, x y * Real.log (agreeMass x (U \ b) y / agreeMass x U y) ≤
      weightEntropy x := by
  classical
  have h1 := block_sum hx P hP hd
  have h2 : mapEntropy x (restrictTo (P.biUnion id)) ≤ mapEntropy x (id : (ι → κ) → _) :=
    mapEntropy_mono hx fun s t h => by
      have : t = s := h
      rw [this]
  have h3 : mapEntropy x (restrictTo (∅ : Finset ι)) = mapEntropy x (fun _ => ()) :=
    mapEntropy_congr x fun s t => by simp [restrictTo_eq_iff]
  rw [weightEntropy_eq_mapEntropy, ← h3]
  refine le_trans (le_of_eq ?_) (h1.trans (sub_le_sub_right h2 _))
  apply Finset.sum_congr rfl
  intro b _
  unfold mapEntropy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [atomMass_restrictTo, atomMass_restrictTo]
  rcases (hx y).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have ha (T : Finset ι) : 0 < agreeMass x T y := by
    rw [← atomMass_restrictTo]
    exact h0.trans_le (le_atomMass hx _ y)
  rw [Real.log_div (ha _).ne' (ha _).ne']
  ring

end Blocks

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
