import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LabeledPrefix
import InfoTheory.Bridge.RateDistortion
import InfoTheory.Bridge.CoverThomas

/-!
# Entropies of functions of the channel noise

For a channel presented by reliability labels, `Hc R f = H(f(Z) | labels)`
is the conditional entropy (bits) of a function `f` of the additive noise
word `Z`. This file collects the few Shannon-type facts the paper uses:
monotonicity, submodularity, additivity over independent coordinates, and
invariance under coordinate permutations. The prefix entropies of a kernel
are `Hc` of the prefix map.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace NoiseEntropy

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge

section General

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-- A coarser function has smaller entropy. -/
theorem entropy_map_mono (P : ProbDist α) {f : α → β} {g : α → γ}
    (h : ∀ a a', f a = f a' → g a = g a') :
    shannonEntropy (P.map g) ≤ shannonEntropy (P.map f) := by
  classical
  rcases isEmpty_or_nonempty α with he | ⟨⟨a₀⟩⟩
  · have := P.sum_one
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact absurd this zero_ne_one
  · let φ : β → γ := fun b => if hb : ∃ a, f a = b then g hb.choose else g a₀
    have hφ : g = fun a => φ (f a) := by
      funext a
      have hb : ∃ a', f a' = f a := ⟨a, rfl⟩
      simp only [φ, dif_pos hb]
      exact (h _ _ hb.choose_spec).symm
    have h2 : P.map g = (P.map f).map φ := by rw [map_comp_eq]; exact congrArg (fun k => P.map k) hφ
    rw [h2]
    exact shannonEntropy_map_le φ _

theorem entropy_map_congr (P : ProbDist α) {f : α → β} {g : α → γ}
    (h : ∀ a a', f a = f a' ↔ g a = g a') :
    shannonEntropy (P.map g) = shannonEntropy (P.map f) :=
  le_antisymm (entropy_map_mono P fun a a' => (h a a').1)
    (entropy_map_mono P fun a a' => (h a a').2)

theorem snd_map_pair (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map fun a => (f a, g a)).snd = P.map g := by
  classical
  refine probDist_ext fun c => ?_
  unfold ProbDist.snd ProbDist.map
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

/-- Conditioning on more reduces entropy, for functions of one source. -/
theorem entropy_submod (P : ProbDist α) (f : α → β) {g : α → γ} {g' : α → δ}
    (h : ∀ a a', g a = g a' → g' a = g' a') :
    shannonEntropy (P.map fun a => (f a, g a)) - shannonEntropy (P.map g) ≤
      shannonEntropy (P.map fun a => (f a, g' a)) - shannonEntropy (P.map g') := by
  classical
  rcases isEmpty_or_nonempty α with he | ⟨⟨a₀⟩⟩
  · have := P.sum_one
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact absurd this zero_ne_one
  · let φ : γ → δ := fun b => if hb : ∃ a, g a = b then g' hb.choose else g' a₀
    have hφ : ∀ a, g' a = φ (g a) := by
      intro a
      have hb : ∃ a', g a' = g a := ⟨a, rfl⟩
      simp only [φ, dif_pos hb]
      exact (h _ _ hb.choose_spec).symm
    have hle := condEntropy_le_map_right (P.map fun a => (f a, g a)) φ
    have h2 : (P.map fun a => (f a, g a)).map (Prod.map id φ) = P.map fun a => (f a, g' a) := by
      rw [map_comp_eq]
      congr 1
      funext a
      simp [Prod.map, hφ]
    rw [h2] at hle
    unfold condEntropy at hle
    rwa [snd_map_pair, snd_map_pair] at hle

theorem entropy_map_const' (P : ProbDist α) (c : β) :
    shannonEntropy (P.map fun _ => c) = 0 := by
  classical
  unfold shannonEntropy
  refine Finset.sum_eq_zero fun b _ => ?_
  have : (P.map fun _ => c).pmf b = if c = b then 1 else 0 := by
    unfold ProbDist.map
    dsimp only
    by_cases h : c = b
    · simp [h, P.sum_one]
    · simp [h]
  rw [this]
  split_ifs <;> simp [negPLogP, log2]

/-- One-coordinate marginal of a product weight. -/
theorem sum_prod_marginal {n : ℕ} {O : Type*} [Fintype O] (Q : Fin n → O → ℝ)
    (hQ : ∀ i, ∑ o, Q i o = 1) (j : Fin n) (g : O → ℝ) :
    ∑ y : Fin n → O, (∏ i, Q i (y i)) * g (y j) = ∑ o, Q j o * g o := by
  classical
  have h (y : Fin n → O) : (∏ i, Q i (y i)) * g (y j) =
      ∏ i, Q i (y i) * (if i = j then g (y i) else 1) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ j (fun i => g (y i))]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i o => Q i o * (if i = j then g o else 1)),
    Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi, hQ]
  · simp

end General

/-! ### Conditional entropy of a function of the noise -/

variable {L : Type} [Fintype L] {n : ℕ} {β γ δ : Type*} [Fintype β] [Fintype γ] [Fintype δ]

/-- `H(f(Z) | labels)` for the additive noise word `Z` of `n` uses. -/
noncomputable def Hc (R : ReliabilityLabels L) (f : (Fin n → ZMod 2) → β) : ℝ :=
  ∑ ls, (R.labelWordLaw n).pmf ls * shannonEntropy ((R.physicalNoise ls).map f)

theorem labelPrefixEntropy_eq_Hc (R : ReliabilityLabels L) {k : ℕ}
    (K : Fin n → Fin n → ZMod 2) (hk : k ≤ n) :
    R.labelPrefixEntropy K hk = Hc R (fun z => restrictWord hk (kernelWord K z)) := by
  unfold ReliabilityLabels.labelPrefixEntropy Hc ReliabilityLabels.rawNoise
  refine Finset.sum_congr rfl fun ls _ => ?_
  rw [map_comp_eq]
  rfl

theorem Hc_mono (R : ReliabilityLabels L) {f : (Fin n → ZMod 2) → β}
    {g : (Fin n → ZMod 2) → γ} (h : ∀ a a', f a = f a' → g a = g a') : Hc R g ≤ Hc R f :=
  Finset.sum_le_sum fun ls _ =>
    mul_le_mul_of_nonneg_left (entropy_map_mono _ h) ((R.labelWordLaw n).nonneg ls)

theorem Hc_congr (R : ReliabilityLabels L) {f : (Fin n → ZMod 2) → β}
    {g : (Fin n → ZMod 2) → γ} (h : ∀ a a', f a = f a' ↔ g a = g a') : Hc R f = Hc R g :=
  le_antisymm (Hc_mono R fun a a' => (h a a').2) (Hc_mono R fun a a' => (h a a').1)

theorem Hc_submod (R : ReliabilityLabels L) (f : (Fin n → ZMod 2) → β)
    {g : (Fin n → ZMod 2) → γ} {g' : (Fin n → ZMod 2) → δ}
    (h : ∀ a a', g a = g a' → g' a = g' a') :
    Hc R (fun z => (f z, g z)) - Hc R g ≤ Hc R (fun z => (f z, g' z)) - Hc R g' := by
  unfold Hc
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ls _ => ?_
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (entropy_submod _ f h) ((R.labelWordLaw n).nonneg ls)

theorem Hc_const (R : ReliabilityLabels L) (c : β) :
    Hc R (fun _ : Fin n → ZMod 2 => c) = 0 := by
  unfold Hc
  exact Finset.sum_eq_zero fun ls _ => by rw [entropy_map_const', mul_zero]

theorem Hc_nonneg (R : ReliabilityLabels L) (f : (Fin n → ZMod 2) → β) : 0 ≤ Hc R f := by
  have h := Hc_mono R (f := f) (g := fun _ => (0 : Fin 1)) (fun _ _ _ => rfl)
  rwa [Hc_const] at h

theorem Hc_subadd (R : ReliabilityLabels L) (f : (Fin n → ZMod 2) → β)
    (g : (Fin n → ZMod 2) → γ) : Hc R (fun z => (f z, g z)) ≤ Hc R f + Hc R g := by
  have h := Hc_submod R f (g := g) (g' := fun _ => (0 : Fin 1)) (fun _ _ _ => rfl)
  have h2 : Hc R (fun z => (f z, (0 : Fin 1))) = Hc R f :=
    Hc_congr R fun a a' => by simp
  rw [h2, Hc_const] at h
  linarith

theorem Hc_le_card [Nonempty β] (R : ReliabilityLabels L) (f : (Fin n → ZMod 2) → β) :
    Hc R f ≤ log2 (Fintype.card β) := by
  unfold Hc
  calc _ ≤ ∑ ls, (R.labelWordLaw n).pmf ls * log2 (Fintype.card β) :=
        Finset.sum_le_sum fun ls _ =>
          mul_le_mul_of_nonneg_left (shannonEntropy_le_log2_card _) ((R.labelWordLaw n).nonneg ls)
    _ = _ := by rw [← Finset.sum_mul, (R.labelWordLaw n).sum_one, one_mul]

theorem log2_two_pow (k : ℕ) : log2 ((2 : ℝ) ^ k) = k := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]

/-- A word of `k` bits adds at most `k` bits of entropy. -/
theorem Hc_bits_le (R : ReliabilityLabels L) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (Fin n → ZMod 2) → ι → ZMod 2) (g : (Fin n → ZMod 2) → γ) :
    Hc R (fun z => (f z, g z)) ≤ Fintype.card ι + Hc R g := by
  have h := Hc_subadd R f g
  have h2 := Hc_le_card R f
  have h3 : (Fintype.card (ι → ZMod 2) : ℝ) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]; push_cast; rfl
  rw [h3, log2_two_pow] at h2
  linarith

/-! ### The whole word and single coordinates -/

theorem kernelWord_one (z : Fin n → ZMod 2) :
    kernelWord (fun i j => if i = j then 1 else 0) z = z := by
  funext j
  simp [kernelWord]

theorem Hc_id (R : ReliabilityLabels L) : Hc R (fun z : Fin n → ZMod 2 => z) =
    n * R.channel.entropy := by
  have h := ReliabilityLabels.labelPrefixEntropy_all R (ℓ := n) (fun i j => if i = j then 1 else 0)
    (fun i j => if i = j then 1 else 0) (fun z => by rw [kernelWord_one, kernelWord_one])
  rw [← h, labelPrefixEntropy_eq_Hc]
  refine Hc_congr R fun a a' => ?_
  rw [kernelWord_one, kernelWord_one]
  constructor
  · intro h; rw [h]
  · intro h; funext i; exact congrFun h i

theorem entropy_noise (R : ReliabilityLabels L) (l : L) :
    shannonEntropy (R.noise l) = binaryEntropy (R.crossover l) := by
  unfold shannonEntropy
  rw [zmodTwo_sum, ReliabilityLabels.noise_zero, ReliabilityLabels.noise_one, binaryEntropy,
    add_comm]

theorem Hc_coord (R : ReliabilityLabels L) (j : Fin n) :
    Hc R (fun z : Fin n → ZMod 2 => z j) = R.channel.entropy := by
  classical
  have h (ls : Fin n → L) : (R.physicalNoise ls).map (fun z => z j) = R.noise (ls j) := by
    refine probDist_ext fun b => ?_
    have h2 := sum_prod_marginal (fun i => (R.noise (ls i)).pmf) (fun i => (R.noise (ls i)).sum_one)
      j (fun o => if o = b then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    rw [← h2]
    unfold ProbDist.map
    dsimp only
    refine Finset.sum_congr rfl fun z _ => ?_
    congr
  unfold Hc
  simp_rw [h, entropy_noise]
  rw [ReliabilityLabels.entropy_channel]
  exact sum_prod_marginal (fun _ => R.law.pmf) (fun _ => R.law.sum_one) j
    (fun l => binaryEntropy (R.crossover l))

/-- Restriction to a set of coordinates. -/
def res (A : Finset (Fin n)) (z : Fin n → ZMod 2) (i : A) : ZMod 2 := z i

theorem res_eq_iff (A : Finset (Fin n)) (z z' : Fin n → ZMod 2) :
    res A z = res A z' ↔ ∀ i ∈ A, z i = z' i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.2⟩

theorem Hc_res_le (R : ReliabilityLabels L) (A : Finset (Fin n)) :
    Hc R (res A) ≤ A.card * R.channel.entropy := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have : Hc R (res (∅ : Finset (Fin n))) = 0 := by
      rw [← Hc_const (n := n) R (0 : Fin 1)]
      exact Hc_congr R fun a a' => by simp [res_eq_iff]
    simp [this]
  | insert i A hi ih =>
    have h := Hc_subadd R (fun z : Fin n → ZMod 2 => z i) (res A)
    have h2 : Hc R (res (insert i A)) = Hc R (fun z => (z i, res A z)) :=
      Hc_congr R fun a a' => by simp [res_eq_iff]
    rw [Finset.card_insert_of_notMem hi, h2]
    rw [Hc_coord] at h
    push_cast
    linarith

/-- Independent coordinates: `H(Z_A | labels) = |A| H`. -/
theorem Hc_res (R : ReliabilityLabels L) (A : Finset (Fin n)) :
    Hc R (res A) = A.card * R.channel.entropy := by
  classical
  refine le_antisymm (Hc_res_le R A) ?_
  have h := Hc_subadd R (res A) (res Aᶜ)
  have h2 : Hc R (fun z => (res A z, res Aᶜ z)) = Hc R (fun z : Fin n → ZMod 2 => z) :=
    Hc_congr R fun a a' => by
      simp only [Prod.mk.injEq, res_eq_iff]
      constructor
      · intro hh; funext i
        by_cases hi : i ∈ A
        · exact hh.1 i hi
        · exact hh.2 i (Finset.mem_compl.mpr hi)
      · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h3 := Hc_res_le R Aᶜ
  have h4 : (Aᶜ.card : ℝ) = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ A)]
  rw [h2, Hc_id] at h
  rw [h4] at h3
  linarith

/-- `f` reads only the coordinates in `A`. -/
def Reads (A : Finset (Fin n)) (f : (Fin n → ZMod 2) → β) : Prop :=
  ∀ z z', (∀ i ∈ A, z i = z' i) → f z = f z'

/-- Functions of disjoint sets of coordinates are independent given the labels. -/
theorem Hc_indep (R : ReliabilityLabels L) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {f : (Fin n → ZMod 2) → β} {g : (Fin n → ZMod 2) → γ} (hf : Reads A f) (hg : Reads B g) :
    Hc R (fun z => (f z, g z)) = Hc R f + Hc R g := by
  classical
  refine le_antisymm (Hc_subadd R f g) ?_
  have hAB' : Hc R (fun z => (res A z, res B z)) = Hc R (res A) + Hc R (res B) := by
    have : Hc R (fun z => (res A z, res B z)) = Hc R (res (A ∪ B)) := Hc_congr R fun a a' => by
      simp only [Prod.mk.injEq, res_eq_iff, Finset.mem_union]
      exact ⟨fun h i hi => hi.elim (h.1 i) (h.2 i), fun h => ⟨fun i hi => h i (Or.inl hi),
        fun i hi => h i (Or.inr hi)⟩⟩
    rw [this, Hc_res, Hc_res, Hc_res, Finset.card_union_of_disjoint hAB]
    push_cast; ring
  -- replace `res B` by `g`
  have h1 := Hc_submod R (res A) (g := res B) (g' := g)
    (fun a a' h => hg a a' ((res_eq_iff B a a').1 h))
  -- replace `res A` by `f`
  have h2 := Hc_submod R g (g := res A) (g' := f)
    (fun a a' h => hf a a' ((res_eq_iff A a a').1 h))
  have h3 : Hc R (fun z => (g z, res A z)) = Hc R (fun z => (res A z, g z)) :=
    Hc_congr R fun a a' => by simp [and_comm]
  have h4 : Hc R (fun z => (g z, f z)) = Hc R (fun z => (f z, g z)) :=
    Hc_congr R fun a a' => by simp [and_comm]
  rw [h3, h4] at h2
  linarith

/-! ### Coordinate permutations -/

theorem physicalNoise_perm (R : ReliabilityLabels L) (ls : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    (R.physicalNoise ls).map (fun z => z ∘ σ) = R.physicalNoise (ls ∘ σ) := by
  classical
  refine probDist_ext fun w => ?_
  unfold ProbDist.map ReliabilityLabels.physicalNoise piProdDist
  dsimp only
  rw [Finset.sum_eq_single (w ∘ σ.symm)]
  · have h1 : (w ∘ σ.symm) ∘ σ = w := by funext i; simp
    rw [if_pos h1, ← Equiv.prod_comp σ]
    simp
  · intro z _ hz
    rw [if_neg]
    rintro rfl
    exact hz (by funext i; simp)
  · simp

theorem Hc_perm (R : ReliabilityLabels L) (σ : Equiv.Perm (Fin n))
    (f : (Fin n → ZMod 2) → β) : Hc R (fun z => f (z ∘ σ)) = Hc R f := by
  classical
  unfold Hc
  let e : (Fin n → L) ≃ (Fin n → L) :=
    ⟨fun ls => ls ∘ σ, fun ls => ls ∘ σ.symm, fun ls => by funext i; simp,
      fun ls => by funext i; simp⟩
  conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ls _ => ?_
  have h1 : (R.labelWordLaw n).pmf (e ls) = (R.labelWordLaw n).pmf ls :=
    Equiv.prod_comp σ (fun i => R.law.pmf (ls i))
  have h2 : (R.physicalNoise ls).map (fun z => f (z ∘ σ)) = (R.physicalNoise (e ls)).map f := by
    change _ = (R.physicalNoise (ls ∘ σ)).map f
    rw [← physicalNoise_perm, map_comp_eq]
    rfl
  rw [h1, h2]

end NoiseEntropy
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
