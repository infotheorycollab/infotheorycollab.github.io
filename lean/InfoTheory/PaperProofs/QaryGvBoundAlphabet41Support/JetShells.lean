import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.BucketLaw
import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open Finset

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Enumerating the field symbols preserves both levels of jet
agreement. The arithmetic on the symbols stays on the field. -/
theorem prefixLengthTwo_relabel {K K' : Type*} [DecidableEq K] [DecidableEq K']
    (e : K ≃ K') (x y : K × K) :
    prefixLengthTwo (Equiv.prodCongr e e x) (Equiv.prodCongr e e y) = prefixLengthTwo x y := by
  simp [prefixLengthTwo, e.apply_eq_iff_eq]

/-- Apply the same field-symbol enumeration to every jet coordinate. -/
def jetWordRelabel {K K' : Type*} {n : ℕ} (e : K ≃ K') :
    (Fin n → K × K) ≃ (Fin n → K' × K') :=
  Equiv.piCongrRight fun _ => Equiv.prodCongr e e

/-- The rooted-tree permutation given by a first-digit permutation and
one second-digit permutation for every original first digit. -/
def jetPermutation {K : Type*} (e : Equiv.Perm K) (ρ : K → Equiv.Perm K) :
    Equiv.Perm (K × K) where
  toFun x := (e x.1, ρ x.1 x.2)
  invFun y := (e.symm y.1, (ρ (e.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

theorem jetPermutation_preserves_prefix {K : Type*} [DecidableEq K]
    (e : Equiv.Perm K) (ρ : K → Equiv.Perm K) (x y : K × K) :
    prefixLengthTwo (jetPermutation e ρ x) (jetPermutation e ρ y) = prefixLengthTwo x y := by
  by_cases h : x.1 = y.1
  · rw [prefixLengthTwo, prefixLengthTwo]
    change (if e x.1 = e y.1 then if ρ x.1 x.2 = ρ y.1 y.2 then 2 else 1 else 0) = _
    simp only [e.apply_eq_iff_eq, h, if_true, (ρ y.1).apply_eq_iff_eq]

  · simp [prefixLengthTwo, jetPermutation, h, e.apply_eq_iff_eq]

private theorem pairPermutation {K : Type*} [DecidableEq K] (a b x y : K)
    (h : a = b ↔ x = y) :
    ∃ e : Equiv.Perm K, e a = x ∧ e b = y := by
  by_cases hab : a = b
  · have hxy := h.mp hab
    exact ⟨Equiv.swap a x, Equiv.swap_apply_left a x, by
      rw [← hab, ← hxy, Equiv.swap_apply_left]⟩
  let e := Equiv.swap a x
  have he : e a = x := Equiv.swap_apply_left a x
  have hx : e b ≠ x := fun heq => hab (e.injective (he.trans heq.symm))
  have hxy : x ≠ y := fun heq => hab (h.mpr heq)
  refine ⟨e.trans (Equiv.swap (e b) y), ?_, ?_⟩
  · change Equiv.swap (e b) y (e a) = x
    rw [he, Equiv.swap_apply_of_ne_of_ne hx.symm hxy]
  · change Equiv.swap (e b) y (e b) = y
    exact Equiv.swap_apply_left _ _

/-- Every ordered pair with a given prefix length can be sent to any
other ordered pair in that shell by a rooted-tree permutation. -/
theorem jetShellTransitive {K : Type*} [DecidableEq K] (x y x' y' : K × K)
    (h : prefixLengthTwo x y = prefixLengthTwo x' y') :
    ∃ (e : Equiv.Perm K) (ρ : K → Equiv.Perm K),
      jetPermutation e ρ x = x' ∧ jetPermutation e ρ y = y' := by
  have h₀ : x.1 = y.1 ↔ x'.1 = y'.1 := by
    unfold prefixLengthTwo at h
    split_ifs at h <;> simp_all
  obtain ⟨e, he, he'⟩ := pairPermutation x.1 y.1 x'.1 y'.1 h₀
  by_cases hx : x.1 = y.1
  · have h₁ : x.2 = y.2 ↔ x'.2 = y'.2 := by
      have hy := h₀.mp hx
      simp only [prefixLengthTwo, hx, hy, if_true] at h
      split_ifs at h <;> simp_all
    obtain ⟨p, hp, hp'⟩ := pairPermutation x.2 y.2 x'.2 y'.2 h₁
    exact ⟨e, fun _ => p, Prod.ext he hp, Prod.ext he' hp'⟩
  · let ρ (a : K) := if a = x.1 then Equiv.swap x.2 x'.2 else Equiv.swap y.2 y'.2
    refine ⟨e, ρ, Prod.ext he ?_, Prod.ext he' ?_⟩
    · change (ρ x.1) x.2 = x'.2
      simp [ρ]
    · change (ρ y.1) y.2 = y'.2
      simp [ρ, Ne.symm hx]

/-- The three shell sizes for a fixed first order-two jet. -/
theorem jetShellSizes {K : Type*} [Fintype K] [DecidableEq K] (x : K × K) :
    ((univ : Finset (K × K)).filter (fun y => prefixLengthTwo x y = 0)).card =
      (Fintype.card K - 1) * Fintype.card K ∧
    ((univ : Finset (K × K)).filter (fun y => prefixLengthTwo x y = 1)).card = Fintype.card K - 1 ∧
    ((univ : Finset (K × K)).filter (fun y => prefixLengthTwo x y = 2)).card = 1 := by
  have h₀ : (univ : Finset (K × K)).filter (fun y => prefixLengthTwo x y = 0) =
      (univ.erase x.1) ×ˢ univ := by
    ext ⟨a, b⟩
    by_cases ha : x.1 = a <;> simp [prefixLengthTwo, ha, Ne.symm] <;> split_ifs <;> simp_all
  have h₁ : (univ : Finset (K × K)).filter (fun y => prefixLengthTwo x y = 1) =
      ({x.1} : Finset K) ×ˢ (univ.erase x.2) := by
    apply Finset.ext
    rintro ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
    have ha' : (a = x.1) ↔ (x.1 = a) := eq_comm
    have hb' : (b = x.2) ↔ (x.2 = b) := eq_comm
    by_cases ha : x.1 = a <;> by_cases hb : x.2 = b <;>
      simp [prefixLengthTwo, ha, hb, ha', hb']
  have h₂ : (univ : Finset (K × K)).filter (fun y => prefixLengthTwo x y = 2) = {x} := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (prefixLengthTwo_eq_two x p).trans eq_comm
  simp [h₀, h₁, h₂]

/-- A difference has the same truncated vanishing profile as the
agreement profile of the two originating jets. -/
theorem prefixLengthTwo_sub_zero {K : Type*} [AddGroup K] [DecidableEq K] (x y : K × K) :
    prefixLengthTwo (y - x) 0 = prefixLengthTwo x y := by
  have h₀ : y.1 - x.1 = 0 ↔ x.1 = y.1 := sub_eq_zero.trans eq_comm
  have h₁ : y.2 - x.2 = 0 ↔ x.2 = y.2 := sub_eq_zero.trans eq_comm
  simp only [prefixLengthTwo, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, h₀, h₁]

/-- In each divisor class, the ordered pairs in one agreement profile
correspond to a starting function and a nonzero function of that profile. -/
def profileTranslations {F K : Type*} [AddCommGroup F] [AddCommGroup K] [DecidableEq K]
    {n : ℕ} (ev : F →+ (Fin n → K × K)) (v : Fin n → ℕ) :
    {p : F × F // p.1 ≠ p.2 ∧ ∀ i, prefixLengthTwo (ev p.1 i) (ev p.2 i) = v i} ≃
      F × {f : F // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev f i) 0 = v i} where
  toFun p := (p.1.1, ⟨p.1.2 - p.1.1, sub_ne_zero.mpr p.2.1.symm, fun i => by
    simpa only [map_sub, Pi.sub_apply, prefixLengthTwo_sub_zero] using p.2.2 i⟩)
  invFun f := ⟨(f.1, f.2.1 + f.1), fun eq => f.2.2.1 (by
    simpa only [add_sub_cancel_right, sub_self] using congrArg (fun a => a - f.1) eq.symm),
    fun i => by
      rw [← prefixLengthTwo_sub_zero, ← Pi.sub_apply, ← map_sub, add_sub_cancel_right]
      exact f.2.2.2 i⟩
  left_inv p := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv f := Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))

/-- A permutation of samples between every pair of fibers makes the output
of a uniform finite sample uniform. -/
theorem uniformFiberProbability {Ω Y : Type*} [Fintype Ω] [Fintype Y] [Nonempty Ω]
    [DecidableEq Y] (sample : Ω → Y)
    (h : ∀ y z, ∃ e : Equiv.Perm Ω, ∀ ω, sample ω = y ↔ sample (e ω) = z) (y : Y) :
    (((univ.filter (fun ω => sample ω = y)).card : ℝ) / Fintype.card Ω) =
      1 / (Fintype.card Y : ℝ) := by
  let fiber (z : Y) := univ.filter (fun ω => sample ω = z)
  have heq (z : Y) : (fiber z).card = (fiber y).card := by
    obtain ⟨e, he⟩ := h z y
    apply card_bijective e e.bijective
    intro ω
    simpa only [fiber, mem_filter, mem_univ, true_and] using he ω
  have htotal : ∑ z, (fiber z).card = Fintype.card Ω := by
    simpa only [fiber, mem_univ, filter_true, card_univ] using
      sum_card_fiberwise_eq_card_filter (univ : Finset Ω) (univ : Finset Y) sample
  simp_rw [heq, sum_const, card_univ, Nat.nsmul_eq_mul] at htotal
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((Fintype.card_pos_iff.mpr ⟨y⟩).ne')
  apply (div_eq_div_iff hΩ hY).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast htotal

/-- The uniformly sampled first- and second-digit permutations. -/
abbrev JetShuffle (K : Type*) := (Equiv.Perm K) × (K → Equiv.Perm K)

private def postComposeJets {K : Type*} (e : Equiv.Perm K) (ρ : K → Equiv.Perm K) :
    Equiv.Perm (JetShuffle K) where
  toFun g := (g.1.trans e, fun a => (g.2 a).trans (ρ (g.1 a)))
  invFun g := (g.1.trans e.symm, fun a => (g.2 a).trans (ρ (e.symm (g.1 a))).symm)
  left_inv g := by
    apply Prod.ext
    · ext x
      simp
    · funext a
      ext b
      simp
  right_inv g := by
    apply Prod.ext
    · ext x
      simp
    · funext a
      ext b
      simp

/-- A single randomized jet is uniform over every jet. -/
theorem randomizedJet_uniform {K : Type*} [Fintype K] [DecidableEq K]
    (x y : K × K) :
    (((univ.filter (fun g : JetShuffle K => jetPermutation g.1 g.2 x = y)).card : ℝ) /
      Fintype.card (JetShuffle K)) = 1 / ((Fintype.card K : ℝ) ^ 2) := by
  classical
  let sample (g : JetShuffle K) := jetPermutation g.1 g.2 x
  have h (y z : K × K) : ∃ e : Equiv.Perm (JetShuffle K),
      ∀ ω, sample ω = y ↔ sample (e ω) = z := by
    obtain ⟨e, ρ, he, _⟩ := jetShellTransitive y y z z (by simp [prefixLengthTwo])
    refine ⟨postComposeJets e ρ, fun ω => ?_⟩
    change sample ω = y ↔ jetPermutation e ρ (sample ω) = z
    rw [← he, (jetPermutation e ρ).apply_eq_iff_eq]
  have hu := uniformFiberProbability sample h y
  simpa only [sample, Fintype.card_prod, Nat.cast_mul, pow_two] using hu

/-- A uniform shuffle maps a fixed ordered pair uniformly over its
agreement shell. This includes the coincident-pair shell. -/
theorem randomizedJetPair_uniform {K : Type*} [Fintype K] [DecidableEq K]
    (x y : K × K)
    (u : {p : (K × K) × (K × K) // prefixLengthTwo p.1 p.2 = prefixLengthTwo x y}) :
    (((univ.filter (fun g : JetShuffle K =>
      (jetPermutation g.1 g.2 x, jetPermutation g.1 g.2 y) = u.1)).card : ℝ) /
      Fintype.card (JetShuffle K)) =
        1 / (Fintype.card {p : (K × K) × (K × K) //
          prefixLengthTwo p.1 p.2 = prefixLengthTwo x y} : ℝ) := by
  classical
  let Y := {p : (K × K) × (K × K) // prefixLengthTwo p.1 p.2 = prefixLengthTwo x y}
  let sample (g : JetShuffle K) : Y := ⟨
    (jetPermutation g.1 g.2 x, jetPermutation g.1 g.2 y),
    jetPermutation_preserves_prefix g.1 g.2 x y⟩
  have h (u v : Y) : ∃ e : Equiv.Perm (JetShuffle K), ∀ ω, sample ω = u ↔ sample (e ω) = v := by
    obtain ⟨e, ρ, h₁, h₂⟩ := jetShellTransitive u.1.1 u.1.2 v.1.1 v.1.2 (u.2.trans v.2.symm)
    let J := jetPermutation e ρ
    let P := Equiv.prodCongr J J
    refine ⟨postComposeJets e ρ, fun ω => ?_⟩
    have he : P u.1 = v.1 := Prod.ext h₁ h₂
    change sample ω = u ↔ (sample (postComposeJets e ρ ω)) = v
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change (sample ω).1 = u.1 ↔ P (sample ω).1 = v.1
    rw [← he, P.apply_eq_iff_eq]
  have he (g : JetShuffle K) : sample g = u ↔
      (jetPermutation g.1 g.2 x, jetPermutation g.1 g.2 y) = u.1 := Subtype.ext_iff
  simpa only [he] using uniformFiberProbability sample h u

/-- The ordered-pair shell cardinality is the number of first jets
times the shell size for a fixed first jet. -/
theorem jetPairShell_card {K : Type*} [Fintype K] [DecidableEq K] (v : ℕ) (hv : v ≤ 2) :
    Fintype.card {p : (K × K) × (K × K) // prefixLengthTwo p.1 p.2 = v} =
      Fintype.card K ^ 2 *
        (if v = 0 then (Fintype.card K - 1) * Fintype.card K
          else if v = 1 then Fintype.card K - 1 else 1) := by
  let e : {p : (K × K) × (K × K) // prefixLengthTwo p.1 p.2 = v} ≃
      Σ x : K × K, {y : K × K // prefixLengthTwo x y = v} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfiber (x : K × K) :
      Fintype.card {y : K × K // prefixLengthTwo x y = v} =
        (if v = 0 then (Fintype.card K - 1) * Fintype.card K
          else if v = 1 then Fintype.card K - 1 else 1) := by
    rw [Fintype.card_subtype]
    have h := jetShellSizes x
    obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [hfiber, sum_const, card_univ, Fintype.card_prod, Nat.nsmul_eq_mul, pow_two]

/-- Probability of an event in a finite uniform shuffle space. -/
noncomputable def uniformEvent {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] : ℝ :=
  (Fintype.card {ω // P ω} : ℝ) / Fintype.card Ω

theorem uniformProductEvent {I : Type*} [Fintype I] [DecidableEq I]
    (Ω : I → Type*) [∀ i, Fintype (Ω i)] (P : ∀ i, Ω i → Prop)
    [∀ i, DecidablePred (P i)] :
    uniformEvent (fun ω : ∀ i, Ω i => ∀ i, P i (ω i)) =
      ∏ i, uniformEvent (P i) := by
  unfold uniformEvent
  rw [Fintype.card_congr Equiv.subtypePiEquivPi, Fintype.card_pi, Fintype.card_pi,
    Nat.cast_prod, Nat.cast_prod, prod_div_distrib]

/-- Conditioning a finite uniform product sample on the first coordinate
amounts to averaging over that coordinate. -/
theorem uniformProductEvent_average {A B : Type*} [Fintype A] [Fintype B]
    (P : A → B → Prop) [∀ a, DecidablePred (P a)] :
    uniformEvent (fun p : A × B => P p.1 p.2) =
      (∑ a, uniformEvent (P a)) / (Fintype.card A : ℝ) := by
  let e : {p : A × B // P p.1 p.2} ≃ Σ a, {b : B // P a b} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [uniformEvent, Fintype.card_congr e, Fintype.card_sigma, Fintype.card_prod,
    Nat.cast_sum, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

/-- The one-array inclusion factor induced by independent
coordinatewise uniform jet shuffles. -/
theorem randomizedWord_uniform {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (x y : Fin n → K × K) :
    uniformEvent (fun g : Fin n → JetShuffle K => ∀ i, jetPermutation (g i).1 (g i).2 (x i) = y i) =
      (((Fintype.card K : ℝ) ^ 2) ^ n)⁻¹ := by
  trans ∏ i, uniformEvent (fun g : JetShuffle K =>
    jetPermutation g.1 g.2 (x i) = y i)
  · let e := Equiv.subtypePiEquivPi (β := fun _ : Fin n => JetShuffle K)
      (p := fun i g => jetPermutation g.1 g.2 (x i) = y i)
    dsimp only [uniformEvent]
    rw [Fintype.card_congr e, Fintype.card_pi, Fintype.card_pi,
      Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  have h (i : Fin n) : uniformEvent (fun g : JetShuffle K => jetPermutation g.1 g.2 (x i) = y i) =
      1 / ((Fintype.card K : ℝ) ^ 2) := by
    rw [uniformEvent, Fintype.card_subtype]
    exact randomizedJet_uniform (x i) (y i)
  simp only [h, prod_const, card_univ, Fintype.card_fin, one_div, inv_pow]

/-- The analogous pair factor is the product of inverse ordered shell
cardinalities when the target profile agrees in every coordinate. -/
theorem randomizedWordPair_uniform {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (x y x' y' : Fin n → K × K) (hprofile : ∀ i,
      prefixLengthTwo (x' i) (y' i) = prefixLengthTwo (x i) (y i)) :
    uniformEvent (fun g : Fin n → JetShuffle K => ∀ i,
      (jetPermutation (g i).1 (g i).2 (x i), jetPermutation (g i).1 (g i).2 (y i)) = (x' i, y' i)) =
      ∏ i, 1 / (Fintype.card {p : (K × K) × (K × K) //
        prefixLengthTwo p.1 p.2 = prefixLengthTwo (x i) (y i)} : ℝ) := by
  trans ∏ i, uniformEvent (fun g : JetShuffle K =>
    (jetPermutation g.1 g.2 (x i), jetPermutation g.1 g.2 (y i)) = (x' i, y' i))
  · let e := Equiv.subtypePiEquivPi (β := fun _ : Fin n => JetShuffle K)
      (p := fun i g =>
        (jetPermutation g.1 g.2 (x i), jetPermutation g.1 g.2 (y i)) = (x' i, y' i))
    dsimp only [uniformEvent]
    rw [Fintype.card_congr e, Fintype.card_pi, Fintype.card_pi,
      Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [uniformEvent, Fintype.card_subtype]
  exact randomizedJetPair_uniform (x i) (y i) ⟨(x' i, y' i), hprofile i⟩

/-- The probabilities of an injectively randomized codeword hitting a
specified word add over the original codewords. -/
theorem uniformEvent_image {Ω A B : Type*} [Fintype Ω] [DecidableEq B]
    (C : Finset A) (word : Ω → A → B) (hinj : ∀ ω, Function.Injective (word ω)) (b : B) :
    uniformEvent (fun ω => b ∈ C.image (word ω)) =
      ∑ a ∈ C, uniformEvent (fun ω => word ω a = b) := by
  classical
  let fiber (a : A) := univ.filter (fun ω => word ω a = b)
  have he : univ.filter (fun ω => b ∈ C.image (word ω)) = C.biUnion fiber := by
    ext ω
    simp [fiber]
  have hd : (C : Set A).PairwiseDisjoint fiber := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro ω hx' hy'
    apply hxy
    exact hinj ω ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
  simp only [uniformEvent, Fintype.card_subtype, he, card_biUnion hd, Nat.cast_sum, div_eq_mul_inv, sum_mul, fiber]

/-- The coordinatewise action used to randomize every word of a code. -/
def shuffleWord {K : Type*} {n : ℕ} (g : Fin n → JetShuffle K) (x : Fin n → K × K)
    (i : Fin n) : K × K := jetPermutation (g i).1 (g i).2 (x i)

theorem shuffleWord_injective {K : Type*} {n : ℕ} (g : Fin n → JetShuffle K) :
    Function.Injective (shuffleWord g) := by
  intro x y h
  funext i
  exact (jetPermutation (g i).1 (g i).2).injective (congrFun h i)

theorem randomizedCode_singleMembership {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Finset (Fin n → K × K)) (y : Fin n → K × K) :
    uniformEvent (fun g : Fin n → JetShuffle K => y ∈ C.image (shuffleWord g)) =
      (C.card : ℝ) * (((Fintype.card K : ℝ) ^ 2) ^ n)⁻¹ := by
  rw [uniformEvent_image C shuffleWord shuffleWord_injective]
  trans ∑ _x ∈ C, (((Fintype.card K : ℝ) ^ 2) ^ n)⁻¹
  · apply sum_congr rfl
    intro x _
    simpa only [shuffleWord, funext_iff] using randomizedWord_uniform x y
  · rw [sum_const, nsmul_eq_mul]

/-- For a fixed original code, sum the common pair probability over its
ordered pairs having the target agreement profile. -/
theorem randomizedCode_pairMembership {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Finset (Fin n → K × K)) (x y : Fin n → K × K) :
    let compatible (p : (Fin n → K × K) × (Fin n → K × K)) :=
      ∀ i, prefixLengthTwo (x i) (y i) = prefixLengthTwo (p.1 i) (p.2 i)
    uniformEvent (fun g : Fin n → JetShuffle K => x ∈ C.image (shuffleWord g) ∧
      y ∈ C.image (shuffleWord g)) =
      (((C ×ˢ C).filter compatible).card : ℝ) *
        ∏ i, 1 / (Fintype.card {p : (K × K) × (K × K) //
          prefixLengthTwo p.1 p.2 = prefixLengthTwo (x i) (y i)} : ℝ) := by
  dsimp only
  let compatible (p : (Fin n → K × K) × (Fin n → K × K)) :=
    ∀ i, prefixLengthTwo (x i) (y i) = prefixLengthTwo (p.1 i) (p.2 i)
  let both (g : Fin n → JetShuffle K) (p : (Fin n → K × K) × (Fin n → K × K)) :=
    (shuffleWord g p.1, shuffleWord g p.2)
  let shellMass := ∏ i, 1 / (Fintype.card {p : (K × K) × (K × K) //
    prefixLengthTwo p.1 p.2 = prefixLengthTwo (x i) (y i)} : ℝ)
  have hprodmem (g : Fin n → JetShuffle K) :
      (x ∈ C.image (shuffleWord g) ∧ y ∈ C.image (shuffleWord g)) ↔
        (x, y) ∈ (C ×ˢ C).image (both g) := by
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro h
      obtain ⟨p, hp, hp'⟩ := mem_image.mp h
      exact ⟨mem_image.mpr ⟨p.1, (mem_product.mp hp).1, congrArg Prod.fst hp'⟩,
        mem_image.mpr ⟨p.2, (mem_product.mp hp).2, congrArg Prod.snd hp'⟩⟩
  have hmem : uniformEvent (fun g : Fin n → JetShuffle K => x ∈ C.image (shuffleWord g) ∧
      y ∈ C.image (shuffleWord g)) =
      uniformEvent (fun g => (x, y) ∈ (C ×ˢ C).image (both g)) := by
    unfold uniformEvent
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hprodmem)]
  have hinj (g : Fin n → JetShuffle K) : Function.Injective (both g) := by
    intro p p' h
    exact Prod.ext (shuffleWord_injective g (congrArg Prod.fst h))
      (shuffleWord_injective g (congrArg Prod.snd h))
  have hpoint (p : (Fin n → K × K) × (Fin n → K × K)) :
      uniformEvent (fun g => both g p = (x, y)) =
        if compatible p then shellMass else 0 := by
    classical
    by_cases hc : compatible p
    · simp only [if_pos hc]
      have hpair := randomizedWordPair_uniform p.1 p.2 x y hc
      have hiff (g : Fin n → JetShuffle K) : both g p = (x, y) ↔ ∀ i,
          (jetPermutation (g i).1 (g i).2 (p.1 i), jetPermutation (g i).1 (g i).2 (p.2 i)) =
            (x i, y i) := by
        simp only [both, shuffleWord, Prod.ext_iff, funext_iff, forall_and]
      have he : uniformEvent (fun g => both g p = (x, y)) = uniformEvent (fun g : Fin n → JetShuffle K =>
          ∀ i, (jetPermutation (g i).1 (g i).2 (p.1 i), jetPermutation (g i).1 (g i).2 (p.2 i)) =
            (x i, y i)) := by
        dsimp only [uniformEvent]
        exact congrArg (fun c : ℕ => (c : ℝ) / Fintype.card (Fin n → JetShuffle K))
          (Fintype.card_congr (Equiv.subtypeEquivRight hiff))
      rw [he, hpair]
      unfold shellMass
      have hprofile (i : Fin n) : prefixLengthTwo (x i) (y i) =
          prefixLengthTwo (p.1 i) (p.2 i) := hc i
      simp_rw [← hprofile]
    · rw [if_neg hc, uniformEvent, Fintype.card_subtype]
      have hempty : (univ.filter (fun g => both g p = (x, y))) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro g hg
        have he := (mem_filter.mp hg).2
        apply hc
        intro i
        have h₁ : jetPermutation (g i).1 (g i).2 (p.1 i) = x i := congrFun (congrArg Prod.fst he) i
        have h₂ : jetPermutation (g i).1 (g i).2 (p.2 i) = y i := congrFun (congrArg Prod.snd he) i
        rw [← h₁, ← h₂]
        exact jetPermutation_preserves_prefix (g i).1 (g i).2 (p.1 i) (p.2 i)
      simp [hempty]
  rw [hmem, uniformEvent_image (C ×ˢ C) both hinj]
  simp_rw [hpoint, ← sum_filter, sum_const, nsmul_eq_mul]
  rfl

open Lean in
run_cmd do
  for result in #[``prefixLengthTwo_relabel, ``jetPermutation_preserves_prefix,
      ``jetShellTransitive, ``jetShellSizes, ``prefixLengthTwo_sub_zero,
      ``uniformFiberProbability, ``randomizedJet_uniform, ``randomizedJetPair_uniform,
      ``jetPairShell_card, ``uniformProductEvent, ``uniformProductEvent_average,
      ``randomizedWord_uniform, ``randomizedWordPair_uniform, ``uniformEvent_image,
      ``shuffleWord_injective, ``randomizedCode_singleMembership, ``randomizedCode_pairMembership] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
