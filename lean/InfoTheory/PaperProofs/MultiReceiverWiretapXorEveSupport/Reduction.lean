import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Padding
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Modulus
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityCapacity

/-! Effective transfer to strictly positive rational marginal channels with full quadratic span. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Reduction
open Finset InfoTheory.Bridge Continuity
variable {X Z A B : Type} [Fintype X] [Fintype Z] [Fintype A] [Fintype B]

def embed {n : ℕ} (y : Fin n → Z) : Fin n → Pad X Z := fun i => .inl (y i)

omit [Fintype X] [Fintype Z] in
theorem embed_inj (n : ℕ) :
    Function.Injective (embed (X := X) (Z := Z) (n := n)) := by
  intro a b e
  exact funext fun i => Sum.inl.inj (congrFun e i)

theorem pad_pmf (E : DMC X Z) (p : Prefix X) :
    (transmitted (E.power p.n) p.law).map (Prod.map id (embed (X := X))) =
      transmitted ((pad E).power p.n) p.law := by
  classical
  rw [transmitted,map_comp_eq]
  apply law_ext
  rintro ⟨u,y⟩
  let f := embed (X := X) (Z := Z) (n := p.n)
  by_cases h : ∃ z, f z = y
  · obtain ⟨z,rfl⟩ := h
    have inj : ∀ a b, f a = f b ↔ a = b := fun _ _ => (embed_inj _).eq_iff
    simp only [transmitted,ProbDist.map,Fintype.sum_prod_type,Function.comp_apply,
      Prod.map_apply,id_eq,Prod.mk.injEq]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    by_cases g : a = u
    · simp [g,f, (embed_inj (X := X) (Z := Z) p.n).eq_iff]
      rfl
    simp [g]
  have bad : ∃ i, ∀ z : Z, y i ≠ .inl z := by
    by_contra! hh
    choose z hz using hh
    exact h ⟨z,funext fun i => (hz i).symm⟩
  obtain ⟨i,hi⟩ := bad
  have zero (x : Fin p.n → X) : ((pad E).power p.n).trans x y = 0 := by
    apply prod_eq_zero (mem_univ i)
    cases e : y i with
    | inl z => exact (hi z e).elim
    | inr z => rfl
  have ne (z : Fin p.n → Z) : embed (X := X) z ≠ y := fun e => h ⟨z,e⟩
  simp [transmitted,ProbDist.map,Fintype.sum_prod_type,ne,ite_and,DMC.joint,lift,zero]

theorem pad_info [Nonempty Z] (E : DMC X Z) (p : Prefix X) :
    blockInfo (pad E) p = blockInfo E p := by
  unfold blockInfo
  rw [← pad_pmf]
  apply le_antisymm (mutualInfo_map_right_le _ _)
  let f := embed (X := X) (Z := Z) (n := p.n)
  have g := Function.leftInverse_invFun (embed_inj (X := X) (Z := Z) p.n)
  let P := transmitted (E.power p.n) p.law
  have h := mutualInfo_map_right_le (P.map (Prod.map id f)) (Function.invFun f)
  have e : (P.map (Prod.map id f)).map (Prod.map id (Function.invFun f)) = P := by
    rw [map_comp_eq]
    have e' : (Prod.map (id : p.U → p.U) (Function.invFun f)) ∘ Prod.map id f = id := by
      funext t
      exact Prod.ext rfl (g t.2)
    rw [e']
    apply law_ext
    intro t
    unfold ProbDist.map
    dsimp only
    rw [sum_eq_single t]
    · simp
    · exact fun z _ h => by simp [h]
    simp
  rwa [e] at h

variable {K : ℕ} [NeZero K] {D : Fin K → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]

omit [∀ j, Nonempty (D j)] in
theorem pad_capacity [Nonempty Z] (W : ∀ j, DMC X (D j)) (E : DMC X Z) :
    capacity W (pad E) = capacity W E := by
  have e : blockScore W (pad E) = blockScore W E := by
    funext p
    simp only [blockScore,pad_info]
  rw [capacity,capacity,e]

def size (D : Fin K → Type) [∀ j,Fintype (D j)] (X Z : Type) [Fintype X] [Fintype Z] :=
  Fintype.card (Pad X Z) + ∑ j, Fintype.card (D j)

def step (m : ℕ) (τ : ℚ) := min (1/2) (τ / (8 * (m+3)))

theorem step_pos (m : ℕ) {τ : ℚ} (ht : 0 < τ) : 0 < step m τ := by
  unfold step
  positivity

def weight (m : ℕ) (τ : ℚ) (ht : 0 < τ) : Weight where
  t := step m τ ^ 2
  pos := pow_pos (step_pos m ht) _
  le := by
    have h : step m τ ≤ 1/2 := min_le_left _ _
    nlinarith [step_pos m ht]

theorem budget (m : ℕ) {τ : ℚ} (ht : 0 < τ) (a : ℕ) (ha : a ≤ m) :
    modulus a (weight m τ ht).t ≤ (τ : ℝ)/4 := by
  have hr : 0 < (step m τ : ℝ) := by exact_mod_cast step_pos m ht
  have hu : (step m τ : ℝ) ≤ 1/2 := by
    have hh := Rat.cast_le (K := ℝ) |>.mpr (show step m τ ≤ 1/2 from min_le_left _ _)
    simpa using hh
  simp only [weight,Rat.cast_pow]
  apply le_trans (rational_modulus a hr hu)
  have h : (step m τ : ℝ) ≤ (τ : ℝ) / (8 * ((m:ℝ)+3)) := by
    exact_mod_cast (show step m τ ≤ τ / (8 * (m+3)) from min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h
  have g : (a:ℝ) ≤ m := by exact_mod_cast ha
  nlinarith [mul_le_mul_of_nonneg_left g hr.le]

variable [Nonempty X] [Nonempty Z] [DecidableEq X]

theorem accuracy (W : ∀ j, DMC X (D j)) (E : DMC X Z) (τ : ℚ) (ht : 0 < τ) :
    let r := weight (size D X Z) τ ht
    |capacity W E - capacity (fun j => blend (W j) (flat X (D j)) r) (approxEve E r)| ≤
      (τ : ℝ) / 2 := by
  intro r
  rw [← pad_capacity W E]
  have h : ∀ j, Close (W j) (blend (W j) (flat X (D j)) r) r.t :=
    fun j => blend_tv _ _ _
  have g : Close (pad E) (approxEve E r) r.t := blend_tv _ _ _
  apply le_trans (capacity_close (δ := fun _ => (r.t : ℝ)) h g)
  have hj : receiverMod D (fun _ => (r.t : ℝ)) ≤ (τ:ℝ)/4 := by
    apply sup'_le
    intro j hj
    exact budget _ ht _ (le_trans (single_le_sum (f := fun i => Fintype.card (D i))
      (fun _ _ => Nat.zero_le _) hj) (Nat.le_add_left _ _))
  have hz : modulus (Fintype.card (Pad X Z)) r.t ≤ (τ:ℝ)/4 :=
    budget _ ht _ (Nat.le_add_right _ _)
  linarith

theorem oracle_transfer (W : ∀ j, DMC X (D j)) (E : DMC X Z)
    (hw : ∀ j, RationalRows (W j)) (he : RationalRows E)
    (τ : ℚ) (ht : 0 < τ)
    (oracle : (∀ j, DMC X (D j)) → DMC X (Pad X Z) → ℚ → ℚ)
    (good : ∀ V F t, 0 < t → (∀ j, RationalRows (V j) ∧ PositiveRows (V j)) →
      RationalRows F → PositiveRows F → QuadraticSpan (columns F) →
      |capacity V F - (oracle V F t : ℝ)| ≤ t) :
    let r := weight (size D X Z) τ ht
    |capacity W E - (oracle (fun j => blend (W j) (flat X (D j)) r)
      (approxEve E r) (τ/2) : ℝ)| ≤ τ := by
  intro r
  have h := positive_eve E he r
  have g := good (fun j => blend (W j) (flat X (D j)) r) (approxEve E r) (τ/2)
    (by positivity) (fun j => ⟨(positive_receiver _ (hw j) r).1,
      (positive_receiver _ (hw j) r).2.1⟩) h.1 h.2.1 h.2.2.1
  have a := accuracy W E τ ht
  dsimp only at a
  push_cast at g
  exact (abs_sub_le _ _ _).trans ((add_le_add a g).trans (by linarith))

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Reduction
