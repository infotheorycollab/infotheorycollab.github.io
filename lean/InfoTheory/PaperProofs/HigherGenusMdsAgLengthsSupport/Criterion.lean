module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Square
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Multiplier
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset Module
open scoped Classical
noncomputable section

variable {J F : Type*} [AddCommGroup J] [Fintype J] [Field F] {n k g : ℕ}

/-- The separating family is the actual complex character group. -/
def dualAt (b : J) : AddChar J ℂ →* Circle where
  toFun χ := ⟨χ b,mem_sphere_zero_iff_norm.mpr (χ.norm_apply _)⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

omit [Fintype J] in
lemma char_product {ι : Type*} (χ : AddChar J ℂ) (S : Finset ι) (x : ι → J) :
    χ (∑ i ∈ S, x i) = ∏ i ∈ S, χ (x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,prod_insert hi,χ.map_add_eq_mul,ih]

lemma separates {a b : J} (h : a ≠ b) : ∃ χ : AddChar J ℂ, χ a ≠ χ b := by
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr (sub_ne_zero.mpr h)
  refine ⟨χ,fun he => hχ ?_⟩
  rw [χ.map_sub_eq_div,he,div_self]
  exact norm_pos_iff.mp (by rw [χ.norm_apply]; norm_num)

/-- Standard divisor input for a fixed code: an effective residual class
gives a nonzero function vanishing on those coordinates. Injectivity of
the evaluation map ensures a nonzero word. -/
def Residual (C : Submodule F (Fin n → F)) (x : Fin n → J) (b : J) (θ : Set J) (k : ℕ) :=
  ∀ S : Finset (Fin n), S.card = k → b - ∑ i ∈ S, x i ∈ θ →
    ∃ v ∈ C, v ≠ 0 ∧ ∀ i ∈ S, v i = 0

variable {C : Submodule F (Fin n → F)} {x : Fin n → J} {b : J} {θ : Set J}

omit [Fintype J] in
lemma avoids_theta (hr : Residual C x b θ k) (h : MeetsSingleton C k)
    (S : Finset (Fin n)) (hs : S.card = k) : b - ∑ i ∈ S, x i ∉ θ := by
  intro he
  obtain ⟨v,hv,hn,hz⟩ := hr S hs he
  have hw := h.2 v hv hn
  have hl := card_le_card (show S ⊆ univ.filter fun i => v i = 0 from
    fun i hi => mem_filter.mpr ⟨mem_univ _,hz i hi⟩)
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => v i = 0)
  rw [card_univ,Fintype.card_fin] at hc
  change n-k+1 ≤ (univ.filter fun i => ¬ v i = 0).card at hw
  omega

theorem avoids_dual {X : Type*} {d : ℕ} (hr : Residual C x b θ k)
    (h : MeetsSingleton C k) (y : X → J) (hy : ∀ f : Fin d → X, ∑ j, y (f j) ∈ θ) :
    Avoids (dualAt ∘ x) (dualAt ∘ y) (dualAt b) k d := by
  intro S hs f
  have hn : (∑ i ∈ S, x i) + (∑ j, y (f j)) ≠ b := by
    intro he
    apply avoids_theta hr h S (mem_powersetCard.mp hs).2
    rw [← he,add_sub_cancel_left]
    exact hy f
  obtain ⟨χ,hχ⟩ := separates hn
  rw [χ.map_add_eq_mul,char_product,char_product] at hχ
  exact ⟨χ,hχ⟩

omit [Fintype J] in
/-- Change base point by translating a degree-k target and each Abel
coordinate. Translation of the residual locus is written separately. -/
lemma rebase (hr : Residual C x b θ k) (a : J) (d : ℕ) :
    Residual C (fun i => x i-a) (b-(k+d) • a) {z | z + d • a ∈ θ} k := by
  intro S hs he
  apply hr S hs
  change b-(k+d) • a - (∑ i ∈ S, (x i-a)) + d • a ∈ θ at he
  rw [sum_sub_distrib,sum_const,hs,add_smul] at he
  convert he using 1
  abel

/-- All four avoidances for the genus-three multiplier follow from a
single residual criterion at the chosen base point. -/
theorem avoids_three {X Y : Type*} (hr : Residual C x b θ k) (h : MeetsSingleton C k)
    (P : X → J) (D : Y → J) (p : X) (hp : P p = 0)
    (hP : ∀ u v, P u + P v ∈ θ) (hD : ∀ v, D v ∈ θ) :
    Avoids (dualAt ∘ x) (dualAt ∘ P) (dualAt b) k 0 ∧
    Avoids (dualAt ∘ x) (dualAt ∘ P) (dualAt b) k 1 ∧
    Avoids (dualAt ∘ x) (dualAt ∘ D) (dualAt b) k 1 ∧
    Avoids (dualAt ∘ x) (dualAt ∘ P) (dualAt b) k 2 := by
  refine ⟨avoids_dual hr h _ ?_,avoids_dual hr h _ ?_,avoids_dual hr h _ ?_,avoids_dual hr h _ ?_⟩
  · intro f; simpa [hp] using hP p p
  · intro f; simpa [hp] using hP (f 0) p
  · intro f; simpa using hD (f 0)
  intro f
  rw [Fin.sum_univ_two]
  exact hP _ _

/-- Coordinates on the Riemann–Roch spaces after choosing bases. Their
dimension comes from deg G = k+g−1 and vanishing of the complementary
space. For each S the subspace below models L(G−∑ S). -/
structure DivisorSpaces (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (x : Fin n → J) (rat θ : Set J) (g k : ℕ) where
  eval : J → V →ₗ[F] (Fin n → F)
  sections : J → Finset (Fin n) → Submodule F V
  rank : finrank F V + g = (k+g-1) + 1
  vanish : ∀ b ∈ rat, ∀ S v, v ∈ sections b S ↔ ∀ i ∈ S, eval b v i = 0
  negative : ∀ b ∈ rat, ∀ S, k+g-1 < S.card → sections b S = ⊥
  effective : ∀ b ∈ rat, ∀ S, S.card = k →
    (0 < finrank F (sections b S) ↔ b - ∑ i ∈ S, x i ∈ θ)

namespace DivisorSpaces
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {rat : Set J}
  (D : DivisorSpaces F V x rat θ g k)

omit [Fintype J] [FiniteDimensional F V] in
lemma injective (hb : b ∈ rat) (hn : k+g-1 < n) : Function.Injective (D.eval b) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have he := (D.vanish b hb univ v).mpr (fun i _ => by rw [hv]; rfl)
  rw [D.negative b hb univ (by simpa using hn)] at he
  exact he

def codes (hk : 1 ≤ k) (hn : k+g-1 < n) : Evaluations F k x rat θ where
  space b := LinearMap.range (D.eval b)
  rank b hb := by
    have h := (D.eval b).finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr (D.injective hb hn),finrank_bot] at h
    have hr := D.rank
    omega
  vanish b hb v hv hne S hs hz := by
    obtain ⟨u,rfl⟩ := hv
    have hu := (D.vanish b hb S u).mpr hz
    apply (D.effective b hb S hs).mp
    exact finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u,hu⟩,fun h =>
      hne (by rw [show u = 0 from congrArg Subtype.val h,map_zero])⟩

omit [Fintype J] in
lemma residual (hk : 1 ≤ k) (hn : k+g-1 < n) (hb : b ∈ rat) :
    Residual ((D.codes hk hn).space b) x b θ k := by
  intro S hs he
  obtain ⟨u,hu⟩ := finrank_pos_iff_exists_ne_zero.mp ((D.effective b hb S hs).mpr he)
  refine ⟨D.eval b u,⟨u,rfl⟩,?_,(D.vanish b hb S u).mp u.property⟩
  exact fun h => hu (Subtype.ext (D.injective hb hn (h.trans (map_zero _).symm)))

omit [Fintype J] in
theorem singleton_iff (hk : 1 ≤ k) (hn : k+g-1 < n) (hb : b ∈ rat) :
    MeetsSingleton ((D.codes hk hn).space b) k ↔
    ∀ S : Finset (Fin n), S.card = k → b - ∑ i ∈ S, x i ∉ θ := by
  exact ⟨fun h => avoids_theta (D.residual hk hn hb) h,
    meets_of_avoids (D.codes hk hn) (by omega) hb⟩

end DivisorSpaces
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
