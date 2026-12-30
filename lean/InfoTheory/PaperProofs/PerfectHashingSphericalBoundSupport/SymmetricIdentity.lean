import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Elementary symmetric identities used in the weighted embedding. -/

open Finset

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [DecidableEq α]

/-- Elementary symmetric polynomial evaluated on a selected set of symbols. -/
def elementary (s : Finset α) (j : ℕ) (f : α → ℝ) : ℝ :=
  ∑ T ∈ s.powersetCard j, ∏ a ∈ T, f a

/-- Reindex a subset with a new symbol as a larger subset with a marked symbol. -/
theorem sum_insert_marked {V : Type*} [AddCommMonoid V] (s : Finset α) (j : ℕ)
    (g : Finset α → α → V) :
    (∑ T ∈ s.powersetCard j, ∑ a ∈ s \ T, g (insert a T) a) =
      ∑ T ∈ s.powersetCard (j+1), ∑ a ∈ T, g T a := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩)
    (fun a _ => ⟨a.1.erase a.2,a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,b⟩ h
    have hT := Finset.mem_sigma.mp h
    obtain ⟨hs,hj⟩ := Finset.mem_powersetCard.mp hT.1
    obtain ⟨hbs,hbT⟩ := Finset.mem_sdiff.mp hT.2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hbs hs,by rw [Finset.card_insert_of_notMem hbT,hj]⟩,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨U,b⟩ h
    have hU := Finset.mem_sigma.mp h
    obtain ⟨hs,hj⟩ := Finset.mem_powersetCard.mp hU.1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans hs,by rw [Finset.card_erase_of_mem hU.2,hj]; omega⟩,
      Finset.mem_sdiff.mpr ⟨hs hU.2,Finset.notMem_erase _ _⟩⟩
  · rintro ⟨T,b⟩ h
    have hb := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
    simp [Finset.erase_insert hb]
  · rintro ⟨U,b⟩ h
    simp [Finset.insert_erase (Finset.mem_sigma.mp h).2]
  · intro a ha
    rfl

/-- Count each larger subset once for each choice of its distinguished symbol. -/
theorem elementary_succ_weighted (s : Finset α) (j : ℕ) (f : α → ℝ) :
    (∑ T ∈ s.powersetCard j, (∏ a ∈ T, f a) * (∑ b ∈ s \ T, f b)) =
      (j+1 : ℕ) • elementary s (j+1) f := by
  unfold elementary
  simp_rw [Finset.mul_sum]
  rw [Finset.smul_sum]
  have he (U : Finset α) (hU : U ∈ s.powersetCard (j+1)) :
      (j+1 : ℕ) • (∏ a ∈ U, f a) = ∑ _a ∈ U, ∏ b ∈ U, f b := by
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hU).2]
  rw [Finset.sum_congr rfl he, ← sum_insert_marked s j (fun T _ => ∏ b ∈ T, f b)]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.prod_insert (Finset.mem_sdiff.mp ha).2, mul_comm]

theorem elementary_one (s : Finset α) (f : α → ℝ) :
    elementary s 1 f = ∑ a ∈ s,f a := by
  simp [elementary,Finset.powersetCard_one]

theorem elementary_reciprocal (s : Finset α) {j : ℕ} (hj : j ≤ s.card) (f : α → ℝ)
    (hpos : ∀ a ∈ s, 0 < f a) :
    elementary s (s.card-j) f =
      (∏ a ∈ s, f a) * elementary s j (fun a => (f a)⁻¹) := by
  unfold elementary
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun T _ => s \ T) (fun U _ => s \ U) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hT
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,by
      rw [Finset.card_sdiff_of_subset hs,hcard]; omega⟩
  · intro U hU
    obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hU
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,by
      rw [Finset.card_sdiff_of_subset hs,hcard]⟩
  · intro T hT
    have hTs := (Finset.mem_powersetCard.mp hT).1
    ext a
    by_cases ha : a ∈ T
    · simp [Finset.mem_sdiff,ha,hTs ha]
    · simp [Finset.mem_sdiff,ha]
  · intro U hU
    have hUs := (Finset.mem_powersetCard.mp hU).1
    ext a
    by_cases ha : a ∈ U
    · simp [Finset.mem_sdiff,ha,hUs ha]
    · simp [Finset.mem_sdiff,ha]
  · intro T hT
    have hTs := (Finset.mem_powersetCard.mp hT).1
    have hprod := Finset.prod_sdiff (Finset.sdiff_subset : s \ T ⊆ s) (f := f)
    have he : s \ (s \ T) = T := by
      ext a
      by_cases ha : a ∈ T
      · simp [Finset.mem_sdiff,ha,hTs ha]
      · simp [Finset.mem_sdiff,ha]
    rw [he] at hprod
    have hne : (∏ a ∈ s \ T, f a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha => (hpos a (Finset.mem_sdiff.mp ha).1).ne'
    rw [Finset.prod_inv_distrib, ← hprod]
    exact (mul_inv_cancel_right₀ hne _).symm

private theorem elementary_two_times (s : Finset α) (f : α → ℝ) :
    2*elementary s 2 f = (∑ a ∈ s,f a)^2 - ∑ a ∈ s,f a^2 := by
  have h := elementary_succ_weighted s 1 f
  rw [Finset.powersetCard_one, Finset.sum_map] at h
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, Nat.reduceAdd,
      nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [← h]
  have hs (a : α) (ha : a ∈ s) : (∑ b ∈ s.erase a, f b) = (∑ b ∈ s,f b)-f a := by
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ ha)
  rw [Finset.sum_congr rfl (fun a ha => by rw [hs a ha])]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← pow_two]

/-- The nonnegative deficit is a sum of squared reciprocal differences. -/
private theorem reciprocal_deficit (s : Finset α) (y : α → ℝ)
    (hy : ∀ a ∈ s, 0 ≤ y a) :
    let p₁ := ∑ a ∈ s,y a
    let p₂ := ∑ a ∈ s,y a^2
    let p₃ := ∑ a ∈ s,y a^3
    0 ≤ -p₁^3+((s.card:ℝ)+1)*p₁*p₂-(s.card:ℝ)*p₃ ∧
      ((∀ a ∈ s, ∀ b ∈ s, y a = y b) →
        -p₁^3+((s.card:ℝ)+1)*p₁*p₂-(s.card:ℝ)*p₃ = 0) := by
  intro p₁ p₂ p₃
  have hsum : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (y a-y b)^2*(p₁-y a-y b) := by
    refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
    by_cases hab : a = b
    · simp [hab]
    have hbound : y a+y b ≤ p₁ := by
      change y a+y b ≤ ∑ t ∈ s, y t
      have hsub : ({a,b} : Finset α) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
      simpa [Finset.sum_pair hab] using
        (Finset.sum_le_sum_of_subset_of_nonneg (f := y) hsub (fun t ht _ => hy t ht))
    exact mul_nonneg (sq_nonneg _) (by linarith only [hbound])
  have he : (∑ a ∈ s, ∑ b ∈ s, (y a-y b)^2*(p₁-y a-y b)) =
      2*(-p₁^3+((s.card:ℝ)+1)*p₁*p₂-(s.card:ℝ)*p₃) := by
    have hinner (a : α) :
        (∑ b ∈ s, (y a-y b)^2*(p₁-y a-y b)) =
        p₁*((s.card:ℝ)*(y a)^2 + p₂ - 2*(y a)*p₁) -
        ((s.card:ℝ)*(y a)^3 + p₃ - (y a)^2*p₁ - y a*p₂) := by
      calc
        _ = ∑ b ∈ s, (p₁*((y a)^2 + (y b)^2 - 2*(y a)*y b) -
            ((y a)^3 + (y b)^3 - (y a)^2*y b - y a*(y b)^2)) :=
          Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul, p₁, p₂, p₃]
    rw [Finset.sum_congr rfl (fun a _ => hinner a)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const,nsmul_eq_mul,p₁,p₂,p₃]
    ring
  constructor
  · rw [he] at hsum
    linarith
  · intro hc
    have hzero : (∑ a ∈ s, ∑ b ∈ s, (y a-y b)^2*(p₁-y a-y b)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      simp [hc a ha b hb]
    rw [he] at hzero
    linarith

/-- Appendix A, including equality at a constant vector. -/
theorem embedding_cost_identity [Fintype α] (f : α → ℝ) (hα : 3 ≤ Fintype.card α)
    (hf : ∀ a, 0 < f a) :
    let n := Fintype.card α
    let d (a : α) := elementary (Finset.univ.erase a) (n-2) f
    let L := (n : ℝ) * ∑ a, f a*(d a)^2
    let R := 2*((n : ℝ)-1)*elementary Finset.univ (n-1) f * elementary Finset.univ (n-2) f
    L ≤ R ∧ ((∀ a b, f a = f b) → L = R) := by
  intro n d
  let y := fun a => (f a)⁻¹
  let P := ∏ a, f a
  let p₁ := ∑ a, y a
  let p₂ := ∑ a, (y a)^2
  let p₃ := ∑ a, (y a)^3
  have hE₁ : elementary Finset.univ (n-1) f = P*p₁ := by
    simpa [P,p₁,y,elementary_one] using elementary_reciprocal Finset.univ (j := 1)
      (by simpa [n] using (show 1 ≤ n by omega)) f (fun a _ => hf a)
  have hE₂ : 2*elementary Finset.univ (n-2) f = P*(p₁^2-p₂) := by
    have h := elementary_reciprocal Finset.univ (j := 2)
      (by simpa [n] using (show 2 ≤ n by omega)) f (fun a _ => hf a)
    rw [Finset.card_univ] at h
    change elementary Finset.univ (n-2) f = P*elementary Finset.univ 2 y at h
    calc
      _ = P*(2*elementary Finset.univ 2 y) := by rw [h]; ring
      _ = _ := by simp only [elementary_two_times, p₁, p₂]
  have hd (a : α) : d a = P*y a*(p₁-y a) := by
    have hcard : (Finset.univ.erase a).card = n-1 := by simp [n]
    have hcard' : (Finset.univ.erase a).card-1 = n-2 := by rw [hcard]; omega
    unfold d
    rw [← hcard', elementary_reciprocal (Finset.univ.erase a) (j := 1)
      (by rw [hcard];omega) f (fun b _ => hf b), elementary_one]
    have hP := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ a)
    have hp := Finset.sum_erase_add Finset.univ y (Finset.mem_univ a)
    have hPa : (∏ i ∈ Finset.univ.erase a, f i) = P*y a := by
      change (∏ i ∈ Finset.univ.erase a, f i) = (∏ i, f i)*(f a)⁻¹
      rw [← hP]
      exact (mul_inv_cancel_right₀ (hf a).ne' _).symm
    rw [hPa, show (∑ b ∈ Finset.univ.erase a,y b) = p₁-y a by exact eq_sub_of_add_eq hp]
  have hfdi (a : α) : f a * (d a)^2 = P^2*(p₁^2*y a-2*p₁*(y a)^2+(y a)^3) := by
    rw [hd]
    unfold y
    field_simp [(hf a).ne']
    <;> ring
  have hfd : (∑ a, f a*(d a)^2) = P^2*(p₁^3-2*p₁*p₂+p₃) := by
    rw [Finset.sum_congr rfl (fun a _ => hfdi a), ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    change P^2*(p₁^2*p₁-2*p₁*p₂+p₃) = _
    ring
  obtain ⟨hdef,hdefeq⟩ := reciprocal_deficit Finset.univ y fun a _ => inv_nonneg.mpr (hf a).le
  change 0 ≤ -p₁^3+((n:ℝ)+1)*p₁*p₂-(n:ℝ)*p₃ at hdef
  have he₂ : elementary Finset.univ (n-2) f = (P*(p₁^2-p₂))/2 := by linarith only [hE₂]
  dsimp only
  rw [hfd,hE₁,he₂]
  refine ⟨by nlinarith only [mul_nonneg (sq_nonneg P) hdef],fun hc => ?_⟩
  have he := hdefeq (fun a _ b _ => by simp only [y,hc a b])
  change -p₁^3+((n:ℝ)+1)*p₁*p₂-(n:ℝ)*p₃ = 0 at he
  have h := congrArg (fun z : ℝ => P^2*z) he
  nlinarith only [h]

run_cmd do
  for result in #[``sum_insert_marked, ``elementary_succ_weighted, ``embedding_cost_identity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
