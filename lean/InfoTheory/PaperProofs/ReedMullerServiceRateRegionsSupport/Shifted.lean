module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Simplex
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.FlatPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Shifted-cube allocations in codimension two

Enumerate ordered pairs of missing coordinates. Charge the first
coordinate alone for the first shift and both for the second shift.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

def distinctPairs (m : ℕ) := (univ : Finset (Fin m)).offDiag

def missingPair (hm : r+2 = m) (b : Fin m × Fin m) : Object r m :=
  if h : b.1 ≠ b.2 then
    ⟨({b.1,b.2} : Cube m)ᶜ,by
      rw [card_compl,Fintype.card_fin,card_pair h]
      omega⟩
  else origin r m

theorem pair_card (hm : r+2 = m) {b : Fin m × Fin m} (hb : b ∈ distinctPairs m) :
    (missingPair hm b).val.card = r := by
  have h : b.1 ≠ b.2 := (mem_offDiag.mp hb).2.2
  simp only [missingPair,dite_eq_left h,card_compl,Fintype.card_fin,card_pair h]
  omega

theorem shift_membership (hm : r+2 = m) {b : Fin m × Fin m} (hb : b ∈ distinctPairs m)
    (x : Cube m) :
    (x ∈ translateFlat (missingPair hm b).val {b.1} ↔ b.1 ∈ x ∧ b.2 ∉ x) ∧
    (x ∈ translateFlat (missingPair hm b).val {b.1,b.2} ↔ b.1 ∈ x ∧ b.2 ∈ x) := by
  have h : b.1 ≠ b.2 := (mem_offDiag.mp hb).2.2
  simp only [missingPair,dite_eq_left h,translateFlat,mem_image,mem_powerset]
  constructor
  · constructor
    · rintro ⟨t,ht,rfl⟩
      have hh : b.2 ∉ t := fun hx => mem_compl.mp (ht hx) (by simp)
      simp [hh,h.symm]
    rintro ⟨hx,hy⟩
    refine ⟨x.erase b.1,?_,?_⟩
    · intro i hi
      simp only [mem_erase] at hi
      simp only [mem_compl,mem_insert,mem_singleton]
      grind
    · ext; simp only [mem_union,mem_erase,mem_singleton]; grind
  · constructor
    · rintro ⟨t,ht,rfl⟩
      simp
    rintro ⟨hx,hy⟩
    refine ⟨x \ {b.1,b.2},?_,?_⟩
    · exact fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
    · ext; simp only [mem_union,mem_sdiff,mem_singleton,mem_insert]; grind

theorem shift_charge (hm : r+2 = m) (x : Cube m) (a b : ℝ) :
    ∑ t ∈ distinctPairs m,
      (cost (translateFlat (missingPair hm t).val {t.1}) a x +
       cost (translateFlat (missingPair hm t).val {t.1,t.2}) b x) =
    x.card*(m-(x.card:ℝ))*a + x.card*((x.card:ℝ)-1)*b := by
  have h₁ : (distinctPairs m).filter (fun t => x ∈ translateFlat (missingPair hm t).val {t.1})
      = x ×ˢ xᶜ := by
    ext t
    by_cases ht : t ∈ distinctPairs m
    · simp [ht,(shift_membership hm ht x).1]
    · have he : t.1 = t.2 := by simpa [distinctPairs] using ht
      simp [ht,he]
  have h₂ : (distinctPairs m).filter (fun t => x ∈ translateFlat (missingPair hm t).val {t.1,t.2})
      = x.offDiag := by
    ext t
    by_cases ht : t ∈ distinctPairs m
    · simp [ht,(shift_membership hm ht x).2,(mem_offDiag.mp ht).2.2]
    · have he : t.1 = t.2 := by simpa [distinctPairs] using ht
      simp [ht,he]
  unfold cost
  rw [sum_add_distrib,← sum_filter,← sum_filter,h₁,h₂,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_product,card_compl,Fintype.card_fin,offDiag_card]
  have hn : x.card ≤ m := by simpa using card_le_univ x
  have hle : x.card ≤ x.card*x.card := Nat.le_mul_self _
  rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub hle,Nat.cast_mul]
  ring

theorem shifted_rates (hm : r+2 = m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ j : ℕ, j ≤ m → (j:ℝ)*(m-(j:ℝ))*a + j*((j:ℝ)-1)*b ≤ 1) :
    let L := (m:ℝ)*(m-1:ℝ)*(a+b)
    1+L ∈ Totals (monomial r m) (fun _ => 1) ∧
    1/intercept r m 0 + L/4 ∈ monomialRatios r m := by
  let μ (t : Fin m × Fin m) (x) :=
    cost (translateFlat (missingPair hm t).val {t.1}) a x +
    cost (translateFlat (missingPair hm t).val {t.1,t.2}) b x
  let g (t : Fin m × Fin m) (i) :=
    request (missingPair hm t) a i + request (missingPair hm t) b i
  have h (t) (ht : t ∈ distinctPairs m) : Serves (monomial r m) (μ t) (g t) := by
    have he := pair_card hm ht
    have hd₁ : Disjoint (missingPair hm t).val {t.1} := by
      simp [missingPair,(mem_offDiag.mp ht).2.2]
    have hd₂ : Disjoint (missingPair hm t).val {t.1,t.2} := by
      simp [missingPair,(mem_offDiag.mp ht).2.2]
    exact (serve_one (shift_recovers _ he hd₁) ha).add
      (serve_one (shift_recovers _ he hd₂) hb)
  have hz := serve_one (standard_recovery (origin r m)) (zero_le_one (α := ℝ))
  let f (i) := request (origin r m) 1 i + ∑ t ∈ distinctPairs m, g t i
  have hf : Serves (monomial r m) (fun _ => 1) f := by
    apply (hz.add (Serves.sum _ _ _ h)).mono
    intro x
    unfold μ
    rw [shift_charge hm]
    by_cases he : x = ∅
    · simp [he,cost,origin]
    simpa [he,cost,origin] using hw x.card (by simpa using card_le_univ x)
  have hcost (p : Object r m → ℝ) (z : ℝ)
      (hp : ∀ i : Object r m, i.val.card = r → p i = z) :
      ∑ i, p i*f i = p (origin r m) + ((m:ℝ)*(m-1:ℝ)*(a+b))*z := by
    unfold f
    simp_rw [mul_add,mul_sum]
    rw [sum_add_distrib,sum_comm (s := univ) (t := distinctPairs m)]
    have he (t) (ht : t ∈ distinctPairs m) :
        ∑ i, p i*g t i = (a+b)*z := by
      simp [g,request,mul_add,mul_ite,sum_add_distrib,hp _ (pair_card hm ht)]
      ring
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,distinctPairs,offDiag_card,card_univ,
      Fintype.card_fin,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]
    simp [request,mul_ite]
    ring
  refine ⟨⟨_,hf,?_⟩,⟨_,hf,?_⟩⟩
  · simpa using hcost (fun _ => 1) 1 (fun _ _ => rfl)
  have he : intercept r m r = 4 := by
    unfold intercept
    rw [← hm,pow_add,pow_succ _ r]
    rw [show (2:ℝ)^r*2 - 2^r = 2^r by ring]
    field_simp
    ring
  have hp := hcost (fun i => (intercept r m i.val.card)⁻¹) (4:ℝ)⁻¹ (by
    intro i hi; rw [hi,he])
  simpa [origin,div_eq_mul_inv,mul_comm] using hp

theorem shift_units (hm : r+2 = m) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hw : ∀ j : ℕ, j ≤ m → (j:ℝ)*(m-(j:ℝ))*α + j*((j:ℝ)-1)*β ≤ m*((m:ℝ)-1)) :
    1+(α+β) ∈ Totals (monomial r m) (fun _ => 1) ∧
    1/intercept r m 0 + (α+β)/4 ∈ monomialRatios r m := by
  let D := (m:ℝ)*(m-1:ℝ)
  have hp : 0 < D := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    exact mul_pos (by linarith) (by linarith)
  have hh := shifted_rates hm (div_nonneg ha hp.le) (div_nonneg hb hp.le)
    (fun j hj => by
      rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ hp,one_mul]
      exact hw j hj)
  dsimp only at hh
  rwa [← add_div,mul_div_cancel₀ _ hp.ne'] at hh

theorem even_achievable (hm : r+2 = m) {t : ℕ} (ht : m = 2*t) :
    5 - 4/(m+2:ℝ) ∈ Totals (monomial r m) (fun _ => 1) ∧
    1+1/intercept r m 0 - 1/(m+2:ℝ) ∈ monomialRatios r m := by
  let α := 4*(t:ℝ)/(t+1:ℝ)
  let β := 2/(t+1:ℝ)
  have h : (m:ℝ) = 2*t := by exact_mod_cast ht
  have h₀ : 0 < (t:ℝ)+1 := by positivity
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hload (j : ℕ) (_ : j ≤ m) :
      (j:ℝ)*(m-(j:ℝ))*α + j*((j:ℝ)-1)*β ≤ m*((m:ℝ)-1) := by
    unfold α β
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h₀,h]
    have hs : 0 ≤ ((j:ℝ)-t)*((j:ℝ)-t-1) := by
      rcases le_or_gt j t with hj|hj
      · have hh : (j:ℝ) ≤ t := by exact_mod_cast hj
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hh : (t:ℝ)+1 ≤ j := by exact_mod_cast hj
        exact mul_nonneg (by linarith) (by linarith)
    linarith [mul_nonneg (show 0 ≤ 2*(2*(t:ℝ)-1) by linarith) hs]
  have hh := shift_units hm (show 0 ≤ α by unfold α; positivity) (show 0 ≤ β by unfold β; positivity) hload
  have htot : 1+(α+β) = 5 - 4/(m+2:ℝ) := by
    unfold α β
    rw [h]
    field_simp
    ring
  rwa [htot,show 1/intercept r m 0+(α+β)/4 =
    1+1/intercept r m 0 - 1/(m+2:ℝ) by rw [div_eq_mul_one_div 4 (m+2:ℝ)] at htot; linarith] at hh

theorem odd_achievable (hm : r+2 = m) {t : ℕ} (ht : m = 2*t+1) :
    5 - 4/(m+1:ℝ) ∈ Totals (monomial r m) (fun _ => 1) ∧
    1+1/intercept r m 0 - 1/(m+1:ℝ) ∈ monomialRatios r m := by
  let α := (m:ℝ)^2/(t+1:ℝ)^2
  let β := (m:ℝ)/(t+1:ℝ)^2
  have h : (m:ℝ) = 2*t+1 := by exact_mod_cast ht
  have h₀ : 0 < ((t:ℝ)+1)^2 := by positivity
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hload (j : ℕ) (_ : j ≤ m) :
      (j:ℝ)*(m-(j:ℝ))*α + j*((j:ℝ)-1)*β ≤ m*((m:ℝ)-1) := by
    unfold α β
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h₀,h]
    linarith [mul_nonneg (show 0 ≤ (2*(t:ℝ)+1)*(2*t) by positivity)
      (sq_nonneg ((j:ℝ)-t-1))]
  have hh := shift_units hm (show 0 ≤ α by unfold α; positivity)
    (show 0 ≤ β by unfold β; positivity) hload
  have htot : 1+(α+β) = 5 - 4/(m+1:ℝ) := by
    unfold α β
    rw [h]
    field_simp
    ring
  rwa [htot,show 1/intercept r m 0+(α+β)/4 =
    1+1/intercept r m 0 - 1/(m+1:ℝ) by rw [div_eq_mul_one_div 4 (m+1:ℝ)] at htot; linarith] at hh

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
