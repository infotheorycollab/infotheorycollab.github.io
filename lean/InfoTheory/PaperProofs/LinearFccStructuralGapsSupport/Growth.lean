module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Syndromes

/-! A direct counting proof of the growth estimate for the inner ball.
Assign each syndrome to the earliest translate by a smaller ball.
For each translate the number of assigned large-ball syndromes is
bounded both by the middle-ball size and by a power of the number
of assigned middle-ball syndromes. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l t n r : ℕ}
variable {F : V K k →ₗ[K] V K l}

theorem earliest (F : V K k →ₗ[K] V K l) (s d : ℕ) :
    ∃ f : V K l → V K l, ∀ x ∈ outcomes F (s+d),
      f x ∈ outcomes F s ∧ x - f x ∈ syndromeBall F d ∧
        ∀ v ∈ outcomes F s, x-v ∈ syndromeBall F d →
          Fintype.equivFin (V K l) (f x) ≤ Fintype.equivFin (V K l) v := by
  classical
  apply Classical.axiomOfChoice (β := fun _ : V K l => V K l) (r := fun x u =>
    x ∈ outcomes F (s+d) → u ∈ outcomes F s ∧ x-u ∈ syndromeBall F d ∧
    ∀ v ∈ outcomes F s, x-v ∈ syndromeBall F d →
      Fintype.equivFin (V K l) u ≤ Fintype.equivFin (V K l) v)
  intro x
  by_cases h : x ∈ outcomes F (s+d)
  · let S := (outcomes F s).filter fun v => x-v ∈ syndromeBall F d
    have hn : S.Nonempty := by
      obtain ⟨u,v,hu,hv,he⟩ := split_ball (mem_outcomes.mp h)
      exact ⟨u,mem_filter.mpr ⟨mem_outcomes.mpr hu,by rwa [he,add_sub_cancel_left]⟩⟩
    obtain ⟨u,hu,he⟩ := exists_min_image S (Fintype.equivFin _) hn
    exact ⟨u,fun _ => ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2,
      fun v hv hh => he v (mem_filter.mpr ⟨hv,hh⟩)⟩⟩
  exact ⟨0,fun h' => (h h').elim⟩

theorem assigned_digits {v x : V K l} (hx : x-v ∈ syndromeBall F t)
    (hv : v ∈ outcomes F n)
    (he : ∀ w ∈ outcomes F n, x-w ∈ syndromeBall F t →
      Fintype.equivFin (V K l) v ≤ Fintype.equivFin (V K l) w)
    (f : V K l → V K l)
    (hf : ∀ z ∈ outcomes F (n+1), f z ∈ outcomes F n ∧ z - f z ∈ syndromeBall F 1 ∧
      ∀ w ∈ outcomes F n, z-w ∈ syndromeBall F 1 →
        Fintype.equivFin (V K l) (f z) ≤ Fintype.equivFin (V K l) w) :
    ∃ u : Fin t → ↥((outcomes F (n+1)).filter fun y => f y = v),
      x = (∑ i, ((u i).val-v)) + v := by
  obtain ⟨z,hz,hs⟩ := decompose hx
  let y (i) := v+z i
  have hy (i) : y i ∈ outcomes F (n+1) :=
    mem_outcomes.mpr (add_ball (mem_outcomes.mp hv) (hz i))
  have hm (i) : f (y i) = v := by
    obtain ⟨h₁,h₂,h₃⟩ := hf _ (hy i)
    apply (Fintype.equivFin _).injective
    apply le_antisymm (h₃ v hv (by simpa [y] using hz i))
    apply he _ h₁
    have hu := add_ball (sum_ball (univ.erase i) z hz) h₂
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      Nat.sub_add_cancel (by have := i.isLt;omega)] at hu
    have ha : x - f (y i) = ∑ j ∈ univ.erase i, z j + (y i - f (y i)) := by
      have hh := sub_eq_iff_eq_add.mp hs
      rw [hh,← sum_erase_add _ z (mem_univ i)]
      unfold y
      abel
    rwa [ha]
  refine ⟨fun i => ⟨y i,mem_filter.mpr ⟨hy i,hm i⟩⟩,?_⟩
  simpa [y] using sub_eq_iff_eq_add.mp hs

theorem inner_fibers (F : V K k →ₗ[K] V K l) (n t : ℕ) :
    ∃ A X : V K l → ℕ,
      (outcomes F (n+t)).card = ∑ v ∈ outcomes F n, X v ∧
      (outcomes F (n+1)).card = ∑ v ∈ outcomes F n, A v ∧
      ∀ v ∈ outcomes F n, X v ≤ (outcomes F t).card ∧ X v ≤ (A v)^t := by
  obtain ⟨f,hf⟩ := earliest F n 1
  obtain ⟨g,hg⟩ := earliest F n t
  let A (v) := (outcomes F (n+1)).filter fun y => f y = v
  let X (v) := (outcomes F (n+t)).filter fun y => g y = v
  refine ⟨fun v => (A v).card,fun v => (X v).card,
    card_eq_sum_card_fiberwise (f := g) (fun x h => (hg x h).1),
    card_eq_sum_card_fiberwise (f := f) (fun x h => (hf x h).1),fun v hv => ?_⟩
  have hd (x : ↥(X v)) := hg x.val (mem_filter.mp x.property).1
  have hsub (x : ↥(X v)) : x.val - v ∈ syndromeBall F t := by
    simpa only [(mem_filter.mp x.property).2] using (hd x).2.1
  constructor
  · have h : X v ⊆ (outcomes F t).image (·+v) :=
      fun x hx => mem_image.mpr ⟨x-v,mem_outcomes.mpr (hsub ⟨x,hx⟩),sub_add_cancel _ _⟩
    exact (card_le_card h).trans card_image_le
  let e (u : Fin t → ↥(A v)) := (∑ i, ((u i).val-v)) + v
  have h : X v ⊆ univ.image e := by
    intro x hx
    have he := (hd ⟨x,hx⟩).2.2
    simp only [(mem_filter.mp hx).2] at he
    obtain ⟨u,hu⟩ := assigned_digits (hsub ⟨x,hx⟩) hv he f hf
    exact mem_image.mpr ⟨u,mem_univ _,hu.symm⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

theorem fiber_estimate {X A b T : ℕ} (ht : 0 < t) (hT : T^t ≤ b)
    (h : X ≤ b ∧ X ≤ A^t) : X*T ≤ A*b := by
  rcases le_total T A with hTA | hAT
  · rw [mul_comm]; exact Nat.mul_le_mul hTA h.1
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  calc
    _ ≤ A^(u+1)*T := Nat.mul_le_mul_right _ h.2
    _ = A*(A^u*T) := by ring
    _ ≤ A*(T^u*T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAT _))
    _ ≤ _ := Nat.mul_le_mul_left _ (by rwa [← pow_succ])

theorem inner_growth (ht : 0 < t) (h : (outcomes F t).card ≤ Fintype.card K^r) :
    (outcomes F (2*t-1)).card * Fintype.card K^(r/t) ≤ Fintype.card K^(2*r) := by
  obtain ⟨A,X,hX,hA,hh⟩ := inner_fibers F (t-1) t
  rw [show t-1+1 = t by omega] at hA
  have hT : (Fintype.card K^(r/t))^t ≤ Fintype.card K^r := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.div_mul_le_self _ _)
  rw [show 2*t-1 = t-1+t by omega,hX,sum_mul,two_mul,pow_add]
  calc
    _ ≤ ∑ v ∈ outcomes F (t-1), A v * Fintype.card K^r :=
      sum_le_sum fun v hv => fiber_estimate ht hT ⟨(hh v hv).1.trans h,(hh v hv).2⟩
    _ ≤ _ := by rw [← sum_mul,← hA]; exact Nat.mul_le_mul_right _ h

end InfoTheory.PaperProofs.LinearFccStructuralGaps
