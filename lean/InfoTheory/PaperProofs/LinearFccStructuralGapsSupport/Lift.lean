module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Covers

/-! Projective lifting by mutually complementary graphs, with horizontal
and vertical directions reserved for the two zero labels. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K W L : Type} [Field K] [DecidableEq K] [Fintype K] [AddCommGroup W]
    [Module K W] [Field L] [Fintype L] {n d m h : ℕ}

omit [Fintype K] [Fintype L] in
theorem graph_cover {z : Fin n → W} (hs : Saturating K z) (f : Fin n ↪ L)
    (S : Finset (W × L × L))
    (h₁ : ∀ t : L, (0,t,0) ∈ S) (h₂ : ∀ t : L, (0,0,t) ∈ S)
    (h₃ : ∀ i : Fin n, ∀ a : K, a ≠ 0 → ∀ t : L, (a • z i,t,f i*t) ∈ S) :
    Covers S := by
  rintro ⟨x,u,v⟩
  by_cases hx : x = 0
  · exact ⟨_,h₁ u,_,h₂ v,by simp [hx]⟩
  have one (i) (a : K) (he : a • z i = x) :
      ∃ p ∈ S, ∃ q ∈ S, p+q = (x,u,v) := by
    have ha : a ≠ 0 := fun h => hx (by rw [← he,h,zero_smul])
    exact ⟨_,h₃ i a ha u,_,h₂ (v-f i*u),by simp [he]⟩
  obtain ⟨i,j,a,b,he⟩ := hs x
  by_cases ha : a = 0
  · exact one j b (by simpa [ha] using he)
  by_cases hb : b = 0
  · exact one i a (by simpa [hb] using he)
  by_cases hij : i = j
  · exact one j (a+b) (by rw [add_smul];simpa [hij] using he)
  let t := (v-f j*u)/(f i-f j)
  have ht : (f i-f j)*t = v-f j*u := mul_div_cancel₀ _
    (sub_ne_zero.mpr (f.injective.ne hij))
  refine ⟨_,h₃ i a ha t,_,h₃ j b hb (u-t),?_⟩
  simp only [Prod.mk_add_mk,Prod.mk.injEq]
  exact ⟨he,add_sub_cancel _ _,by linear_combination ht⟩

theorem graph_lift [FiniteDimensional K W] [Algebra K L] {z : Fin n → W}
    (hs : Saturating K z) (hn : n ≤ Fintype.card L)
    (hd : finrank K W = d) (hl : finrank K L = h) :
    SphereCover K (d+2*h)
      (n*(Fintype.card K-1)*Fintype.card L + (2*Fintype.card L-1)) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := L) (by simpa)
  let A : Finset (W × L × L) := univ.image fun t => (0,t,0)
  let B : Finset (W × L × L) := univ.image fun t => (0,0,t)
  let I := ((univ : Finset (Fin n)) ×ˢ (univ.erase (0:K))) ×ˢ (univ : Finset L)
  let g (p : (Fin n × K) × L) : W × L × L := (p.1.2 • z p.1.1,p.2,f p.1.1*p.2)
  let T := I.image g
  let S := T ∪ (A ∪ B)
  have h₁ (t : L) : (0,t,0) ∈ S := by simp [S,A]
  have h₂ (t : L) : (0,0,t) ∈ S := by simp [S,B]
  have h₃ (i : Fin n) (a : K) (ha : a ≠ 0) (t : L) : (a • z i,t,f i*t) ∈ S := by
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨((i,a),t),by simp [I,ha],rfl⟩))
  have hc : ClosedDirections K S := by
    have h0 : (0 : W × L × L) ∈ S := h₁ 0
    refine ⟨h0,fun c x hx => ?_⟩
    by_cases he : c = 0
    · rwa [he,zero_smul]
    simp only [S,T,A,B,mem_union,mem_image] at hx
    rcases hx with ⟨⟨⟨i,a⟩,t⟩,hp,rfl⟩|⟨t,_,rfl⟩|⟨t,_,rfl⟩
    · have ha : a ≠ 0 := by simpa [I] using hp
      simpa [g,mul_smul,mul_smul_comm] using h₃ i (c*a) (mul_ne_zero he ha) (c • t)
    · simpa using h₁ (c • t)
    · simpa using h₂ (c • t)
  apply sphere_cover hc (graph_cover hs f S h₁ h₂ h₃)
  · have ha : A.card ≤ Fintype.card L := card_image_le.trans (card_univ.le)
    have hb : B.card ≤ Fintype.card L := card_image_le.trans (card_univ.le)
    have h0 : (0 : W × L × L) ∈ A ∩ B := by simp [A,B,Prod.zero_eq_mk]
    have hh := card_union_add_card_inter A B
    have hp := card_pos.mpr ⟨_,h0⟩
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ (by omega)
    exact card_image_le.trans (by simp [I,card_erase_of_mem])
  rw [finrank_prod,finrank_prod,hd,hl,two_mul]

theorem lift_sphere {z : Fin n → V K (2*d+1)} (hs : Saturating K z)
    (hm : d+1 ≤ m) (hn : n ≤ Fintype.card K^(m-d)) :
    SphereCover K (2*m+1) (n*(Fintype.card K-1)*Fintype.card K^(m-d) +
      (2*Fintype.card K^(m-d)-1)) := by
  apply with_extension K (show 0 < m-d by omega)
  intro L _ _ _ hd
  have he : Fintype.card L = Fintype.card K^(m-d) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L),hd]
  have hh := graph_lift hs (hn.trans he.ge) (show finrank K (V K (2*d+1)) = 2*d+1 by
    simp [V]) hd
  rwa [he,show 2*d+1+2*(m-d) = 2*m+1 by omega] at hh

theorem round_threshold {q : ℕ} (hq : 3 ≤ q)
    (hn : n ≤ (q^(d+1)-2)/(q-1)) : n*(q-1)+q ≤ q^(d+1) := by
  have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < q-1)).mp hn
  let b := ∑ i ∈ range (d+1), q^i
  have hb : b*(q-1) = q^(d+1)-1 := geom_sum_mul_of_one_le (by omega) _
  have hp : 3 ≤ q^(d+1) := hq.trans (by
    simpa using Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ d+1 by omega))
  have hn' : n+1 ≤ b := Nat.lt_of_mul_lt_mul_right (by omega : n*(q-1) < b*(q-1))
  have hh := Nat.mul_le_mul_right (q-1) hn'
  rw [add_mul,one_mul] at hh
  omega

theorem lift_bound {q : ℕ} (hq : 3 ≤ q) (hm : d+1 ≤ m)
    (hn : n ≤ (q^(d+1)-2)/(q-1))
    (hh : (m+1)*(q-1) ≤ (q-2)*q^(m-d)+1) :
    n*(q-1)*q^(m-d)+(2*q^(m-d)-1)+(m+1)*(q-1) ≤ q^(m+1) := by
  have h := Nat.mul_le_mul_right (q^(m-d)) (round_threshold hq hn)
  rw [add_mul,←pow_add,show d+1+(m-d) = m+1 by omega] at h
  have he : q*q^(m-d) = (q-2)*q^(m-d)+2*q^(m-d) := by
    rw [←add_mul,Nat.sub_add_cancel (by omega)]
  have : 0 < q^(m-d) := by positivity
  omega

theorem projective_lift {z : Fin n → V K (2*d+1)} (hs : Saturating K z)
    (hq : 3 ≤ Fintype.card K) (hm : d+1 ≤ m)
    (hn : n ≤ (Fintype.card K^(d+1)-2)/(Fintype.card K-1))
    (hn' : n ≤ Fintype.card K^(m-d)-1)
    (hh : (m+1)*(Fintype.card K-1) ≤ (Fintype.card K-2)*Fintype.card K^(m-d)+1) :
    ∃ ν, ν ≤ (Fintype.card K^(m+1)-1)/(Fintype.card K-1)-(m+1) ∧
      ∃ F : V K ν →ₗ[K] V K (2*m+1), Function.Surjective F ∧
        (points F).card = ν ∧ syndromeBall F 2 = Set.univ ∧ (gaps F 1).1 = m := by
  have h := compact_cover (by omega : 0 < 2*m+1)
    (lift_sphere hs hm (hn'.trans (Nat.sub_le _ _))) (lift_bound hq hm hn hh)
    (by omega) (by unfold slack;split <;> omega)
  rwa [show 2*m+1-(m+1) = m by omega] at h

end InfoTheory.PaperProofs.LinearFccStructuralGaps
