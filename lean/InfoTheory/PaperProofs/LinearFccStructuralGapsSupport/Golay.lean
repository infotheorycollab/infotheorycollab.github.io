module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.BlockGap

/-! The two disjoint blocked pairs extracted from each normalized clique
cannot both exploit a one-dimensional kernel. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l r t : ℕ}

def Blocked (z : Fin 6 → V K 10) (i j : Fin 6) :=
  i ≠ j ∧ ∀ w : V K 10, 5 ≤ hammingNorm w → 6 ≤ hammingDist w (z i) →
    6 ≤ hammingDist w (z j) → ∃ m, hammingDist w (z m) < 4

def TwoBlocked (K : Type) [Field K] [DecidableEq K] :=
  ∀ z : Fin 6 → V K 10, (∀ i, 6 ≤ hammingNorm (z i)) →
    (∀ i j, i ≠ j → 5 ≤ hammingDist (z i) (z j)) →
    ∃ i j a b, Blocked z i j ∧ Blocked z a b ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b

omit [Fintype K] in
theorem parity_shift {F : V K k →ₗ[K] V K l} {p : V K k → V K r} (hp : Valid F t p) :
    Valid F t (fun x => p x - p 0) := by
  intro x y h
  rw [← wt_sub (p x-p 0),sub_sub_sub_cancel_right,wt_sub]
  exact hp x y h

omit [Fintype K] in
theorem singleton_bounds {F : V K k →ₗ[K] V K l} (hd : Distinct F)
    {p : V K k → V K r} (hp : Valid F t p) (h0 : p 0 = 0) :
    (∀ i, 2*t ≤ hammingNorm (p (axis i))) ∧
    ∀ i j, i ≠ j → 2*t-1 ≤ hammingDist (p (axis i)) (p (axis j)) := by
  constructor
  · intro i
    have h := hp (axis i) 0 (by rw [map_zero];exact hd.1 i)
    rw [h0,hammingDist_zero_right,hammingDist_zero_right,weight_axis] at h
    omega
  intro i j hij
  have h := hp (axis i) (axis j) (hd.2.ne hij)
  have hw := wt_of_sub (axis i : V K k) (axis j)
  rw [wt_sub,weight_axis,weight_axis] at hw
  omega

omit [DecidableEq K] in
theorem unique_nonzero (hq : Fintype.card K = 2) {F : V K 6 →ₗ[K] V K 5}
    (hf : Function.Surjective F) {x y : V K 6} (hx : F x = 0) (hy : F y = 0)
    (hn : x ≠ 0) (hm : y ≠ 0) : x = y := by
  classical
  let S := LinearMap.ker F
  let := Fintype.ofFinite S
  have hr : finrank K S = 1 := by
    have h := rank_ker F hf
    rw [show finrank K (V K 6) = 6 by simp [V]] at h
    change finrank K (LinearMap.ker F) = 1
    omega
  have hc : Fintype.card S = 2 := by rw [Module.card_eq_pow_finrank (K := K),hr,hq,pow_one]
  have hn' : (univ.erase (0 : S)).card ≤ 1 := by simp [hc]
  have he := card_le_one.mp hn'
  exact congrArg Subtype.val (he (a := (⟨x,hx⟩ : S))
    (mem_erase.mpr ⟨fun h => hn (congrArg Subtype.val h),mem_univ _⟩)
    (b := (⟨y,hy⟩ : S)) (mem_erase.mpr ⟨fun h => hm (congrArg Subtype.val h),mem_univ _⟩))

theorem blocked_collision (hq : Fintype.card K = 2) {F : V K 6 →ₗ[K] V K 5}
    (hd : Distinct F) {p : V K 6 → V K 10} (hp : Valid F 3 p) (h0 : p 0 = 0)
    {i j : Fin 6} (hb : Blocked (fun i => p (axis i)) i j) :
    ∃ m, m ≠ i ∧ m ≠ j ∧ F (axis i + axis j - axis m) = 0 := by
  let x := (axis i : V K 6) + axis j
  have hw : hammingNorm x ≤ 2 := by
    have h := wt_triangle (axis i : V K 6) (axis j)
    rw [weight_axis,weight_axis] at h
    exact h
  have hn : F x ≠ 0 := by
    intro h
    rw [show x = axis i + axis j from rfl,map_add] at h
    exact hb.1 (hd.2 (add_right_cancel (h.trans (cube_add hq _).symm)))
  have h := hp x 0 (by rw [map_zero];exact hn)
  rw [h0,hammingDist_zero_right,hammingDist_zero_right] at h
  have hi := hp x (axis i) (by
    unfold x;rw [map_add];exact fun h => hd.1 j (add_left_cancel (h.trans (add_zero _).symm)))
  have hj := hp x (axis j) (by
    unfold x;rw [map_add];exact fun h => hd.1 i (add_right_cancel (h.trans (zero_add _).symm)))
  rw [← wt_sub,show x - axis i = axis j by unfold x;abel,weight_axis] at hi
  rw [← wt_sub,show x - axis j = axis i by unfold x;abel,weight_axis] at hj
  obtain ⟨m,hm⟩ := hb.2 (p x) (by omega) (by dsimp;omega) (by dsimp;omega)
  dsimp at hm
  refine ⟨m,by rintro rfl;omega,by rintro rfl;omega,?_⟩
  change F (x-axis m) = 0
  rw [map_sub,sub_eq_zero]
  by_contra hne
  have he := hp x (axis m) hne
  have hw' := wt_of_sub x (axis m)
  rw [wt_sub,weight_axis] at hw'
  omega

theorem golay_six (hq : Fintype.card K = 2) (hb : TwoBlocked K)
    {F : V K 6 →ₗ[K] V K 5} (hf : Function.Surjective F) (hd : Distinct F) :
    11 ≤ red F 3 .unrestricted := by
  by_contra! hn
  obtain ⟨p,hp⟩ := attained F 3 .unrestricted
  obtain ⟨q,hq'⟩ := pad (show red F 3 .unrestricted ≤ 10 by omega) hp
  have hu := parity_shift hq'
  obtain ⟨hw,hs⟩ := singleton_bounds hd hu (sub_self _)
  obtain ⟨i,j,a,b,hij,hab,hia,hib,hja,hjb⟩ := hb _ hw hs
  obtain ⟨m,hmi,hmj,hm⟩ := blocked_collision hq hd hu (sub_self _) hij
  obtain ⟨n,hna,hnb,hn⟩ := blocked_collision hq hd hu (sub_self _) hab
  have he := unique_nonzero hq hf hm hn
    (fun h => by simpa [axis,hmi,Ne.symm hij.1] using congrFun h i)
    (fun h => by simpa [axis,hna,Ne.symm hab.1] using congrFun h a)
  by_cases h : n = i
  · subst n
    simpa [axis,hmj,hij.1,Ne.symm hja,Ne.symm hjb] using congrFun he j
  simpa [axis,hmi,Ne.symm hij.1,Ne.symm hia,Ne.symm hib,h] using congrFun he i

theorem golay_exact (hq : Fintype.card K = 2) (hb : TwoBlocked K)
    (hm : packingNumber K 10 3 = 6) (hg : LinearAt K 23 12 7)
    {F : V K k →ₗ[K] V K 5} (hf : Function.Surjective F) (hd : Distinct F)
    (hl : 6 ≤ k) (hu : k ≤ 12) :
    red F 3 .unrestricted = 11 ∧ red F 3 .linear = 11 := by
  have hν := distinct_count hd.1 (binary_lines hq hd.1 hd.2)
  have h₁ : 11 ≤ red F 3 .unrestricted := by
    rcases hl.eq_or_lt with rfl|h
    · exact golay_six hq hb hf hd
    exact force_packing (r := 10) (by decide) (by rw [hν,hq,hm];simp;omega)
  have h₂ := (linear_class_bound (t := 3) F).trans
    (linear_at_le (linear_shorter (r := 11) (k := k) (by decide) hu hg))
  have h₃ := (le_min_iff.mp (basic_order F 3).1).1
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
