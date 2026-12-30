module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Slots

/-! Consequences of the finite coordinate-split and permutation searches. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
    {F : V K 31 →ₗ[K] V K 5} {P : V K 31 →ₗ[K] V K 9}

def SplitExclusion (K : Type) [Field K] [DecidableEq K] :=
  ∀ w : V K 5 → V K 9,
  (∀ s, s ≠ 0 → ∀ i, w s (Fin.natAdd 4 i) = s i) →
  (∀ s, s ≠ 0 → 4 ≤ hammingNorm (w s)) →
  (∀ s t, s ≠ 0 → t ≠ 0 → s ≠ t → 3 ≤ hammingDist (w s) (w t)) →
  (∀ s t u, s ≠ 0 → t ≠ 0 → u ≠ 0 → s+t+u ≠ 0 → 2 ≤ hammingNorm (w s+w t+w u)) →
  False

def CycleExclusion (K : Type) [Field K] [DecidableEq K] :=
  ∀ (π : Equiv.Perm (Fin 9)) (z : Fin 5 → V K 9),
  (∀ i j, z (i+1) j = z i (π j)) →
  (∀ i j, i ≠ j → 3 ≤ hammingDist (z i) (z j)) → False

theorem leader_axis (hq : Fintype.card K = 2) {x : V K 5 → V K 31} (hx : Leaders F x)
    {s : V K 5} (hs : s ≠ 0) : ∃ i, x s = axis i := by
  obtain ⟨he,hw⟩ := hx.2 s
  have hn : hammingNorm (x s) ≠ 0 := by
    intro hh
    rw [hammingNorm_eq_zero.mp hh,map_zero] at he
    exact hs he.symm
  obtain ⟨i,c,hc,hi⟩ := one_axis (show hammingNorm (x s) = 1 by omega)
  exact ⟨i,by rwa [(binary_values hq c).resolve_left hc,one_smul] at hi⟩

omit [Fintype K] in
theorem leader_dist (hp : Valid F 2 P) {x : V K 5 → V K 31} (hx : Leaders F x)
    {s t : V K 5} (hne : s ≠ t) : 3 ≤ hammingDist (P (x s)) (P (x t)) := by
  have h := hp (x s) (x t) (by rw [(hx.2 s).1,(hx.2 t).1];exact hne)
  have h' := wt_of_sub (x s) (x t)
  rw [wt_sub] at h'
  have := (hx.2 s).2
  have hh := (hx.2 t).2
  omega

theorem no_split (hq : Fintype.card K = 2) (hc : SplitExclusion K)
    (hb : syndromeBall F 1 = Set.univ) (hp : Valid F 2 P) :
    ¬∀ i j, P (axis i) (Fin.natAdd 4 j) = F (axis i) j := by
  intro he
  obtain ⟨x,hx⟩ := leaders_exist hb
  apply hc (P ∘ x)
  · intro s hs j
    obtain ⟨i,hi⟩ := leader_axis hq hx hs
    rw [Function.comp_apply,hi,he,← hi,(hx.2 s).1]
  · intro s hs
    have h := hp (x s) 0 (by rw [map_zero,(hx.2 s).1];exact hs)
    rw [map_zero,hammingDist_zero_right,hammingDist_zero_right] at h
    rw [Function.comp_apply]
    have := (hx.2 s).2
    omega
  · exact fun _ _ _ _ h => leader_dist hp hx h
  intro s t u _ _ _ hn
  have h := hp (x s+x t+x u) 0 (by
    rw [map_add,map_add,map_zero,(hx.2 s).1,(hx.2 t).1,(hx.2 u).1];exact hn)
  rw [map_zero,hammingDist_zero_right,hammingDist_zero_right,map_add,map_add] at h
  have h₁ := (wt_triangle (x s) (x t)).trans (Nat.add_le_add (hx.2 s).2 (hx.2 t).2)
  have h₂ := (wt_triangle (x s+x t) (x u)).trans (Nat.add_le_add h₁ (hx.2 u).2)
  simp only [Function.comp_apply]
  omega

theorem no_frobenius (hq : Fintype.card K = 2) (hc : CycleExclusion K)
    (hb : syndromeBall F 1 = Set.univ) (hp : Valid F 2 P)
    {L : Type} [Field L] [Fintype L] [Algebra K L] (e : V K 5 ≃ₗ[K] L)
    (π : Equiv.Perm (Fin 9)) :
    ¬∀ i j, e (F (axis j)) = e (F (axis i)) ^ 2 →
      ∀ a, P (axis j) a = P (axis i) (π a) := by
  intro he
  obtain ⟨x,hx⟩ := leaders_exist hb
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card,← Fintype.card_congr e.toEquiv] at hg
  have ho : orderOf g = 31 := by simpa [V,hq] using hg
  let s (i : Fin 5) := e.symm (↑(g^(2^i.val)) : L)
  have hs (i : Fin 5) : s i ≠ 0 := by
    intro h
    have h' := congrArg e h
    rw [show s i = e.symm _ from rfl,e.apply_symm_apply,map_zero] at h'
    exact Units.ne_zero _ h'
  have hi : Function.Injective s := by
    intro i j h
    have ht (a : Fin 5) : 2^a.val < orderOf g := by rw [ho];fin_cases a <;> decide
    have hh : 2^i.val = 2^j.val := pow_injOn_Iio_orderOf (x := g)
      (ht i) (ht j) (Units.ext (e.symm.injective h))
    exact Fin.ext ((Nat.pow_right_injective (by decide : 2 > 1)) hh)
  have hc' (i : Fin 5) : e (s (i+1)) = e (s i)^2 := by
    simp only [s,e.apply_symm_apply,← Units.val_pow_eq_pow_val,← pow_mul]
    have hu : g^32 = g := by
      rw [show (32:ℕ) = 31+1 by decide,pow_succ,← ho,pow_orderOf_eq_one,one_mul]
    fin_cases i <;> norm_num [hu]
  apply hc π (fun i => P (x (s i)))
  · intro i j
    obtain ⟨a,ha⟩ := leader_axis hq hx (hs i)
    obtain ⟨b,hb'⟩ := leader_axis hq hx (hs (i+1))
    rw [ha,hb']
    exact he a b (by rw [← ha,← hb',(hx.2 _).1,(hx.2 _).1,hc']) j
  exact fun _ _ h => leader_dist hp hx (hi.ne h)

end InfoTheory.PaperProofs.LinearFccStructuralGaps
