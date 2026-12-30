import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardParity

namespace InfoTheory.PaperProofs.Dmbc.Parity
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Z : Type} [Fintype Z] {n : ℕ} (p : ProbDist Z)

theorem marginal_no_gain {c : ℝ} (hc : 0 ≤ c) :
    region 0 c (tuples (p.prod ProbDist.uniform) (coords n)) = poly 0 c := by
  ext R
  constructor
  · rintro ⟨a,ha,hac,hR⟩
    obtain ⟨U,hU,P,hP,hg,hx,hi⟩ := tuple_repr _ _ ha
    rw [bits_base] at hx hi
    have he := Hc_pi_le P (fun t => t.1.2) (fun t => (t.2,t.1.1))
    simp only [coords] at hi
    simp only [← hx, ← hi, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at he
    refine ⟨hR.1,fun S hS => ?_⟩
    have hs := sum_le_sum_of_subset_of_nonneg (f := a.2) (subset_univ S)
      (fun i _ _ => (hg i).1)
    have hv := hR.2 S hS
    simp only [zero_add, Pi.zero_apply, sum_const_zero, add_zero] at hv ⊢
    linarith
  · intro hR
    exact ⟨0,tuples_zero _ _,hc,by simpa using hR⟩

def A (p : ProbDist Z) (n : ℕ) := tuples (law n p) (coords (n+1))

theorem parity_bounds (hn : 0 < n) {a} (ha : a ∈ A p n) :
    (∀ j, 0 ≤ a.2 j ∧ T a ≤ a.2 j ∧ a.2 j ≤ 1) ∧ (n : ℝ) * T a ≤ a.1 := by
  obtain ⟨U,hU,P,hP,hg,hx,hi⟩ := tuple_repr _ _ ha
  rw [parity_base p hn] at hx hi
  simp only [coords] at hi
  let z := fun t : (Z × Bits (n+1)) × U => (t.2,t.1.1)
  have he (j : Fin (n+1)) : T a ≤ a.2 j := by
    have hs : Hc P (fun t => t.1.2) z ≤ Hc P (fun t => t.1.2 ∘ j.succAbove) z := by
      refine Hc_le_of_fun _ _ _ _ (fun v _ => fill j v) (fun t ht => ?_)
      have hp : P.fst.pmf t.1 ≠ 0 := by
        have hu := single_le_sum (f := fun u => P.pmf (t.1,u))
          (fun u _ => P.nonneg _) (mem_univ t.2)
        exact ne_of_gt ((lt_of_le_of_ne (P.nonneg _) (Ne.symm ht)).trans_le hu)
      rw [hP] at hp
      exact (fill_back j _ (law_support p _ hp)).symm
    have hv := hs.trans (Hc_pi_le _ _ _)
    unfold z at hv
    simp only [Function.comp_apply, ← hx, ← hi, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hv
    unfold T
    rw [Fin.sum_univ_succAbove _ j]
    linarith
  refine ⟨fun j => ⟨(hg j).1,he j,sub_nonneg.mp ((hi j).symm ▸ (Hc_nonneg _ _ _))⟩,?_⟩
  have h := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  unfold T at *
  linarith

theorem wyner_eq (hn : 0 < n) : wyner (A p n) 1 = n := by
  apply IsLeast.csInf_eq
  have h := tuples_base (law n p) (coords (n+1))
  rw [parity_base p hn] at h
  constructor
  · exact ⟨_,⟨h,by simp [T]⟩,rfl⟩
  · rintro _ ⟨a,⟨ha,he⟩,rfl⟩
    simpa [he] using (parity_bounds p hn ha).2

def cuts (n : ℕ) (c : ℝ) : Set (Fin (n+1) → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ (∀ S : Finset (Fin (n+1)), S.Nonempty → S ≠ univ →
    ∑ i ∈ S, R i ≤ c) ∧ ∑ i, R i ≤ c + min (c / (n : ℝ)) 1}

theorem scaled (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (t * n,fun _ => t) ∈ A p n := by
  have he := scale_tuple _ _ (tuples_base (law n p) (coords (n+1))) ht ht'
  rw [parity_base p hn] at he
  have e : t • ((n : ℝ), fun _ : Fin (n+1) => (1:ℝ)) = (t * n,fun _ => t) :=
    Prod.ext rfl (funext fun i => mul_one t)
  rw [e] at he
  exact he

theorem region_eq (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    region 0 c (A p n) = cuts n c := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  ext R
  constructor
  · rintro ⟨a,ha,hr,hR⟩
    obtain ⟨hi,hs⟩ := parity_bounds p hn ha
    rw [zero_add] at hR
    refine ⟨hR.1,fun S hS hne => ?_,?_⟩
    · obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, j ∈ S from
        fun h => hne (eq_univ_of_forall h))
      have he := sum_le_sum_of_subset_of_nonneg (f := a.2)
        (show S ⊆ univ.erase j from fun i h => mem_erase.mpr
          ⟨fun e => hj (e ▸ h),mem_univ i⟩) (fun i _ _ => (hi i).1)
      have hl := (hi j).2.1
      unfold T at hl
      linarith [sum_erase_add univ a.2 (mem_univ j), hR.2 S hS]
    · have h : T a ≤ min (c / (n : ℝ)) 1 :=
        le_min ((le_div_iff₀ hn').mpr (by rw [mul_comm]; exact hs.trans hr))
          ((hi 0).2.1.trans (hi 0).2.2)
      unfold T at h
      linarith [hR.2 univ univ_nonempty]
  · rintro ⟨hR,hS,hTot⟩
    let t := max 0 ((∑ i, R i) - c)
    have ht : 0 ≤ t := le_max_left _ _
    have ht' : t ≤ min (c / (n : ℝ)) 1 :=
      max_le (le_min (div_nonneg hc hn'.le) zero_le_one) (by linarith)
    have hr := (le_div_iff₀ hn').mp (ht'.trans (min_le_left _ _))
    have he (i : Fin (n+1)) : t ≤ R i := by
      have hh : (univ.erase i).Nonempty := card_pos.mp (by
        rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega)
      have hne : univ.erase i ≠ univ := fun e => notMem_erase i univ (e.symm ▸ mem_univ i)
      exact max_le (hR i) (by linarith [hS _ hh hne, sum_erase_add univ R (mem_univ i)])
    refine ⟨_,scaled p hn ht (ht'.trans (min_le_right _ _)),hr,
      (Dmbc.split (sub_nonneg.mpr hr) hR).mpr ⟨fun i => R i - t,fun i => sub_nonneg.mpr (he i),?_,?_⟩⟩
    · rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      change _ ≤ c - t * n
      have hh : (∑ i, R i) - c ≤ t := le_max_right _ _
      linarith
    · intro i
      simp

theorem sum_eq (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    sumCap (region 0 c (A p n)) = c + min (c / (n : ℝ)) 1 := by
  let t := min (c / (n : ℝ)) 1
  have ht : 0 ≤ t := le_min (div_nonneg hc (by positivity)) zero_le_one
  have hr : t * n ≤ c := (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp (min_le_left _ _)
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨R,hR,he⟩ := (poly_peak (B := fun _ : Fin (n+1) => t) (fun _ => ht)
      (sub_nonneg.mpr hr)).1
    refine ⟨R,⟨_,scaled p hn ht (min_le_right _ _),hr,by simpa using hR⟩,?_⟩
    rw [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    change _ = c + t
    ring
  · rintro _ ⟨R,hR,rfl⟩
    rw [region_eq p hn hc] at hR
    exact hR.2.2

theorem strict (hn : 1 < n) {c : ℝ} (hc : 0 < c) (hcn : c < n) :
    c < sumCap (region 0 c (A p n)) ∧ sumCap (region 0 c (A p n)) < c + 1 := by
  have hn' : (0:ℝ) < n := by positivity
  rw [sum_eq p (by omega) hc.le, min_eq_left ((div_lt_one hn').mpr hcn).le]
  exact ⟨lt_add_of_pos_right _ (div_pos hc hn'), add_lt_add_right ((div_lt_one hn').mpr hcn) _⟩

open Lean in
run_cmd do
  for decl in [``marginal_no_gain, ``parity_bounds, ``wyner_eq, ``region_eq, ``sum_eq, ``strict] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Parity
