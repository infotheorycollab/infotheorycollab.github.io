module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Projective
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Divisors

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus

open Finset Polynomial
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

theorem full_lag (x : K) : lagProd univ x = -1 := by
  have he : Lagrange.nodal univ (@id K) = X^(Fintype.card K)-X := by
    simpa [basePoints] using base_nodal K (K := K)
  have hh := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) (mem_univ x)
  rw [he,derivative_sub,derivative_X_pow,FiniteField.cast_card_eq_zero,C_0,zero_mul,
    derivative_X,zero_sub,eval_neg,eval_one,Lagrange.eval_nodal] at hh
  exact hh.symm

theorem full_orth (hc : Fintype.card K+1 = 2*k)
    (f : K[X]) (hf : f.degree < k) (g : K[X]) (hg : g.degree < k) :
    (∑ x : K, f.eval x * g.eval x) + f.coeff (k-1) * g.coeff (k-1) = 0 := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  have hf' : f.natDegree ≤ k-1 := by
    have := (natDegree_lt_iff_degree_lt hf0).mpr hf
    omega
  have hg' : g.natDegree ≤ k-1 := by
    have := (natDegree_lt_iff_degree_lt hg0).mpr hg
    omega
  have hh := Lagrange.coeff_eq_sum (v := id) (s := univ) (Set.injOn_id _)
    ((natDegree_lt_iff_degree_lt (mul_ne_zero hf0 hg0)).mp (natDegree_mul_le.trans_lt
      (by rw [card_univ]; omega : f.natDegree + g.natDegree < (univ : Finset K).card)))
  rw [card_univ,show Fintype.card K-1=(k-1)+(k-1) by omega,
    coeff_mul_add_eq_of_natDegree_le hf' hg'] at hh
  rw [hh,← sum_add_distrib]
  refine sum_eq_zero fun x _ => ?_
  change _ + (f*g).eval x / lagProd univ x = 0
  rw [full_lag,eval_mul,div_neg,div_one,add_neg_cancel]

theorem full_rs (hc : Fintype.card K+1 = 2*k) :
    ExtendedDualGRS univ k (fun _ => (1:K)) 1 := by
  intro w b
  simp only [one_mul]
  constructor
  · rintro ⟨f,hf,hw,rfl⟩ g hg
    simp_rw [fun x => hw x (mem_univ x)]
    exact full_orth hc f hf g hg
  intro hw
  obtain ⟨U,_,hcU⟩ := exists_subset_card_eq (show k ≤ (univ : Finset K).card by rw [card_univ]; omega)
  let f := Lagrange.interpolate U id w
  have hf : f.degree < k := hcU ▸ Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  have hwu (a) (ha : a ∈ U) : w a = f.eval a :=
    (Lagrange.eval_interpolate_at_node w (Set.injOn_id _) ha).symm
  have hd (g : K[X]) (hg : g.degree < k) :
      (∑ a : K, (w a - f.eval a)*g.eval a) + (b-f.coeff (k-1))*g.coeff (k-1) = 0 := by
    simp_rw [sub_mul,sum_sub_distrib]
    linear_combination hw g hg - full_orth hc f hf g hg
  have hU : Uᶜ.card = k-1 := by rw [card_compl]; omega
  have hb : b = f.coeff (k-1) := by
    have hh := hd (Lagrange.nodal Uᶜ id) (by rw [Lagrange.degree_nodal]; exact_mod_cast
      (show Uᶜ.card < k by omega))
    have hm : (Lagrange.nodal Uᶜ id).coeff (k-1) = 1 := by
      rw [← hU,← Lagrange.natDegree_nodal (v := @id K)]
      exact Lagrange.nodal_monic
    rw [hm,mul_one,sum_eq_zero,zero_add] at hh
    · exact sub_eq_zero.mp hh
    intro x _
    by_cases hx : x ∈ U
    · rw [hwu x hx,sub_self,zero_mul]
    rw [show eval x (Lagrange.nodal Uᶜ id) = 0 from
      Lagrange.eval_nodal_at_node (v := id) (mem_compl.mpr hx),mul_zero]
  refine ⟨f,hf,?_,hb⟩
  intro a _
  by_cases ha : a ∈ U
  · exact hwu a ha
  have ha' := mem_compl.mpr ha
  let R := Uᶜ.erase a
  let g := Lagrange.nodal R id
  have hg : g.degree < k := by
    unfold g
    rw [Lagrange.degree_nodal]
    exact_mod_cast (show R.card < k by unfold R; rw [card_erase_of_mem ha']; omega)
  have he := hd g hg
  rw [hb,sub_self,zero_mul,add_zero,sum_eq_single_of_mem a (mem_univ a)] at he
  · have hga : g.eval a ≠ 0 := Lagrange.eval_nodal_not_at_node fun _ hy => (mem_erase.mp hy).1.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hga)
  intro x _ hx
  by_cases hxu : x ∈ U
  · rw [hwu x hxu,sub_self,zero_mul]
  rw [show g.eval x = 0 from Lagrange.eval_nodal_at_node (v := id)
    (mem_erase.mpr ⟨hx,mem_compl.mpr hxu⟩),mul_zero]

/-- Corollary 1 including the full projective length. -/
theorem divisor (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 3) {d : ℕ} (hd : 4 ∣ d) (hv : d ∣ Fintype.card K+1) :
    (∃ T : Finset K, T.card = d ∧
      ∃ v : K → K, (∀ x ∈ T, v x ≠ 0) ∧ SelfDualGRS T (d/2) v) ∨
    (Fintype.card K+1 = d ∧ ExtendedDualGRS univ (d/2) (fun _ => (1:K)) 1) := by
  rcases (Nat.le_of_dvd (by omega) hv).eq_or_lt with he|he
  · exact .inr ⟨he.symm,full_rs (by omega)⟩
  exact .inl (proper_divisor K hq hd hv he)

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus
