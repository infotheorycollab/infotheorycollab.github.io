import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.DiagonalLimit

/-! Separating a signed local instrument ball without assuming primal attainment. -/
open scoped Matrix ComplexOrder Topology Matrix.Norms.Elementwise
open Filter
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local instance instFirstCountableChoi {ι κ : Type*} [Fintype ι] [Fintype κ] :
    FirstCountableTopology (Matrix ι κ ℂ) :=
  inferInstanceAs (FirstCountableTopology (ι → κ → ℂ))

abbrev ChoiSpace (α β : Type*) := Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ

private def costBall (t : ℝ) : Set (ChoiSpace α β) :=
  {J | ∃ (k : ℕ) (a : Fin k → ℝ) (M : Fin k → ChoiSpace α β),
    (∀ i, IsSignedLO (M i)) ∧ J = ∑ i, (a i : ℂ) • M i ∧ ∑ i, |a i| ≤ t}

private lemma convex_costBall (t : ℝ) : Convex ℝ (costBall (α := α) (β := β) t) := by
  rintro X ⟨k,a,M,hm,rfl,ha⟩ Y ⟨l,b,N,hn,rfl,hb⟩ c d hc hd he
  refine ⟨k+l,Fin.append (fun i => c * a i) (fun i => d * b i), Fin.append M N,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hm j
    · simpa using hn j
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Complex.ofReal_mul,
      Finset.smul_sum,← Complex.coe_smul,smul_smul]
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,abs_mul,abs_of_nonneg hc,
      abs_of_nonneg hd,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hc)
      (mul_le_mul_of_nonneg_left hb hd)).trans (by rw [← add_mul,he,one_mul])

lemma lo_support_bound {U : Matrix (α × β) (α × β) ℂ} {t : ℝ} (ht : 0 < t)
    (h : ∀ (f : ChoiSpace α β →L[ℝ] ℝ) (b : ℝ),
      (∀ X, IsSignedLO X → t * f X ≤ b) → f (choiMat U) ≤ b) :
    gammaLO U ≤ t := by
  have hmem : choiMat U ∈ closure (costBall t) := by
    by_contra hno
    haveI : LocallyConvexSpace ℝ (ChoiSpace α β) := NormedSpace.toLocallyConvexSpace
    obtain ⟨f,b,hlt,hgt⟩ := geometric_hahn_banach_closed_point
      (convex_costBall t).closure isClosed_closure hno
    refine (not_le.mpr hgt) (h f b ?_)
    intro X hx
    rw [← smul_eq_mul,← map_smul]
    exact (hlt _ (subset_closure (show t • X ∈ costBall t from
      ⟨1,fun _ => t,fun _ => X,fun _ => hx,by simp,by simp [abs_of_pos ht]⟩))).le
  by_cases hfeas : Feasible (choiMat U)
  · obtain ⟨J,hj,htend⟩ := mem_closure_iff_seq_limit.mp hmem
    by_contra! hu
    have hf : ∀ i, Feasible (J i) := by
      intro i
      obtain ⟨k,a,M,hm,he,_⟩ := hj i
      exact ⟨k,a,M,hm,he⟩
    obtain ⟨i,hi⟩ := (stable_bound hfeas J (Eventually.of_forall hf) htend hu).exists
    obtain ⟨k,a,M,hm,he,hcost⟩ := hj i
    exact hi.not_ge ((gammaOp_le_of_decomp a M hm he).trans hcost)
  · unfold gammaLO gammaOp
    rw [show {g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ) (M : Fin k → ChoiSpace α β),
        (∀ i, IsSignedLO (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i|} = ∅ by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨k,a,M,hm,he,_⟩
      exact hfeas ⟨k,a,M,hm,he⟩,Real.sInf_empty]
    exact ht.le

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
