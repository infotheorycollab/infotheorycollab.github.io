import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.DiscreteScheme

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
open InfoTheory.Bridge Filter
open scoped BigOperators Matrix Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M N K L : ℕ}
  {I : VLSAInstance F M N K} (S : Scheme I L)

def unitCost (F : Type) [Fintype F] (L : ℕ) : ℝ := L * log2 (Fintype.card F)

lemma cost_pos (h : 0 < L) : 0 < unitCost F L :=
  mul_pos (Nat.cast_pos.mpr h) (log2_pos_of_two_le Fintype.one_lt_card)

lemma unif {A : Type} [Fintype A] [Nonempty A] :
    shannonEntropy (ProbDist.uniform (α := A)) = log2 (Fintype.card A) := by
  classical
  have h := H2_uniform (α := A)
  unfold H2 at h
  rwa [show (ProbDist.uniform (α := A)).map id = ProbDist.uniform by
    apply probDist_ext;intro a;simp [ProbDist.map,ProbDist.uniform]] at h

theorem individual (R : Fin K → ℝ) (hR : ∀ k,S.μ.EntropyLe (fun w => S.z k w.2)
    (R k * unitCost F L)) : R ∈ I.R_ind := by
  classical
  choose h hh hb using sections S
  let p (i : S.X) := S.μ.p {w | S.x w=i}
  let mass (s : Finset S.X) := ∑ i ∈ s,p i
  have ht : Tendsto mass atTop (𝓝 1) := S.μ.masses S.x
  have hr : Tendsto (fun s k => R k / mass s) atTop (𝓝 R) := by
    apply tendsto_pi_nhds.mpr;intro k
    have hlim := (tendsto_const_nhds (x:=R k)).div ht (by norm_num)
    rw [div_one] at hlim
    exact hlim
  rw [prop_foundations_a_ind]
  apply (upwardHull_closure_H_set_closed I).mem_of_tendsto hr
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with s hs
  change 0 < mass s at hs
  have hc : ∑ i ∈ s,p i / mass s = 1 := by rw [← Finset.sum_div];exact div_self hs.ne'
  refine ⟨_,(closure_H_set_convex I).sum_mem
    (fun i _ => div_nonneg (S.px i).le hs.le) hc (fun i _ => hh i),fun k => ?_⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hs.le
  apply (mul_le_mul_iff_left₀ (cost_pos (F:=F) S.pos)).mp
  rw [Finset.sum_mul]
  let D (i : S.X) (a : S.Key k) := inv S k (S.m k i) a - S.anchor i k
  have hD (i) (w : Words F K L × S.Z) (hx : S.x w=i) :
      D i (S.z k w.2) = delta S i w k := by
    subst i;unfold D delta;rw [recover];rfl
  refine le_trans ?_ (S.μ.bound S.x S.px _ _ (hR k) (fun i w => delta S i w k) D hD s)
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [unitCost,mul_assoc] using hb i k) (S.px i).le

theorem joint (R X : Fin K → ℝ) (T : ℝ) (hR : ∀ k,S.μ.EntropyLe (fun w => S.z k w.2)
    (R k * unitCost F L)) (hX : ∀ k,S.μ.EntropyLe (fun w => S.m k (S.x w)) (X k * unitCost F L))
    (hT : S.μ.EntropyLe (fun w k => S.z k w.2) (T * unitCost F L)) :
    (X,R,T) ∈ I.R_joint := by
  rw [prop_foundations_a_joint]
  have hp := cost_pos (F:=F) S.pos
  refine ⟨fun k => ?_,individual S R hR,?_⟩
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [one_mul]
    refine S.μ.lower Prod.snd S.zx _ _ (hX k) (fun _ w => w.1 k)
      (fun a b => inv S k b (S.z k a)) ?_ _ ?_
    · rintro _ w rfl;exact recover S w k
    intro a
    rw [S.indep,unif,Fintype.card_fun,Fintype.card_fin]
    unfold unitCost log2;rw [Nat.cast_pow,Real.log_pow];exact le_of_eq (by ring)
  apply (mul_le_mul_iff_left₀ hp).mp
  refine S.μ.lower S.x S.px _ _ hT (fun _ w => I.G*w.1)
    (fun i b => I.G * (Matrix.of fun k => inv S k (S.m k i) (b k))) ?_ _ ?_
  · rintro _ w rfl
    congr 1;ext k j;exact congrFun (recover S w k) j
  intro i
  rw [uniform_G,unif]
  have hc : Fintype.card (Words F N L) = (Fintype.card F)^(N*L) := by
    change Fintype.card (Fin N → Fin L → F) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hc];unfold unitCost log2;rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul]
  exact le_of_eq (by ring)

/-- The finite-partition definition also covers variables with a fixed-length
field-symbol representation, irrespective of the size of the original alphabet. -/
lemma fixed {Ω A : Type} (μ : Law Ω) (Y : Ω → A) (n : ℕ)
    (c : Ω → Fin n → F) (g : (Fin n → F) → A)
    (hg : ∀ w,g (c w)=Y w) (hL : 0 < L) (r : ℝ) (hr : (n:ℝ)/L ≤ r) :
    μ.EntropyLe Y (r * unitCost F L) := by
  classical
  intro B _ f
  have he : μ.dist (f ∘ Y) = (μ.dist c).map (f ∘ g) := by
    apply probDist_ext;intro b
    simp only [Law.dist,ProbDist.map,Function.comp_apply]
    rw [← μ.sum c {w | f (Y w)=b}]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : f (g a)=b
    · rw [if_pos ha];congr 1;ext w;simp only [Set.mem_setOf_eq];grind
    rw [if_neg ha,show {w | c w=a ∧ w ∈ {w | f (Y w)=b}} = ∅ by
      ext w;simp only [Set.mem_setOf_eq,Set.notMem_empty];grind,μ.zero]
  rw [he]
  refine (shannonEntropy_map_le _ _).trans ((shannonEntropy_le_log2_card _).trans ?_)
  rw [Fintype.card_fun,Fintype.card_fin]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (cost_pos (F:=F) hL).le)
  unfold unitCost log2;rw [Nat.cast_pow,Real.log_pow]
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  exact le_of_eq (by field_simp)

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
