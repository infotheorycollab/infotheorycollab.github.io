import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MultiLetterCore
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MomentInequality

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 4. Sum-Rate Decomposition and `I(U; V)` Quadratic Bound -/

private lemma shannonEntropy_kernel {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : α → ProbDist β) :
    shannonEntropy ({ pmf := fun ab => P.pmf ab.1 * (W ab.1).pmf ab.2
                      nonneg := fun ab => mul_nonneg (P.nonneg _) ((W _).nonneg _)
                      sum_one := by
                        rw [Fintype.sum_prod_type]
                        have hinner : ∀ a : α, ∑ b : β, P.pmf a * (W a).pmf b = P.pmf a := fun a => by
                          rw [← Finset.mul_sum, (W a).sum_one, mul_one]
                        simp_rw [hinner]
                        exact P.sum_one } : ProbDist (α × β)) =
    shannonEntropy P + ∑ a : α, P.pmf a * shannonEntropy (W a) := by
  unfold shannonEntropy negPLogP
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P.pmf a ≤ 0
  · have ha0 : P.pmf a = 0 := le_antisymm ha (P.nonneg a)
    simp [ha0]
  · have hapos : 0 < P.pmf a := lt_of_not_ge ha
    rw [if_neg ha, Finset.mul_sum]
    have h1 : -P.pmf a * log2 (P.pmf a) =
        ∑ b : β, (if (W a).pmf b ≤ 0 then (0 : ℝ) else -(P.pmf a * (W a).pmf b) * log2 (P.pmf a)) := by
      have : ∀ b : β, (if (W a).pmf b ≤ 0 then (0 : ℝ) else -(P.pmf a * (W a).pmf b) * log2 (P.pmf a)) =
          (-P.pmf a * log2 (P.pmf a)) * (W a).pmf b := by
        intro b
        by_cases hb : (W a).pmf b ≤ 0
        · have hb0 : (W a).pmf b = 0 := le_antisymm hb ((W a).nonneg b)
          simp [hb0]
        · rw [if_neg hb]; ring
      simp_rw [this, ← Finset.mul_sum, (W a).sum_one, mul_one]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (W a).pmf b ≤ 0
    · have hb0 : (W a).pmf b = 0 := le_antisymm hb ((W a).nonneg b)
      simp [hb0]
    · have hbpos : 0 < (W a).pmf b := lt_of_not_ge hb
      have hmulpos : 0 < P.pmf a * (W a).pmf b := mul_pos hapos hbpos
      dsimp only
      rw [if_neg (not_le.mpr hmulpos), if_neg hb, if_neg hb]
      have hlog_mul : log2 (P.pmf a * (W a).pmf b) = log2 (P.pmf a) + log2 ((W a).pmf b) := by
        unfold log2; rw [Real.log_mul hapos.ne' hbpos.ne', add_div]
      rw [hlog_mul]; ring

private lemma shannonEntropy_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) :
    shannonEntropy (P.prod Q) = shannonEntropy P + shannonEntropy Q := by
  have h := shannonEntropy_kernel P (fun _ => Q)
  have heq : ({ pmf := fun ab => P.pmf ab.1 * Q.pmf ab.2
                nonneg := fun ab => mul_nonneg (P.nonneg _) (Q.nonneg _)
                sum_one := by
                  rw [Fintype.sum_prod_type]
                  have hinner : ∀ a : α, ∑ b : β, P.pmf a * Q.pmf b = P.pmf a := fun a => by
                    rw [← Finset.mul_sum, Q.sum_one, mul_one]
                  simp_rw [hinner]; exact P.sum_one } : ProbDist (α × β)) = P.prod Q :=
    probDist_ext fun _ => rfl
  rw [heq] at h
  rw [h, ← Finset.sum_mul, P.sum_one, one_mul]

/-- `I(X^k, Y^k; U, V) = I(X^k; U) + I(Y^k; V) - I(U; V)` for `btBlockJoint`. -/
theorem btBlock_sum_rate_eq {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V) :
    mutualInfo (btBlockJoint p hp0 hp1 W₁ W₂) =
      mutualInfo (btBlockXU W₁) + mutualInfo (btBlockXU W₂) -
      mutualInfo (btBlockJoint p hp0 hp1 W₁ W₂).snd := by
  have hJ_fst : (btBlockJoint p hp0 hp1 W₁ W₂).fst = dsbsBlockDist k p hp0 hp1 := by
    apply probDist_ext; intro xy; unfold ProbDist.fst btBlockJoint; dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (W₂ xy.2).sum_one, mul_one, ← Finset.mul_sum, (W₁ xy.1).sum_one, mul_one]
  have hUV_fst : (btBlockJoint p hp0 hp1 W₁ W₂).snd.fst = (btBlockXU W₁).snd := by
    apply probDist_ext; intro u; unfold ProbDist.fst ProbDist.snd btBlockJoint btBlockXU; dsimp only
    rw [Finset.sum_comm]
    have h1 : ∑ xy : (Fin k → Bool) × (Fin k → Bool), ∑ v : V,
        (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ xy.1).pmf u * (W₂ xy.2).pmf v =
        ∑ x : Fin k → Bool, (dsbsBlockDist k p hp0 hp1).fst.pmf x * (W₁ x).pmf u := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : ∀ y : Fin k → Bool, ∑ v : V, (dsbsBlockDist k p hp0 hp1).pmf (x, y) * (W₁ x).pmf u * (W₂ y).pmf v =
          (dsbsBlockDist k p hp0 hp1).pmf (x, y) * (W₁ x).pmf u := fun y => by
        rw [← Finset.mul_sum, (W₂ y).sum_one, mul_one]
      simp_rw [hinner, ← Finset.sum_mul]
      rfl
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => by rw [dsbsBlockDist_fst_pmf hp0 hp1 x]
  have hUV_snd : (btBlockJoint p hp0 hp1 W₁ W₂).snd.snd = (btBlockXU W₂).snd := by
    apply probDist_ext; intro v; unfold ProbDist.snd btBlockJoint btBlockXU; dsimp only
    rw [Finset.sum_comm]
    have h1 : ∑ xy : (Fin k → Bool) × (Fin k → Bool), ∑ u : U,
        (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ xy.1).pmf u * (W₂ xy.2).pmf v =
        ∑ y : Fin k → Bool, (dsbsBlockDist k p hp0 hp1).snd.pmf y * (W₂ y).pmf v := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h2 : ∀ x : Fin k → Bool, ∑ u : U,
          (dsbsBlockDist k p hp0 hp1).pmf (x, y) * (W₁ x).pmf u * (W₂ y).pmf v =
          (dsbsBlockDist k p hp0 hp1).pmf (x, y) * (W₂ y).pmf v := by
        intro x
        have : ∀ u : U, (dsbsBlockDist k p hp0 hp1).pmf (x, y) * (W₁ x).pmf u * (W₂ y).pmf v =
            ((dsbsBlockDist k p hp0 hp1).pmf (x, y) * (W₂ y).pmf v) * (W₁ x).pmf u := fun u => by ring
        simp_rw [this, ← Finset.mul_sum, (W₁ x).sum_one, mul_one]
      simp_rw [h2, ← Finset.sum_mul]; rfl
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => by rw [dsbsBlockDist_snd_pmf hp0 hp1 y]
  have hH_J : shannonEntropy (btBlockJoint p hp0 hp1 W₁ W₂) =
      shannonEntropy (dsbsBlockDist k p hp0 hp1) +
      ∑ x : Fin k → Bool, (1 / (2 : ℝ) ^ k) * shannonEntropy (W₁ x) +
      ∑ y : Fin k → Bool, (1 / (2 : ℝ) ^ k) * shannonEntropy (W₂ y) := by
    have h := shannonEntropy_kernel (dsbsBlockDist k p hp0 hp1) (fun xy => (W₁ xy.1).prod (W₂ xy.2))
    have heq : ({ pmf := fun ab => (dsbsBlockDist k p hp0 hp1).pmf ab.1 * ((W₁ ab.1.1).prod (W₂ ab.1.2)).pmf ab.2
                  nonneg := fun ab => mul_nonneg ((dsbsBlockDist k p hp0 hp1).nonneg _) (((W₁ _).prod (W₂ _)).nonneg _)
                  sum_one := by
                    rw [Fintype.sum_prod_type]
                    have hi : ∀ xy : (Fin k → Bool) × (Fin k → Bool),
                        ∑ uv : U × V, (dsbsBlockDist k p hp0 hp1).pmf xy * ((W₁ xy.1).prod (W₂ xy.2)).pmf uv =
                        (dsbsBlockDist k p hp0 hp1).pmf xy := fun xy => by
                      rw [← Finset.mul_sum, ((W₁ xy.1).prod (W₂ xy.2)).sum_one, mul_one]
                    simp_rw [hi]; exact (dsbsBlockDist k p hp0 hp1).sum_one } :
                  ProbDist (((Fin k → Bool) × (Fin k → Bool)) × (U × V))) =
        btBlockJoint p hp0 hp1 W₁ W₂ := probDist_ext fun ⟨_, _⟩ => by
      simp [btBlockJoint, ProbDist.prod, mul_assoc]
    rw [heq] at h
    rw [h]
    simp_rw [shannonEntropy_prod, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ xy : (Fin k → Bool) × (Fin k → Bool),
        (dsbsBlockDist k p hp0 hp1).pmf xy * shannonEntropy (W₁ xy.1) =
        ∑ x : Fin k → Bool, (1 / (2 : ℝ) ^ k) * shannonEntropy (W₁ x) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      exact congrArg (· * shannonEntropy (W₁ x)) (dsbsBlockDist_fst_pmf hp0 hp1 x)
    have h2 : ∑ xy : (Fin k → Bool) × (Fin k → Bool),
        (dsbsBlockDist k p hp0 hp1).pmf xy * shannonEntropy (W₂ xy.2) =
        ∑ y : Fin k → Bool, (1 / (2 : ℝ) ^ k) * shannonEntropy (W₂ y) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      exact congrArg (· * shannonEntropy (W₂ y)) (dsbsBlockDist_snd_pmf hp0 hp1 y)
    rw [h1, h2]; ring
  have hH_XU1 : shannonEntropy (btBlockXU W₁) =
      shannonEntropy (btBlockXU W₁).fst +
      ∑ x : Fin k → Bool, (1 / (2 : ℝ) ^ k) * shannonEntropy (W₁ x) := by
    have h := shannonEntropy_kernel (btBlockXU W₁).fst W₁
    have heq : ({ pmf := fun ab => (btBlockXU W₁).fst.pmf ab.1 * (W₁ ab.1).pmf ab.2,
                  nonneg := fun ab => mul_nonneg ((btBlockXU W₁).fst.nonneg ab.1) ((W₁ ab.1).nonneg ab.2),
                  sum_one := by
                    rw [Fintype.sum_prod_type]
                    simp_rw [← Finset.mul_sum, (W₁ _).sum_one, mul_one]
                    exact (btBlockXU W₁).fst.sum_one } : ProbDist ((Fin k → Bool) × U)) =
        btBlockXU W₁ := probDist_ext fun ⟨x, w⟩ => by
      dsimp only [ProbDist.fst, btBlockXU]
      simp_rw [← Finset.mul_sum, (W₁ x).sum_one, mul_one]
    rw [heq] at h; rw [h]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfst : (btBlockXU W₁).fst.pmf x = 1 / (2 : ℝ) ^ k := by
      dsimp only [ProbDist.fst, btBlockXU]; simp_rw [← Finset.mul_sum, (W₁ x).sum_one, mul_one]
    rw [hfst]
  have hH_XU2 : shannonEntropy (btBlockXU W₂) =
      shannonEntropy (btBlockXU W₂).fst +
      ∑ x : Fin k → Bool, (1 / (2 : ℝ) ^ k) * shannonEntropy (W₂ x) := by
    have h := shannonEntropy_kernel (btBlockXU W₂).fst W₂
    have heq : ({ pmf := fun ab => (btBlockXU W₂).fst.pmf ab.1 * (W₂ ab.1).pmf ab.2,
                  nonneg := fun ab => mul_nonneg ((btBlockXU W₂).fst.nonneg ab.1) ((W₂ ab.1).nonneg ab.2),
                  sum_one := by
                    rw [Fintype.sum_prod_type]
                    simp_rw [← Finset.mul_sum, (W₂ _).sum_one, mul_one]
                    exact (btBlockXU W₂).fst.sum_one } : ProbDist ((Fin k → Bool) × V)) =
        btBlockXU W₂ := probDist_ext fun ⟨x, w⟩ => by
      dsimp only [ProbDist.fst, btBlockXU]
      simp_rw [← Finset.mul_sum, (W₂ x).sum_one, mul_one]
    rw [heq] at h; rw [h]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfst : (btBlockXU W₂).fst.pmf x = 1 / (2 : ℝ) ^ k := by
      dsimp only [ProbDist.fst, btBlockXU]; simp_rw [← Finset.mul_sum, (W₂ x).sum_one, mul_one]
    rw [hfst]
  unfold mutualInfo
  rw [hJ_fst, hUV_fst, hUV_snd, hH_J, hH_XU1, hH_XU2]
  ring

/-- `I(X^k; U) ≤ I(X^k, Y^k; U, V)` and `I(Y^k; V) ≤ I(X^k, Y^k; U, V)`. -/
lemma btBlock_ui_le_sum_rate {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V) :
    btBlockUI W₁ ≤ Real.log 2 * mutualInfo (btBlockJoint p hp0 hp1 W₁ W₂) ∧
    btBlockUI W₂ ≤ Real.log 2 * mutualInfo (btBlockJoint p hp0 hp1 W₁ W₂) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (btBlockJoint p hp0 hp1 W₁ W₂).map (Prod.map Prod.fst Prod.fst) = btBlockXU W₁ := by
    apply probDist_ext; intro ⟨x, u⟩
    dsimp only [ProbDist.map, btBlockJoint, btBlockXU]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ xy : (Fin k → Bool) × (Fin k → Bool),
        ∑ uv : U × V, (if (xy.1, uv.1) = (x, u) then
          (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ xy.1).pmf uv.1 * (W₂ xy.2).pmf uv.2 else 0) =
        if xy.1 = x then (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ x).pmf u else 0 := by
      intro xy
      rw [Fintype.sum_prod_type]
      by_cases hx : xy.1 = x
      · subst hx
        rw [Finset.sum_eq_single u (fun u' _ hne => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
        rw [← Finset.mul_sum, (W₂ xy.2).sum_one, mul_one]
      · rw [if_neg hx]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx]
    trans (∑ xy : (Fin k → Bool) × (Fin k → Bool), if xy.1 = x then (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ x).pmf u else 0)
    · exact Finset.sum_congr rfl fun xy _ => (Finset.sum_congr rfl fun uv _ => by congr 1).trans (hinner xy)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun x' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    rw [← Finset.sum_mul]
    exact congrArg (· * (W₁ x).pmf u) (dsbsBlockDist_fst_pmf hp0 hp1 x)
  have h2 : (btBlockJoint p hp0 hp1 W₁ W₂).map (Prod.map Prod.snd Prod.snd) = btBlockXU W₂ := by
    apply probDist_ext; intro ⟨y, v⟩
    dsimp only [ProbDist.map, btBlockJoint, btBlockXU]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ xy : (Fin k → Bool) × (Fin k → Bool),
        ∑ uv : U × V, (if (xy.2, uv.2) = (y, v) then
          (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ xy.1).pmf uv.1 * (W₂ xy.2).pmf uv.2 else 0) =
        if xy.2 = y then (dsbsBlockDist k p hp0 hp1).pmf xy * (W₂ y).pmf v else 0 := by
      intro xy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      by_cases hy : xy.2 = y
      · subst hy
        rw [Finset.sum_eq_single v (fun v' _ hne => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
        have : ∀ u : U, (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ xy.1).pmf u * (W₂ xy.2).pmf v =
            ((dsbsBlockDist k p hp0 hp1).pmf xy * (W₂ xy.2).pmf v) * (W₁ xy.1).pmf u := fun u => by ring
        simp_rw [this, ← Finset.mul_sum, (W₁ xy.1).sum_one, mul_one]
      · rw [if_neg hy]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy]
    trans (∑ xy : (Fin k → Bool) × (Fin k → Bool), if xy.2 = y then (dsbsBlockDist k p hp0 hp1).pmf xy * (W₂ y).pmf v else 0)
    · exact Finset.sum_congr rfl fun xy _ => (Finset.sum_congr rfl fun uv _ => by congr 1).trans (hinner xy)
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y
      (fun y' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    rw [← Finset.sum_mul]
    exact congrArg (· * (W₂ y).pmf v) (dsbsBlockDist_snd_pmf hp0 hp1 y)
  have hdp1' : mutualInfo (btBlockXU W₁) ≤ mutualInfo (btBlockJoint p hp0 hp1 W₁ W₂) := by
    rw [← h1]
    exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.mutualInfo_map_prodMap_le _ Prod.fst Prod.fst
  have hdp2' : mutualInfo (btBlockXU W₂) ≤ mutualInfo (btBlockJoint p hp0 hp1 W₁ W₂) := by
    rw [← h2]
    exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.mutualInfo_map_prodMap_le _ Prod.snd Prod.snd
  exact ⟨mul_le_mul_of_nonneg_left hdp1' hlog2.le, mul_le_mul_of_nonneg_left hdp2' hlog2.le⟩

/-- Quadratic Fourier bound on `I_nats(U; V)`:
    `(ln 2) * I(U; V) ≤ 4 (1 + ρ)^{2k} S₀²` where `S₀ = (ln 2) * I(X^k, Y^k; U, V)`. -/
theorem btBlock_mi_uv_le {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V) :
    Real.log 2 * mutualInfo (btBlockJoint p hp0 (by linarith) W₁ W₂).snd ≤
      4 * (1 + rho p) ^ (2 * k) *
        (Real.log 2 * mutualInfo (btBlockJoint p hp0 (by linarith) W₁ W₂)) ^ 2 := by
  have hp1' : p ≤ 1 := by linarith
  have hρ0 : 0 ≤ rho p := by unfold rho; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set J := btBlockJoint p hp0 hp1' W₁ W₂
  set S₀ := Real.log 2 * mutualInfo J
  have hS₀_nn : 0 ≤ S₀ := mul_nonneg hlog2.le (mutualInfo_nonneg J)
  let Δ : U → V → ℝ := fun u v =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      rho p ^ S.card * fourierPostA W₁ S u * fourierPostB W₂ S v
  -- Step 1: `(ln 2) I(U; V) ≤ ∑_{u,v} P_U(u) P_V(v) Δ(u, v)²` using `(1+x) ln(1+x) ≤ x + x²`
  have hUV_fst : ∀ u : U, J.snd.fst.pmf u = btBlockPU W₁ u := by
    intro u; dsimp only [ProbDist.fst, J]
    simp_rw [btBlock_uv_pmf hp0 hp1']
    have h1 : ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * (1 + Δ u v) =
        btBlockPU W₁ u * (∑ v : V, btBlockPV W₂ v +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            rho p ^ S.card * fourierPostA W₁ S u * ∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      conv_lhs => arg 2; ext v; rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib]
      congr 1
      dsimp only [Δ]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_congr rfl fun v _ => by ring
    change (∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * (1 + Δ u v)) = _
    rw [h1, sum_btBlockPV]
    have h0 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        rho p ^ S.card * fourierPostA W₁ S u * ∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v = 0 :=
      Finset.sum_eq_zero fun S hS => by
        rw [fourierPostB_zero_mean W₂ (Finset.mem_erase.mp hS).1, mul_zero]
    rw [h0, add_zero, mul_one]
  have hUV_snd : ∀ v : V, J.snd.snd.pmf v = btBlockPV W₂ v := by
    intro v
    change (∑ u : U, (btBlockJoint p hp0 hp1' W₁ W₂).snd.pmf (u, v)) = _
    simp_rw [btBlock_uv_pmf hp0 hp1']
    have h1 : ∑ u : U, btBlockPU W₁ u * btBlockPV W₂ v * (1 + Δ u v) =
        btBlockPV W₂ v * (∑ u : U, btBlockPU W₁ u +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            rho p ^ S.card * fourierPostB W₂ S v * ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      conv_lhs => arg 2; ext u; rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => by ring
      · dsimp only [Δ]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        refine Finset.sum_congr rfl fun u _ => by ring
    change (∑ u : U, btBlockPU W₁ u * btBlockPV W₂ v * (1 + Δ u v)) = _
    rw [h1, sum_btBlockPU]
    have h0 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        rho p ^ S.card * fourierPostB W₂ S v * ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u = 0 :=
      Finset.sum_eq_zero fun S hS => by
        rw [fourierPostA_zero_mean W₁ (Finset.mem_erase.mp hS).1, mul_zero]
    rw [h0, add_zero, mul_one]
  have hE_Δ : ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v = 0 := by
    dsimp only [Δ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ v : V, ∑ u : U, ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        btBlockPU W₁ u * btBlockPV W₂ v * (rho p ^ S.card * fourierPostA W₁ S u * fourierPostB W₂ S v) = 0 := by
      intro v; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hfac : ∀ u : U,
          btBlockPU W₁ u * btBlockPV W₂ v * (rho p ^ S.card * fourierPostA W₁ S u * fourierPostB W₂ S v) =
          (btBlockPV W₂ v * rho p ^ S.card * fourierPostB W₂ S v) * (btBlockPU W₁ u * fourierPostA W₁ S u) :=
        fun u => by ring
      simp_rw [hfac, ← Finset.mul_sum, fourierPostA_zero_mean W₁ (Finset.mem_erase.mp hS).1, mul_zero]
    exact Finset.sum_eq_zero fun v _ => this v
  have hmi_le_l2 : Real.log 2 * mutualInfo J.snd ≤
      ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v ^ 2 := by
    rw [mutualInfo_eq_klDivergence]; unfold klDivergence
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    have hle : ∑ u : U, Real.log 2 * ∑ v : V,
        (if J.snd.pmf (u, v) ≤ 0 then 0
          else J.snd.pmf (u, v) * log2 (J.snd.pmf (u, v) / (J.snd.fst.prod J.snd.snd).pmf (u, v))) ≤
        ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * (Δ u v + Δ u v ^ 2) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      simp only [ProbDist.prod, hUV_fst, hUV_snd]
      have hpmf : J.snd.pmf (u, v) = btBlockPU W₁ u * btBlockPV W₂ v * (1 + Δ u v) :=
        btBlock_uv_pmf hp0 hp1' W₁ W₂ u v
      have hnn_pu := btBlockPU_nonneg W₁ u
      have hnn_pv := btBlockPV_nonneg W₂ v
      by_cases h0 : J.snd.pmf (u, v) ≤ 0
      · have h0eq : J.snd.pmf (u, v) = 0 := le_antisymm h0 (J.snd.nonneg (u, v))
        rw [if_pos h0, mul_zero]
        by_cases hpuv : btBlockPU W₁ u * btBlockPV W₂ v = 0
        · rw [hpuv, zero_mul]
        · have h1Δ : 1 + Δ u v = 0 := by
            rw [hpmf] at h0eq; exact (mul_eq_zero.mp h0eq).resolve_left hpuv
          have : Δ u v + Δ u v ^ 2 = 0 := by nlinarith
          rw [this, mul_zero]
      · rw [if_neg h0]
        have hpos : 0 < J.snd.pmf (u, v) := lt_of_not_ge h0
        have hpuv_pos : 0 < btBlockPU W₁ u * btBlockPV W₂ v := by
          have hnn := mul_nonneg hnn_pu hnn_pv
          refine lt_of_le_of_ne hnn (fun heq => hpos.ne' ?_)
          rw [hpmf, ← heq, zero_mul]
        have h1Δ_pos : 0 < 1 + Δ u v := by
          rw [hpmf] at hpos
          exact pos_of_mul_pos_right hpos hpuv_pos.le
        rw [hpmf]
        have hratio : btBlockPU W₁ u * btBlockPV W₂ v * (1 + Δ u v) /
            (btBlockPU W₁ u * btBlockPV W₂ v) = 1 + Δ u v :=
          mul_div_cancel_left₀ (1 + Δ u v) hpuv_pos.ne'
        rw [hratio]
        unfold log2
        have hl : Real.log 2 * (btBlockPU W₁ u * btBlockPV W₂ v * (1 + Δ u v) *
            (Real.log (1 + Δ u v) / Real.log 2)) =
            btBlockPU W₁ u * btBlockPV W₂ v * ((1 + Δ u v) * Real.log (1 + Δ u v)) := by
          field_simp [hlog2.ne']
        rw [hl]
        exact mul_le_mul_of_nonneg_left (one_add_mul_log_le_add_sq (show -1 < Δ u v by linarith)) hpuv_pos.le
    calc ∑ u : U, Real.log 2 * ∑ v : V,
            (if J.snd.pmf (u, v) ≤ 0 then 0 else J.snd.pmf (u, v) * log2 (J.snd.pmf (u, v) / (J.snd.fst.prod J.snd.snd).pmf (u, v)))
        ≤ ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * (Δ u v + Δ u v ^ 2) := hle
      _ = (∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v) +
          ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v ^ 2 := by rw [hE_Δ, zero_add]
  -- Step 2: Expand `E_⊗[Δ²]` and bound each cross-term by Cauchy–Schwarz + `fourierPostA_l2_le`!
  have hUI_le := (btBlock_ui_le_sum_rate hp0 hp1' W₁ W₂).1
  have hVI_le := (btBlock_ui_le_sum_rate hp0 hp1' W₁ W₂).2
  let 𝒮 := (Finset.univ : Finset (Finset (Fin k))).erase ∅
  have hl2_le : ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v ^ 2 ≤
      (∑ S ∈ 𝒮, rho p ^ S.card * (2 * S₀)) ^ 2 := by
    have hexp : ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v ^ 2 =
        ∑ S ∈ 𝒮, ∑ T ∈ 𝒮, rho p ^ S.card * rho p ^ T.card *
          (∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u) *
          (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v) := by
      dsimp only [Δ, 𝒮]
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      -- Swap sums cleanly
      have hinner : ∀ u v,
          ∑ x ∈ 𝒮, ∑ y ∈ 𝒮, btBlockPU W₁ u * btBlockPV W₂ v *
            (rho p ^ x.card * fourierPostA W₁ x u * fourierPostB W₂ x v *
             (rho p ^ y.card * fourierPostA W₁ y u * fourierPostB W₂ y v)) =
          ∑ x ∈ 𝒮, ∑ y ∈ 𝒮, rho p ^ x.card * rho p ^ y.card *
            (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
            (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v) := by
        intro u v; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      -- Pull `∑ u` and `∑ v` inside
      calc ∑ u : U, ∑ v : V, ∑ x ∈ 𝒮, ∑ y ∈ 𝒮,
            btBlockPU W₁ u * btBlockPV W₂ v *
              (rho p ^ x.card * fourierPostA W₁ x u * fourierPostB W₂ x v *
               (rho p ^ y.card * fourierPostA W₁ y u * fourierPostB W₂ y v))
          = ∑ u : U, ∑ v : V, ∑ x ∈ 𝒮, ∑ y ∈ 𝒮,
              rho p ^ x.card * rho p ^ y.card *
                (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
                (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hinner u v
        _ = ∑ x ∈ 𝒮, ∑ y ∈ 𝒮, ∑ u : U, ∑ v : V,
              rho p ^ x.card * rho p ^ y.card *
                (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
                (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v) := by
            calc ∑ u : U, ∑ v : V, ∑ x ∈ 𝒮, ∑ y ∈ 𝒮,
                    rho p ^ x.card * rho p ^ y.card *
                      (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
                      (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v)
                = ∑ u : U, ∑ x ∈ 𝒮, ∑ v : V, ∑ y ∈ 𝒮,
                    rho p ^ x.card * rho p ^ y.card *
                      (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
                      (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v) :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = ∑ x ∈ 𝒮, ∑ u : U, ∑ v : V, ∑ y ∈ 𝒮,
                    rho p ^ x.card * rho p ^ y.card *
                      (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
                      (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v) := Finset.sum_comm
              _ = ∑ x ∈ 𝒮, ∑ u : U, ∑ y ∈ 𝒮, ∑ v : V,
                    rho p ^ x.card * rho p ^ y.card *
                      (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
                      (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v) :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have h1 : ∀ u : U, ∑ v : V,
                rho p ^ x.card * rho p ^ y.card *
                  (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u) *
                  (btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v) =
                (rho p ^ x.card * rho p ^ y.card * (btBlockPU W₁ u * fourierPostA W₁ x u * fourierPostA W₁ y u)) *
                ∑ v : V, btBlockPV W₂ v * fourierPostB W₂ x v * fourierPostB W₂ y v := fun u => by
              rw [Finset.mul_sum]
            simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hexp, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    have hSne := (Finset.mem_erase.mp hS).1
    have hTne := (Finset.mem_erase.mp hT).1
    have hCS_A : |∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u| ≤ 2 * S₀ := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun u : U => Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ S u)
        (fun u : U => Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ T u)
      have hlhs : ∑ u : U, (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ S u) *
            (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ T u) =
          ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [show (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ S u) *
              (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ T u) =
            (Real.sqrt (btBlockPU W₁ u) * Real.sqrt (btBlockPU W₁ u)) *
              fourierPostA W₁ S u * fourierPostA W₁ T u by ring,
          Real.mul_self_sqrt (btBlockPU_nonneg W₁ u)]
      have hr1 : ∑ u : U, (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ S u) ^ 2 ≤ 2 * S₀ := by
        have : ∀ u : U, (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ S u) ^ 2 =
            btBlockPU W₁ u * fourierPostA W₁ S u ^ 2 := fun u => by
          rw [mul_pow, Real.sq_sqrt (btBlockPU_nonneg W₁ u)]
        simp_rw [this]
        exact le_trans (fourierPostA_l2_le W₁ hSne) (by linarith)
      have hr2 : ∑ u : U, (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ T u) ^ 2 ≤ 2 * S₀ := by
        have : ∀ u : U, (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ T u) ^ 2 =
            btBlockPU W₁ u * fourierPostA W₁ T u ^ 2 := fun u => by
          rw [mul_pow, Real.sq_sqrt (btBlockPU_nonneg W₁ u)]
        simp_rw [this]
        exact le_trans (fourierPostA_l2_le W₁ hTne) (by linarith)
      rw [hlhs] at h1
      have hsq_le : (∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u) ^ 2 ≤ (2 * S₀) ^ 2 :=
        le_trans h1 (by nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun u : U =>
          (Real.sqrt (btBlockPU W₁ u) * fourierPostA W₁ S u) ^ 2) (fun _ _ => sq_nonneg _)])
      nlinarith [sq_abs (∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u)]
    have hCS_B : |∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v| ≤ 2 * S₀ := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : V => Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ S v)
        (fun v : V => Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ T v)
      have hlhs : ∑ v : V, (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ S v) *
            (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ T v) =
          ∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [show (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ S v) *
              (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ T v) =
            (Real.sqrt (btBlockPV W₂ v) * Real.sqrt (btBlockPV W₂ v)) *
              fourierPostB W₂ S v * fourierPostB W₂ T v by ring,
          Real.mul_self_sqrt (btBlockPV_nonneg W₂ v)]
      have hr1 : ∑ v : V, (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ S v) ^ 2 ≤ 2 * S₀ := by
        have : ∀ v : V, (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ S v) ^ 2 =
            btBlockPV W₂ v * fourierPostB W₂ S v ^ 2 := fun v => by
          rw [mul_pow, Real.sq_sqrt (btBlockPV_nonneg W₂ v)]
        simp_rw [this]
        exact le_trans (fourierPostA_l2_le W₂ hSne) (by linarith)
      have hr2 : ∑ v : V, (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ T v) ^ 2 ≤ 2 * S₀ := by
        have : ∀ v : V, (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ T v) ^ 2 =
            btBlockPV W₂ v * fourierPostB W₂ T v ^ 2 := fun v => by
          rw [mul_pow, Real.sq_sqrt (btBlockPV_nonneg W₂ v)]
        simp_rw [this]
        exact le_trans (fourierPostA_l2_le W₂ hTne) (by linarith)
      rw [hlhs] at h1
      have hsq_le : (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v) ^ 2 ≤ (2 * S₀) ^ 2 :=
        le_trans h1 (by nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun v : V =>
          (Real.sqrt (btBlockPV W₂ v) * fourierPostB W₂ S v) ^ 2) (fun _ _ => sq_nonneg _)])
      nlinarith [sq_abs (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v)]
    have hprod_le :
        (∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u) *
        (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v) ≤ (2 * S₀) * (2 * S₀) :=
      le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul hCS_A hCS_B (abs_nonneg _) (by linarith))
    have hρ_nn : 0 ≤ rho p ^ S.card * rho p ^ T.card := by positivity
    calc rho p ^ S.card * rho p ^ T.card *
          (∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u) *
          (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v)
        = (rho p ^ S.card * rho p ^ T.card) *
          ((∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u * fourierPostA W₁ T u) *
           (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v * fourierPostB W₂ T v)) := by ring
      _ ≤ (rho p ^ S.card * rho p ^ T.card) * ((2 * S₀) * (2 * S₀)) :=
          mul_le_mul_of_nonneg_left hprod_le hρ_nn
      _ = rho p ^ S.card * (2 * S₀) * (rho p ^ T.card * (2 * S₀)) := by ring
  -- Step 3: `∑_{S ∈ 𝒮} ρ^{|S|} ≤ (1 + ρ)^k`
  have hsum_rho : ∑ S ∈ 𝒮, rho p ^ S.card ≤ (1 + rho p) ^ k := by
    have hfull : ∑ S : Finset (Fin k), rho p ^ S.card = (1 + rho p) ^ k := by
      have h1 : ∏ _i : Fin k, (1 + rho p) = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ _i ∈ S, rho p :=
        Finset.prod_one_add (s := (Finset.univ : Finset (Fin k))) (f := fun _ => rho p)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h1
      exact h1.symm
    rw [← hfull]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
  have hsum_bound : ∑ S ∈ 𝒮, rho p ^ S.card * (2 * S₀) ≤ (1 + rho p) ^ k * (2 * S₀) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum_rho (by linarith)
  have hsum_nn : 0 ≤ ∑ S ∈ 𝒮, rho p ^ S.card * (2 * S₀) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc Real.log 2 * mutualInfo J.snd
      ≤ ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v * Δ u v ^ 2 := hmi_le_l2
    _ ≤ (∑ S ∈ 𝒮, rho p ^ S.card * (2 * S₀)) ^ 2 := hl2_le
    _ ≤ ((1 + rho p) ^ k * (2 * S₀)) ^ 2 := by nlinarith
    _ = 4 * (1 + rho p) ^ (2 * k) * S₀ ^ 2 := by rw [mul_pow, ← pow_mul]; ring

/-! ### 5. Main `k`-Block Obstruction Inequality (Theorem 6) -/

/-- `k`-block MAP advantage `F^{(k)} = ∑_{i=1}^k (E|E[X_i|U,V]| + E|E[Y_i|U,V]|)`. -/
noncomputable def btBlockAdvantage {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V) : ℝ :=
  ∑ i : Fin k,
    (∑ u : U, ∑ v : V,
      |∑ xy : (Fin k → Bool) × (Fin k → Bool),
        (btBlockJoint p hp0 hp1 W₁ W₂).pmf (xy, (u, v)) * boolSign (xy.1 i)| +
     ∑ u : U, ∑ v : V,
      |∑ xy : (Fin k → Bool) × (Fin k → Bool),
        (btBlockJoint p hp0 hp1 W₁ W₂).pmf (xy, (u, v)) * boolSign (xy.2 i)|)

/-- **Theorem 6 (`thm:multiletter`, core single-component inequality):**
    For every `k ≥ 1` and every finite-alphabet `U - X^k - Y^k - V` channel pair,
    `F^{(k)} / k ≤ g_ρ √(2 R) + 10 k (1 + ρ)^k R` where `R = (ln 2) I(X^k, Y^k; U, V) / k`. -/
theorem multiletter_fourier_obstruction {k : ℕ} (hk : 1 ≤ k) {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V) :
    let R := Real.log 2 * mutualInfo (btBlockJoint p hp0 (by linarith) W₁ W₂) / (k : ℝ)
    btBlockAdvantage p hp0 (by linarith) W₁ W₂ / (k : ℝ) ≤
      gRho (rho p) * Real.sqrt (2 * R) + 10 * (k : ℝ) * (1 + rho p) ^ k * R := by
  have hp1' : p ≤ 1 := by linarith
  have hρ0 : 0 ≤ rho p := by unfold rho; linarith
  have hρ1 : rho p ≤ 1 := by unfold rho; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set J := btBlockJoint p hp0 hp1' W₁ W₂
  set S₀ := Real.log 2 * mutualInfo J
  set R := S₀ / (k : ℝ)
  have hS₀_nn : 0 ≤ S₀ := mul_nonneg hlog2.le (mutualInfo_nonneg J)
  have hUI_le := (btBlock_ui_le_sum_rate hp0 hp1' W₁ W₂).1
  have hVI_le := (btBlock_ui_le_sum_rate hp0 hp1' W₁ W₂).2
  -- Helper: L1 bound on a single remainder term `∑_{u,v} P_U(u) P_V(v) |a_S(u) b_T(v)| ≤ 2 S₀`
  have hrem_term : ∀ S T : Finset (Fin k), S ≠ ∅ → T ≠ ∅ →
      ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
        |fourierPostA W₁ S u * fourierPostB W₂ T v| ≤ 2 * S₀ := by
    intro S T hS hT
    have hfac : ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
          |fourierPostA W₁ S u * fourierPostB W₂ T v| =
        (∑ u : U, btBlockPU W₁ u * |fourierPostA W₁ S u|) *
        (∑ v : V, btBlockPV W₂ v * |fourierPostB W₂ T v|) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [abs_mul]; ring
    rw [hfac]
    have hA : ∑ u : U, btBlockPU W₁ u * |fourierPostA W₁ S u| ≤ Real.sqrt (2 * S₀) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun u : U => Real.sqrt (btBlockPU W₁ u))
        (fun u : U => Real.sqrt (btBlockPU W₁ u) * |fourierPostA W₁ S u|)
      have hlhs : ∑ u : U, Real.sqrt (btBlockPU W₁ u) *
            (Real.sqrt (btBlockPU W₁ u) * |fourierPostA W₁ S u|) =
          ∑ u : U, btBlockPU W₁ u * |fourierPostA W₁ S u| := by
        refine Finset.sum_congr rfl fun u _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (btBlockPU_nonneg W₁ u)]
      have hr1 : ∑ u : U, Real.sqrt (btBlockPU W₁ u) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (btBlockPU_nonneg W₁ _)]; exact sum_btBlockPU W₁
      have hr2 : ∑ u : U, (Real.sqrt (btBlockPU W₁ u) * |fourierPostA W₁ S u|) ^ 2 ≤ 2 * S₀ := by
        have : ∀ u : U, (Real.sqrt (btBlockPU W₁ u) * |fourierPostA W₁ S u|) ^ 2 =
            btBlockPU W₁ u * fourierPostA W₁ S u ^ 2 := fun u => by
          rw [mul_pow, Real.sq_sqrt (btBlockPU_nonneg W₁ u), sq_abs]
        simp_rw [this]; exact le_trans (fourierPostA_l2_le W₁ hS) (by linarith)
      rw [hlhs, hr1, one_mul] at hcs
      exact Real.le_sqrt_of_sq_le (le_trans hcs hr2)
    have hB : ∑ v : V, btBlockPV W₂ v * |fourierPostB W₂ T v| ≤ Real.sqrt (2 * S₀) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : V => Real.sqrt (btBlockPV W₂ v))
        (fun v : V => Real.sqrt (btBlockPV W₂ v) * |fourierPostB W₂ T v|)
      have hlhs : ∑ v : V, Real.sqrt (btBlockPV W₂ v) *
            (Real.sqrt (btBlockPV W₂ v) * |fourierPostB W₂ T v|) =
          ∑ v : V, btBlockPV W₂ v * |fourierPostB W₂ T v| := by
        refine Finset.sum_congr rfl fun v _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (btBlockPV_nonneg W₂ v)]
      have hr1 : ∑ v : V, Real.sqrt (btBlockPV W₂ v) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (btBlockPV_nonneg W₂ _)]; exact sum_btBlockPV W₂
      have hr2 : ∑ v : V, (Real.sqrt (btBlockPV W₂ v) * |fourierPostB W₂ T v|) ^ 2 ≤ 2 * S₀ := by
        have : ∀ v : V, (Real.sqrt (btBlockPV W₂ v) * |fourierPostB W₂ T v|) ^ 2 =
            btBlockPV W₂ v * fourierPostB W₂ T v ^ 2 := fun v => by
          rw [mul_pow, Real.sq_sqrt (btBlockPV_nonneg W₂ v), sq_abs]
        simp_rw [this]; exact le_trans (fourierPostA_l2_le W₂ hT) (by linarith)
      rw [hlhs, hr1, one_mul] at hcs
      exact Real.le_sqrt_of_sq_le (le_trans hcs hr2)
    calc (∑ u : U, btBlockPU W₁ u * |fourierPostA W₁ S u|) *
          (∑ v : V, btBlockPV W₂ v * |fourierPostB W₂ T v|)
        ≤ Real.sqrt (2 * S₀) * Real.sqrt (2 * S₀) :=
          mul_le_mul hA hB (Finset.sum_nonneg fun v _ => mul_nonneg (btBlockPV_nonneg W₂ v) (abs_nonneg _))
            (Real.sqrt_nonneg _)
      _ = 2 * S₀ := Real.mul_self_sqrt (by linarith)
  -- Coordinatewise bound using Theorem 4 (`sharp_abs_moment_ineq`)
  have hcoord : ∀ i : Fin k,
      ∑ u : U, ∑ v : V,
        |∑ xy : (Fin k → Bool) × (Fin k → Bool), J.pmf (xy, (u, v)) * boolSign (xy.1 i)| +
      ∑ u : U, ∑ v : V,
        |∑ xy : (Fin k → Bool) × (Fin k → Bool), J.pmf (xy, (u, v)) * boolSign (xy.2 i)| ≤
      gRho (rho p) * Real.sqrt (
        (∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2) +
        (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ {i} v ^ 2)) +
      4 * (1 + rho p) ^ k * S₀ := by
    intro i
    let 𝒯 := ((Finset.univ : Finset (Finset (Fin k))).erase ∅).erase {i}
    have hsum_rho_T : ∑ T ∈ 𝒯, rho p ^ T.card ≤ (1 + rho p) ^ k := by
      have hfull : ∑ T : Finset (Fin k), rho p ^ T.card = (1 + rho p) ^ k := by
        have h1 : ∏ _i : Fin k, (1 + rho p) = ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ _i ∈ T, rho p :=
          Finset.prod_one_add (s := (Finset.univ : Finset (Fin k))) (f := fun _ => rho p)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h1
        exact h1.symm
      rw [← hfull]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        fun _ _ _ => by positivity
    have hX_tri : ∑ u : U, ∑ v : V,
        |∑ xy : (Fin k → Bool) × (Fin k → Bool), J.pmf (xy, (u, v)) * boolSign (xy.1 i)| ≤
        ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
          |fourierPostA W₁ {i} u + rho p * fourierPostB W₂ {i} v| +
        2 * (1 + rho p) ^ k * S₀ := by
      have h1 : ∀ u v,
          |∑ xy : (Fin k → Bool) × (Fin k → Bool), J.pmf (xy, (u, v)) * boolSign (xy.1 i)| ≤
          btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ {i} u + rho p * fourierPostB W₂ {i} v| +
          ∑ T ∈ 𝒯, rho p ^ T.card * (btBlockPU W₁ u * btBlockPV W₂ v *
            |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|) := by
        intro u v
        rw [btBlock_cond_mean_X_num hp0 hp1' W₁ W₂ i u v, abs_mul,
            abs_of_nonneg (mul_nonneg (btBlockPU_nonneg W₁ u) (btBlockPV_nonneg W₂ v))]
        refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _)
          (mul_nonneg (btBlockPU_nonneg W₁ u) (btBlockPV_nonneg W₂ v))) ?_
        rw [mul_add]
        refine add_le_add le_rfl ?_
        calc btBlockPU W₁ u * btBlockPV W₂ v *
              |∑ T ∈ 𝒯, rho p ^ T.card * fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|
            ≤ btBlockPU W₁ u * btBlockPV W₂ v *
              ∑ T ∈ 𝒯, |rho p ^ T.card * fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (mul_nonneg (btBlockPU_nonneg W₁ u) (btBlockPV_nonneg W₂ v))
          _ = ∑ T ∈ 𝒯, rho p ^ T.card * (btBlockPU W₁ u * btBlockPV W₂ v *
                |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [show rho p ^ T.card * fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v =
                  rho p ^ T.card * (fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v) by ring,
                abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]; ring
      have h2 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 u v
      simp_rw [Finset.sum_add_distrib] at h2
      refine le_trans h2 (add_le_add le_rfl ?_)
      have hswap : ∑ u : U, ∑ v : V, ∑ T ∈ 𝒯, rho p ^ T.card *
            (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|) =
          ∑ T ∈ 𝒯, rho p ^ T.card *
            ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
              |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v| := by
        calc ∑ u : U, ∑ v : V, ∑ T ∈ 𝒯, rho p ^ T.card *
                (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|)
            = ∑ u : U, ∑ T ∈ 𝒯, ∑ v : V, rho p ^ T.card *
                (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ T ∈ 𝒯, ∑ u : U, ∑ v : V, rho p ^ T.card *
                (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun T _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      rw [hswap]
      calc ∑ T ∈ 𝒯, rho p ^ T.card *
            ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
              |fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v|
          ≤ ∑ T ∈ 𝒯, rho p ^ T.card * (2 * S₀) := by
            refine Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _)
            have hT_ne_i : T ≠ {i} := (Finset.mem_erase.mp hT).1
            have hT_ne_0 : T ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
            have hsd_ne : symmDiff T {i} ≠ ∅ := fun heq => hT_ne_i (symmDiff_eq_bot.mp heq)
            exact hrem_term (symmDiff T {i}) T hsd_ne hT_ne_0
        _ = (∑ T ∈ 𝒯, rho p ^ T.card) * (2 * S₀) := by rw [← Finset.sum_mul]
        _ ≤ (1 + rho p) ^ k * (2 * S₀) := mul_le_mul_of_nonneg_right hsum_rho_T (by linarith)
        _ = 2 * (1 + rho p) ^ k * S₀ := by ring
    have hY_tri : ∑ u : U, ∑ v : V,
        |∑ xy : (Fin k → Bool) × (Fin k → Bool), J.pmf (xy, (u, v)) * boolSign (xy.2 i)| ≤
        ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
          |rho p * fourierPostA W₁ {i} u + fourierPostB W₂ {i} v| +
        2 * (1 + rho p) ^ k * S₀ := by
      have h1 : ∀ u v,
          |∑ xy : (Fin k → Bool) × (Fin k → Bool), J.pmf (xy, (u, v)) * boolSign (xy.2 i)| ≤
          btBlockPU W₁ u * btBlockPV W₂ v * |rho p * fourierPostA W₁ {i} u + fourierPostB W₂ {i} v| +
          ∑ T ∈ 𝒯, rho p ^ T.card * (btBlockPU W₁ u * btBlockPV W₂ v *
            |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|) := by
        intro u v
        rw [btBlock_cond_mean_Y_num hp0 hp1' W₁ W₂ i u v, abs_mul,
            abs_of_nonneg (mul_nonneg (btBlockPU_nonneg W₁ u) (btBlockPV_nonneg W₂ v))]
        refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _)
          (mul_nonneg (btBlockPU_nonneg W₁ u) (btBlockPV_nonneg W₂ v))) ?_
        rw [mul_add]
        refine add_le_add le_rfl ?_
        calc btBlockPU W₁ u * btBlockPV W₂ v *
              |∑ T ∈ 𝒯, rho p ^ T.card * fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|
            ≤ btBlockPU W₁ u * btBlockPV W₂ v *
              ∑ T ∈ 𝒯, |rho p ^ T.card * fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (mul_nonneg (btBlockPU_nonneg W₁ u) (btBlockPV_nonneg W₂ v))
          _ = ∑ T ∈ 𝒯, rho p ^ T.card * (btBlockPU W₁ u * btBlockPV W₂ v *
                |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [show rho p ^ T.card * fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v =
                  rho p ^ T.card * (fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v) by ring,
                abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]; ring
      have h2 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 u v
      simp_rw [Finset.sum_add_distrib] at h2
      refine le_trans h2 (add_le_add le_rfl ?_)
      have hswap : ∑ u : U, ∑ v : V, ∑ T ∈ 𝒯, rho p ^ T.card *
            (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|) =
          ∑ T ∈ 𝒯, rho p ^ T.card *
            ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
              |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v| := by
        calc ∑ u : U, ∑ v : V, ∑ T ∈ 𝒯, rho p ^ T.card *
                (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|)
            = ∑ u : U, ∑ T ∈ 𝒯, ∑ v : V, rho p ^ T.card *
                (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ T ∈ 𝒯, ∑ u : U, ∑ v : V, rho p ^ T.card *
                (btBlockPU W₁ u * btBlockPV W₂ v * |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun T _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      rw [hswap]
      calc ∑ T ∈ 𝒯, rho p ^ T.card *
            ∑ u : U, ∑ v : V, btBlockPU W₁ u * btBlockPV W₂ v *
              |fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v|
          ≤ ∑ T ∈ 𝒯, rho p ^ T.card * (2 * S₀) := by
            refine Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _)
            have hT_ne_i : T ≠ {i} := (Finset.mem_erase.mp hT).1
            have hT_ne_0 : T ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
            have hsd_ne : symmDiff T {i} ≠ ∅ := fun heq => hT_ne_i (symmDiff_eq_bot.mp heq)
            exact hrem_term T (symmDiff T {i}) hT_ne_0 hsd_ne
        _ = (∑ T ∈ 𝒯, rho p ^ T.card) * (2 * S₀) := by rw [← Finset.sum_mul]
        _ ≤ (1 + rho p) ^ k * (2 * S₀) := mul_le_mul_of_nonneg_right hsum_rho_T (by linarith)
        _ = 2 * (1 + rho p) ^ k * S₀ := by ring
    -- Apply Theorem 4 (`sharp_abs_moment_ineq`) to `(a_{i}, b_{i})` under `(P_U, P_V)`!
    let PU : ProbDist U := ⟨btBlockPU W₁, btBlockPU_nonneg W₁, sum_btBlockPU W₁⟩
    let PV : ProbDist V := ⟨btBlockPV W₂, btBlockPV_nonneg W₂, sum_btBlockPV W₂⟩
    have hmom := (sharp_abs_moment_ineq PU PV
      (fourierPostA W₁ {i}) (fourierPostB W₂ {i})
      (fourierPostA_zero_mean W₁ (Finset.singleton_ne_empty i))
      (fourierPostB_zero_mean W₂ (Finset.singleton_ne_empty i)) hρ0 hρ1).1
    dsimp only [PU, PV] at hmom
    simp_rw [mul_add, Finset.sum_add_distrib] at hmom
    linarith
  -- Sum over `i : Fin k` and apply Cauchy–Schwarz
  have hsum_adv : btBlockAdvantage p hp0 hp1' W₁ W₂ ≤
      gRho (rho p) * Real.sqrt (2 * (k : ℝ) * (btBlockUI W₁ + btBlockUI W₂)) +
      4 * (k : ℝ) * (1 + rho p) ^ k * S₀ := by
    unfold btBlockAdvantage
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    conv_rhs at h1 =>
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    refine le_trans h1 (add_le_add ?_ (by linarith))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ => (1 : ℝ))
      (fun i => Real.sqrt ((∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2) +
        (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ {i} v ^ 2)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq_sum : ∑ i : Fin k,
        (Real.sqrt ((∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2) +
          (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ {i} v ^ 2))) ^ 2 ≤
        2 * (btBlockUI W₁ + btBlockUI W₂) := by
      have hnn : ∀ i : Fin k, 0 ≤ (∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2) +
          (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ {i} v ^ 2) := fun i =>
        add_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (btBlockPU_nonneg W₁ u) (sq_nonneg _))
          (Finset.sum_nonneg fun v _ => mul_nonneg (btBlockPV_nonneg W₂ v) (sq_nonneg _))
      simp_rw [fun i => Real.sq_sqrt (hnn i), Finset.sum_add_distrib]
      have hW2 : ∑ i : Fin k, ∑ v : V, btBlockPV W₂ v * fourierPostB W₂ {i} v ^ 2 ≤
          2 * btBlockUI W₂ := sum_singleton_fourierPostA_l2_le W₂
      linarith [sum_singleton_fourierPostA_l2_le W₁, hW2]
    have hsqrt_le : ∑ i : Fin k,
        Real.sqrt ((∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2) +
          (∑ v : V, btBlockPV W₂ v * fourierPostB W₂ {i} v ^ 2)) ≤
        Real.sqrt (2 * (k : ℝ) * (btBlockUI W₁ + btBlockUI W₂)) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (∑ i : Fin k, Real.sqrt _) ^ 2
          ≤ (k : ℝ) * ∑ i : Fin k, (Real.sqrt _) ^ 2 := hcs
        _ ≤ (k : ℝ) * (2 * (btBlockUI W₁ + btBlockUI W₂)) :=
            mul_le_mul_of_nonneg_left hsq_sum hk_pos.le
        _ = 2 * (k : ℝ) * (btBlockUI W₁ + btBlockUI W₂) := by ring
    exact mul_le_mul_of_nonneg_left hsqrt_le (by unfold gRho; positivity)
  -- Plug in `u_I + v_I = S₀ + I_nats(U; V) ≤ S₀ + 4 (1 + ρ)^{2k} S₀²`
  have hUV_eq : btBlockUI W₁ + btBlockUI W₂ = S₀ + Real.log 2 * mutualInfo J.snd := by
    unfold btBlockUI
    have h := btBlock_sum_rate_eq hp0 hp1' W₁ W₂
    dsimp only [S₀, J]
    linarith [congrArg (Real.log 2 * ·) h]
  have hUV_le : btBlockUI W₁ + btBlockUI W₂ ≤ S₀ + 4 * (1 + rho p) ^ (2 * k) * S₀ ^ 2 := by
    rw [hUV_eq]; linarith [btBlock_mi_uv_le hp0 hp1 W₁ W₂]
  have hsqrt_split :
      Real.sqrt (2 * (k : ℝ) * (btBlockUI W₁ + btBlockUI W₂)) ≤
      Real.sqrt (2 * (k : ℝ) * S₀) + Real.sqrt (8 * (k : ℝ)) * (1 + rho p) ^ k * S₀ := by
    have h1 : Real.sqrt (2 * (k : ℝ) * (btBlockUI W₁ + btBlockUI W₂)) ≤
        Real.sqrt (2 * (k : ℝ) * S₀ + 8 * (k : ℝ) * ((1 + rho p) ^ k * S₀) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hpow : ((1 + rho p) ^ k * S₀) ^ 2 = (1 + rho p) ^ (2 * k) * S₀ ^ 2 := by
        rw [mul_pow, ← pow_mul]; ring
      rw [hpow]
      nlinarith
    have h2 : Real.sqrt (2 * (k : ℝ) * S₀ + 8 * (k : ℝ) * ((1 + rho p) ^ k * S₀) ^ 2) ≤
        Real.sqrt (2 * (k : ℝ) * S₀) + Real.sqrt (8 * (k : ℝ) * ((1 + rho p) ^ k * S₀) ^ 2) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hnn1 : 0 ≤ 2 * (k : ℝ) * S₀ := by positivity
      have hnn2 : 0 ≤ 8 * (k : ℝ) * ((1 + rho p) ^ k * S₀) ^ 2 := by positivity
      nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2, Real.sqrt_nonneg (2 * (k : ℝ) * S₀),
        Real.sqrt_nonneg (8 * (k : ℝ) * ((1 + rho p) ^ k * S₀) ^ 2)]
    have h3 : Real.sqrt (8 * (k : ℝ) * ((1 + rho p) ^ k * S₀) ^ 2) =
        Real.sqrt (8 * (k : ℝ)) * (1 + rho p) ^ k * S₀ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
    linarith
  -- Bound `g_ρ √(8k) + 4k ≤ 10 k` since `g_ρ ≤ 2`, `√(8k) ≤ 3 k` (for `k ≥ 1`: `8k ≤ 9k²`)
  have hg_le_two : gRho (rho p) ≤ 2 := by
    unfold gRho
    refine max_le ?_ (by linarith)
    have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
  have hsqrt8k : Real.sqrt (8 * (k : ℝ)) ≤ 3 * (k : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hcomb : gRho (rho p) * Real.sqrt (8 * (k : ℝ)) + 4 * (k : ℝ) ≤ 10 * (k : ℝ) := by
    have hg0 : 0 ≤ gRho (rho p) := by unfold gRho; positivity
    nlinarith [Real.sqrt_nonneg (8 * (k : ℝ))]
  have hmain : btBlockAdvantage p hp0 hp1' W₁ W₂ ≤
      gRho (rho p) * Real.sqrt (2 * (k : ℝ) * S₀) + 10 * (k : ℝ) * (1 + rho p) ^ k * S₀ := by
    have hg0 : 0 ≤ gRho (rho p) := by unfold gRho; positivity
    have hterm_nn : 0 ≤ (1 + rho p) ^ k * S₀ := by positivity
    nlinarith [hsum_adv, hsqrt_split, hcomb]
  -- Divide by `k`
  rw [div_le_iff₀ hk_pos]
  have hsqrt_k : Real.sqrt (2 * R) * (k : ℝ) = Real.sqrt (2 * (k : ℝ) * S₀) := by
    conv_lhs => rw [show (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) from (Real.sqrt_sq hk_pos.le).symm]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [R]; field_simp [hk_pos.ne']
  have hR_k : R * (k : ℝ) = S₀ := div_mul_cancel₀ S₀ hk_pos.ne'
  calc btBlockAdvantage p hp0 hp1' W₁ W₂
      ≤ gRho (rho p) * Real.sqrt (2 * (k : ℝ) * S₀) + 10 * (k : ℝ) * (1 + rho p) ^ k * S₀ := hmain
    _ = gRho (rho p) * (Real.sqrt (2 * R) * (k : ℝ)) + 10 * (k : ℝ) * (1 + rho p) ^ k * (R * (k : ℝ)) := by
        rw [hsqrt_k, hR_k]
    _ = (gRho (rho p) * Real.sqrt (2 * R) + 10 * (k : ℝ) * (1 + rho p) ^ k * R) * (k : ℝ) := by ring

/-- **Theorem 6 (`thm:multiletter`, asymptotic corollary):**
    Whenever `4 ε ≤ g_ρ √(2 R) + 10 k (1 + ρ)^k R` with `R ≥ 0` and `10 k (1 + ρ)^k ε ≤ δ`,
    if `0 < δ < 4` then `R / ln 2 ≥ ((4 - δ)² / (8 κ(ρ) ln 2)) ε²` (or `R ≥ (2 / κ(ρ)) ε²`).
    In particular, along any sequence with `k (1 + ρ)^k ε → 0`, `R_bits ≥ (2 / (κ(ρ) ln 2) - o(1)) ε²`. -/
theorem multiletter_asymptotic_lower {ρ ε R c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hε : 0 ≤ ε) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hbound : 4 * ε ≤ gRho ρ * Real.sqrt (2 * R) + c * R)
    (hsmall : c * (2 / kappa ρ) * ε ≤ 2) :
    R ≥ ((4 - c * (2 / kappa ρ) * ε) ^ 2 / (8 * kappa ρ)) * ε ^ 2 := by
  have hκ_pos : 0 < kappa ρ := by unfold kappa; positivity
  by_cases hbig : R ≥ (2 / kappa ρ) * ε ^ 2
  · have hcoef : (4 - c * (2 / kappa ρ) * ε) ^ 2 / (8 * kappa ρ) ≤ 2 / kappa ρ := by
      conv_rhs => rw [show (2 : ℝ) / kappa ρ = 16 / (8 * kappa ρ) by field_simp [hκ_pos.ne']; ring]
      rw [div_le_div_iff_of_pos_right (by positivity : 0 < 8 * kappa ρ)]
      have hnonneg : 0 ≤ c * (2 / kappa ρ) * ε := by positivity
      have : (4 - c * (2 / kappa ρ) * ε) ^ 2 ≤ 16 := by nlinarith
      nlinarith
    calc R ≥ (2 / kappa ρ) * ε ^ 2 := hbig
      _ ≥ ((4 - c * (2 / kappa ρ) * ε) ^ 2 / (8 * kappa ρ)) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg ε)
  · push Not at hbig
    have hcr : c * R ≤ c * (2 / kappa ρ) * ε * ε := by
      have : c * R ≤ c * ((2 / kappa ρ) * ε ^ 2) := mul_le_mul_of_nonneg_left hbig.le hc
      linarith [show c * ((2 / kappa ρ) * ε ^ 2) = c * (2 / kappa ρ) * ε * ε by ring]
    have hsqrt_ge : (4 - c * (2 / kappa ρ) * ε) * ε ≤ gRho ρ * Real.sqrt (2 * R) := by
      linarith
    have hgsq : gRho ρ ^ 2 = 4 * kappa ρ := gRho_sq ρ hρ0
    have hlhs_nn : 0 ≤ (4 - c * (2 / kappa ρ) * ε) * ε := by nlinarith
    have hsq : ((4 - c * (2 / kappa ρ) * ε) * ε) ^ 2 ≤ (gRho ρ * Real.sqrt (2 * R)) ^ 2 := by
      nlinarith
    rw [mul_pow, mul_pow, hgsq, Real.sq_sqrt (by linarith)] at hsq
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 8 * kappa ρ)]
    nlinarith

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
