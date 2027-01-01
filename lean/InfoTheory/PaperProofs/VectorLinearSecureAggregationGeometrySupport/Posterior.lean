import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations

/-! Distributional version of the posterior-section argument in Foundations.
This form is applied separately at each atom of a countable transcript. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
open InfoTheory.Bridge
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K L : ℕ}

theorem posterior (inst : VLSAInstance Fq M N K) (hL : 0 < L)
    (PD : ProbDist (Matrix (Fin K) (Fin L) Fq))
    (hPD_kerF : ∀ d, 0 < PD.pmf d → inst.F * d = 0)
    (hPD_unifG : PD.map (fun d => inst.G * d) = ProbDist.uniform) :
    ∃ h ∈ closure inst.H_set, ∀ k,h k * (L:ℝ) * log2 (Fintype.card Fq) ≤ H2 PD (fun d => d k) := by
    classical
    -- Now build the random section distribution `PS` on `S_space := Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq`
    -- by sampling `f(u)` independently from `PD | (G * D = u)`!
    let mu : Matrix (Fin N) (Fin L) Fq → ProbDist (Matrix (Fin K) (Fin L) Fq) := fun u =>
      { pmf := fun d => if inst.G * d = u then PD.pmf d * (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) else 0
        nonneg := fun d => by split_ifs <;> [exact mul_nonneg (PD.nonneg d) (Nat.cast_nonneg _); exact le_rfl]
        sum_one := by
          have hu := congrArg (fun Q : ProbDist _ => Q.pmf u) hPD_unifG
          simp only [ProbDist.map, ProbDist.uniform] at hu
          have hcard_ne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          trans (∑ d : Matrix (Fin K) (Fin L) Fq, if inst.G * d = u then PD.pmf d else 0) *
              (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ)
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
          · have hu' : (∑ d : Matrix (Fin K) (Fin L) Fq, if inst.G * d = u then PD.pmf d else 0) =
                1 / (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) := by
              rw [← hu]; exact Finset.sum_congr rfl fun d _ => by by_cases h : inst.G * d = u <;> simp [h]
            rw [hu']; field_simp [hcard_ne] }
    let PS : ProbDist (Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq) :=
      { pmf := fun f => ∏ u : Matrix (Fin N) (Fin L) Fq, (mu u).pmf (f u)
        nonneg := fun f => Finset.prod_nonneg fun u _ => (mu u).nonneg (f u)
        sum_one := by
          rw [← Fintype.prod_sum (fun u d => (mu u).pmf d)]
          exact Finset.prod_eq_one fun u _ => (mu u).sum_one }
    -- Every `f` with `PS.pmf f > 0` defines a `DetSection inst L`!
    have hPS_sec : ∀ f, 0 < PS.pmf f → (∀ u, inst.F * f u = 0) ∧ (∀ u, inst.G * f u = u) := by
      intro f hf
      have hall : ∀ u, 0 < (mu u).pmf (f u) := fun u => by
        by_contra hle; push Not at hle
        have h0 : (mu u).pmf (f u) = 0 := le_antisymm hle ((mu u).nonneg _)
        have hp0 : PS.pmf f = 0 := Finset.prod_eq_zero (Finset.mem_univ u) h0
        linarith
      constructor
      · intro u
        have hu := hall u
        simp only [mu] at hu
        by_cases hG : inst.G * f u = u
        · rw [if_pos hG] at hu
          have hPD_pos : 0 < PD.pmf (f u) := by
            by_contra hle; push Not at hle
            have h0 : PD.pmf (f u) = 0 := le_antisymm hle (PD.nonneg _)
            rw [h0, zero_mul] at hu; linarith
          exact hPD_kerF (f u) hPD_pos
        · rw [if_neg hG] at hu; linarith
      · intro u
        have hu := hall u
        simp only [mu] at hu
        by_contra hG
        rw [if_neg hG] at hu; linarith
    -- Define `h_x := ∑ f, PS.pmf f • h(f)` (convex combination of `H_set` vectors, hence in `closure H_set`!)
    let hvec : (Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq) → (Fin K → ℝ) := fun f k =>
      Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => f u k) / (L : ℝ)
    let h_x : Fin K → ℝ := ∑ f : Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq, PS.pmf f • hvec f
    have hh_x_mem : h_x ∈ closure inst.H_set := by
      have hconv := closure_H_set_convex inst
      have hsub : ∀ f ∈ (Finset.univ.filter fun f => 0 < PS.pmf f), hvec f ∈ closure inst.H_set := by
        intro f hf
        have hf_pos : 0 < PS.pmf f := (Finset.mem_filter.mp hf).2
        have ⟨hF, hG⟩ := hPS_sec f hf_pos
        let sf : DetSection inst L := { hL := hL, toFun := f, ker_F := hF, sec_G := hG }
        exact subset_closure ⟨L, sf, rfl⟩
      have hsum1 : ∑ f ∈ (Finset.univ.filter fun f => 0 < PS.pmf f), PS.pmf f = 1 := by
        rw [← PS.sum_one]
        refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hf
        exact le_antisymm hf (PS.nonneg f)
      have heq_sum : h_x = ∑ f ∈ (Finset.univ.filter fun f => 0 < PS.pmf f), PS.pmf f • hvec f := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hf
        rw [le_antisymm hf (PS.nonneg f), zero_smul]
      rw [heq_sum]
      exact hconv.sum_mem (fun f _ => PS.nonneg f) hsum1 hsub
    refine ⟨h_x, hh_x_mem, fun k => ?_⟩
    -- Under `(U, f) ~ Unif × PS`, `H2Cond(f(U)_k | f) = ∑ f, PS(f) * H2(f(U)_k) = h_x k * L * log2 q`
    -- and `H2(f(U)_k) = H2(PD_k) = shannonEntropy (W_k | X = x)`!
    let Q_Uf := (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).prod PS
    -- Marginal of `f(U)` under `Q_Uf` is `PD`!
    have hmarg_PD : Q_Uf.map (fun uf => uf.2 uf.1) = PD := by
      apply probDist_ext; intro d
      simp only [Q_Uf, ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
      -- For fixed `u`, `∑ f, (if f u = d then PS.pmf f else 0) = (mu u).pmf d`!
      have hmarg_u : ∀ u : Matrix (Fin N) (Fin L) Fq,
          ∑ f : Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq,
            (if f u = d then PS.pmf f else 0) = (mu u).pmf d := by
        intro u
        -- Factor out coordinate `u` using `Fintype.prod_sum` on `{u' // u' ≠ u}`!
        have h1 : ∀ f, (if f u = d then PS.pmf f else 0) =
            ∏ u' : Matrix (Fin N) (Fin L) Fq, (if u' = u then (if f u' = d then (mu u').pmf (f u') else 0) else (mu u').pmf (f u')) := by
          intro f
          by_cases hfu : f u = d
          · rw [if_pos hfu]; refine Finset.prod_congr rfl fun u' _ => ?_
            by_cases hu' : u' = u
            · subst hu'; simp [hfu]
            · simp [hu']
          · rw [if_neg hfu]; symm
            exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hfu])
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun u' y => if u' = u then (if y = d then (mu u').pmf y else 0) else (mu u').pmf y)]
        rw [Finset.prod_eq_single u]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single d]
          · simp
          · intro y _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; simp only [hne, ↓reduceIte]; exact (mu u').sum_one
        · intro h; exact absurd (Finset.mem_univ _) h
      trans ∑ u : Matrix (Fin N) (Fin L) Fq,
          (1 / (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ)) * (mu u).pmf d
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← hmarg_u u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      · rw [Finset.sum_eq_single (inst.G * d)]
        · simp only [mu, ↓reduceIte]
          have hne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hne]
        · intro u _ hne; simp [mu, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have heq : H2 Q_Uf (fun uf => uf.2 uf.1 k) = H2 PD (fun d => d k) := by
      unfold H2
      rw [← hmarg_PD,map_comp_eq];rfl
    -- Meanwhile, `H2Cond Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd = ∑ f, PS.pmf f * H2 Unif (fun u => f u k)`!
    have hcond_expand : H2Cond Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd =
        ∑ f, PS.pmf f * H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => f u k) := by
      unfold H2Cond H2 shannonEntropy
      have hmarg_S : Q_Uf.map Prod.snd = PS := by
        apply probDist_ext; intro f
        simp only [Q_Uf, ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
        have hinner : (∑ _u : Matrix (Fin N) (Fin L) Fq,
            ∑ f', if f' = f then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) * PS.pmf f' else 0) =
            (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) * ((1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) * PS.pmf f) := by
          trans (∑ _u : Matrix (Fin N) (Fin L) Fq, (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) * PS.pmf f)
          · refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_eq_single f]
            · simp
            · intro f' _ hne; exact if_neg hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hinner]
        have hne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne]
      rw [hmarg_S, Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hjoint_f : ∀ v : Fin L → Fq,
          (Q_Uf.map (fun uf => (uf.2 uf.1 k, uf.2))).pmf (v, f) =
          PS.pmf f * ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v := by
        intro v
        simp only [Q_Uf, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single f]
        · by_cases hv : f u k = v <;> simp [hv, mul_comm]
        · intro f' _ hne
          have : (f' u k, f') ≠ (v, f) := fun h => hne (Prod.mk.inj h).2
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hjoint_f]
      by_cases hf0 : PS.pmf f = 0
      · simp [hf0, negPLogP]
      · have hf_pos : 0 < PS.pmf f := lt_of_le_of_ne (PS.nonneg f) (Ne.symm hf0)
        rw [Finset.mul_sum]
        have hsum1 : ∑ v : Fin L → Fq,
            ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v = 1 :=
          ProbDist.sum_one _
        have hneg_f : negPLogP (PS.pmf f) = -PS.pmf f * log2 (PS.pmf f) := by
          unfold negPLogP; exact if_neg (not_le.mpr hf_pos)
        rw [hneg_f]
        have hsplit : ∑ v : Fin L → Fq, negPLogP (PS.pmf f *
            ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v) =
            (∑ v : Fin L → Fq, PS.pmf f * negPLogP (((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v)) +
            (-PS.pmf f * log2 (PS.pmf f)) := by
          trans (∑ v : Fin L → Fq, (PS.pmf f * negPLogP (((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v) +
              (-PS.pmf f * log2 (PS.pmf f)) * ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v))
          · refine Finset.sum_congr rfl fun v _ => ?_
            set qv := ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v
            by_cases hq0 : qv ≤ 0
            · have hqeq : qv = 0 := le_antisymm hq0 (ProbDist.nonneg _ v)
              simp [hqeq, negPLogP]
            · have hq_pos : 0 < qv := lt_of_not_ge hq0
              unfold negPLogP
              rw [if_neg (not_le.mpr (mul_pos hf_pos hq_pos)), if_neg hq0]
              have hlog : log2 (PS.pmf f * qv) = log2 (PS.pmf f) + log2 qv := by
                unfold log2; rw [Real.log_mul (ne_of_gt hf_pos) (ne_of_gt hq_pos)]; ring
              rw [hlog]; ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, mul_one]
        rw [hsplit]; ring
    -- Since `H2Cond ≤ H2` (by `H2_pair_le_add`), we get `h_x k * L * log2 q ≤ H2(W_k | X = x)`!
    have hcond_le : H2Cond Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd ≤ H2 Q_Uf (fun uf => uf.2 uf.1 k) := by
      have hpair := H2_pair_le_add Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd
      unfold H2Cond; linarith
    have hEq_hx : h_x k * (L : ℝ) * log2 (Fintype.card Fq) =
        ∑ f, PS.pmf f * H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => f u k) := by
      simp only [h_x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold hvec Hq
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
      have hlog_ne : log2 (Fintype.card Fq : ℝ) ≠ 0 := ne_of_gt (log2_pos_of_two_le Fintype.one_lt_card)
      field_simp [hL_ne, hlog_ne]
    linarith
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
