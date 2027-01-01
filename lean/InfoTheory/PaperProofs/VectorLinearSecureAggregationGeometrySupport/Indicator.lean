import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ThreeUsers

/-! Theorem 7(a.iii), using the finite-field independent-set construction directly
over the ambient field. Entropy is bounded by counting pairs with the same image
and by comparing the indicator to a Bernoulli distribution of parameter 1/5. -/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
open VLSAInstance InfoTheory.Bridge
open scoped BigOperators Matrix
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (a : F) (h0 : a ≠ 0) (h1 : a ≠ 1)
local notation "J" => instK3 a h0 h1

def separated (S : Finset F) (b : F) := ∀ x ∈ S, x - b ∉ S

include h0 h1 in
lemma pack : ∃ S : Finset F, Fintype.card F ≤ 5*S.card ∧ separated S a ∧ separated S (a-1) := by
  classical
  let U := (Finset.univ : Finset (Finset F)).filter fun S => separated S a ∧ separated S (a-1)
  have hn : U.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [separated]⟩⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_max_image U Finset.card hn
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨S,?_,ha,hb⟩
  let B (x : F) : Finset F := {x,x-a,x+a,x-(a-1),x+(a-1)}
  have cov : (Finset.univ : Finset F) ⊆ S.biUnion B := by
    intro x _
    by_contra hx
    have h (y : F) (hy : y ∈ S) : x ∉ B y :=
      fun hm => hx (Finset.mem_biUnion.mpr ⟨y,hy,hm⟩)
    simp [B] at h
    have nx : x ∉ S := fun hh => (h x hh).1 rfl
    have ins : insert x S ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [separated, Finset.mem_insert]
      constructor
      · rintro y (rfl|hy) (he|he)
        · exact h0 (by linear_combination -he)
        · exact (h _ he).2.2.1 (by ring)
        · exact (h _ hy).2.1 he.symm
        · exact ha y hy he
      · rintro y (rfl|hy) (he|he)
        · exact h1 (by linear_combination -he)
        · exact (h _ he).2.2.2.2 (by ring)
        · exact (h _ hy).2.2.2.1 he.symm
        · exact hb y hy he
    have := hm _ ins
    rw [Finset.card_insert_of_notMem nx] at this
    omega
  have hbnd (x : F) : (B x).card ≤ 5 := by
    unfold B
    apply (Finset.card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le ..).trans
    simp
  simpa [mul_comm] using ((Finset.card_le_card cov).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (fun x _ => hbnd x))

lemma log_two : log2 2 = 1 := by
  unfold log2; exact div_self (Real.log_pos (by norm_num)).ne'

def shift (S : Finset F) (b x : F) : F := if x ∈ S then x - b else x

lemma shift_bound (S : Finset F) (b : F) (hb : b ≠ 0) (h : separated S b) :
    H2 (ProbDist.uniform (α := F)) (shift S b) ≤
      log2 (Fintype.card F) - 2*S.card / (Fintype.card F : ℝ) := by
  let f := shift S b
  let n := Fintype.card F
  let c (y : F) := (Finset.univ.filter fun u => f u = y).card
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpmf (y : F) : ((ProbDist.uniform (α := F)).map f).pmf y = (c y : ℝ) / (n : ℝ) := by
    have he : (c y : ℝ) / (n : ℝ) = ∑ _x ∈ Finset.univ.filter (fun u => f u = y), 1 / (n : ℝ) := by
      simp [c]; ring
    rw [he, Finset.sum_filter]
    simp only [ProbDist.map, ProbDist.uniform,n]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hh : f x = y <;> simp [hh]
  have hc : ∑ y, (c y : ℝ) = (n : ℝ) := by
    have hnat : ∑ y, c y = n := by
      simpa [c,n] using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) (fun u _ => Finset.mem_univ (f u))).symm
    exact_mod_cast hnat
  have hterm (y : F) : negPLogP ((c y : ℝ) / (n : ℝ)) =
      ((c y : ℝ) * log2 n - (c y : ℝ) * log2 (c y)) / (n : ℝ) := by
    by_cases hy : c y = 0
    · simp [hy,negPLogP]
    have hcy : 0 < (c y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy
    unfold negPLogP
    rw [ite_eq_right (not_le.mpr (div_pos hcy hp)), log2_div_pos hcy hp]
    ring
  let T := S.image fun x => x-b
  have ht : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hpair : ∀ y ∈ T, 2 ≤ c y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hsub : ({x,x-b} : Finset F) ⊆ Finset.univ.filter fun u => f u = x-b := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl|rfl <;> simp [f,shift,hx,h _ hx]
    have hne : x ≠ x-b := fun he => hb (by linear_combination he)
    simpa [hne,c] using Finset.card_le_card hsub
  have hsum : (2:ℝ)*S.card ≤ ∑ y, (c y : ℝ) * log2 (c y) := by
    calc
      _ = ∑ _y ∈ T, (2:ℝ) := by simp [ht,mul_comm]
      _ ≤ ∑ y ∈ T, (c y : ℝ) * log2 (c y) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hcy : (2:ℝ) ≤ c y := by exact_mod_cast hpair y hy
        have hl : 1 ≤ log2 (c y) := by
          rw [← log_two]
          exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hcy)
            (Real.log_pos (by norm_num)).le
        nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by
        by_cases he : c y = 0
        · simp [he]
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
          (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero he)) (Real.log_pos (by norm_num)).le)
  change shannonEntropy ((ProbDist.uniform (α := F)).map f) ≤ _
  unfold shannonEntropy
  simp_rw [hpmf,hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hc,
    sub_div, mul_div_cancel_left₀ _ hp.ne']
  exact sub_le_sub_left (div_le_div_of_nonneg_right hsum hp.le) _


def flag (S : Finset F) (x : F) : Bool := decide (x ∈ S)

lemma flag_bounds (S : Finset F) (hn : Fintype.card F ≤ 5*S.card) :
    H2 (ProbDist.uniform (α := F)) (flag S) < 4*(S.card : ℝ)/(Fintype.card F : ℝ) ∧
    H2 (ProbDist.uniform (α := F)) (flag S) ≤ 1 := by
  let P := (ProbDist.uniform (α := F)).map (flag S)
  let Q : ProbDist Bool :=
    { pmf := fun b => if b then 1/5 else 4/5
      nonneg := by intro b; cases b <;> norm_num
      sum_one := by norm_num [Fintype.sum_bool] }
  have hq : ∀ b, 0 < Q.pmf b := by intro b; cases b <;> norm_num [Q]
  have hk := klDivergence_nonneg P Q (fun b he => absurd he (hq b).ne')
  have hp : P.pmf true = (S.card : ℝ) / (Fintype.card F : ℝ) := by
    have hsub : Finset.univ.filter (fun x => flag S x = true) = S := by ext; simp [flag]
    have he : (S.card : ℝ) / (Fintype.card F : ℝ) =
        ∑ _x ∈ Finset.univ.filter (fun u => flag S u = true), 1 / (Fintype.card F : ℝ) := by
      rw [hsub]; simp; ring
    rw [he, Finset.sum_filter]
    simp only [P, ProbDist.map, ProbDist.uniform]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hh : flag S x = true <;> simp [hh]
  have hcross : shannonEntropy P + klDivergence P Q = ∑ b, -P.pmf b * log2 (Q.pmf b) := by
    unfold shannonEntropy klDivergence
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : P.pmf b ≤ 0
    · rw [ite_eq_left hb, le_antisymm hb (P.nonneg _)]
      simp [negPLogP]
    unfold negPLogP
    rw [ite_eq_right hb, ite_eq_right hb, log2_div_pos (lt_of_not_ge hb) (hq b)]
    ring
  have h5 : log2 5 < 12/5 := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 5^5) (by norm_num : (5:ℝ)^5 < 2^12)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    unfold log2
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have h4 : log2 4 = 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log2_mul_pos (by norm_num) (by norm_num), log_two]
    norm_num
  have ht : 1/5 ≤ P.pmf true := by
    rw [hp, div_le_div_iff₀ (by norm_num) (by exact_mod_cast Fintype.card_pos (α := F))]
    have : (Fintype.card F : ℝ) ≤ 5*S.card := by exact_mod_cast hn
    linarith
  have ht' := P.sum_one
  rw [Fintype.sum_bool] at ht'
  rw [Fintype.sum_bool, show Q.pmf true = 1/5 from rfl, show Q.pmf false = 4/5 from rfl,
    log2_div_pos (by norm_num) (by norm_num), log2_div_pos (by norm_num) (by norm_num),
    h4, show log2 1 = 0 by simp [log2]] at hcross
  constructor
  · change shannonEntropy P < _
    rw [mul_div_assoc, ← hp]
    linarith [congrArg (fun x : ℝ => x * log2 5) ht']
  · simpa [log_two] using H2_le_log2_card (ProbDist.uniform (α := F)) (flag S)

lemma scalar_entropy {M K : ℕ} {I : VLSAInstance F M 1 K} (s : DetSection I 1) (k : Fin K) :
    let f : F → F := fun u => s.toFun (Matrix.of fun _ _ => u) k 0
    s.coordEntropyVec k = H2 (ProbDist.uniform (α := F)) f / log2 (Fintype.card F) := by
  intro f
  let e1 : Matrix (Fin 1) (Fin 1) F ≃ F :=
    { toFun := fun u => u 0 0
      invFun := fun x => Matrix.of fun _ _ => x
      left_inv := fun u => by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  let e2 : (Fin 1 → F) ≃ F :=
    { toFun := fun v => v 0
      invFun := fun x _ => x
      left_inv := fun v => by ext j; fin_cases j; rfl
      right_inv := fun _ => rfl }
  have hH2_eq : H2 (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) F))
      (fun u => s.toFun u k) = H2 (ProbDist.uniform (α := F)) f := by
    have h1 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) F))
      (fun u => s.toFun u k) e2
    rw [← h1]
    unfold H2
    congr 1
    have hunif : (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) F)).map e1 =
        ProbDist.uniform := by
      classical
      have hcard_mat : Fintype.card (Matrix (Fin 1) (Fin 1) F) = Fintype.card F := by
        change Fintype.card (Fin 1 → Fin 1 → F) = _
        simp
      apply probDist_ext; intro x
      simp only [ProbDist.map, ProbDist.uniform, hcard_mat]
      rw [Finset.sum_eq_single (e1.symm x)]
      · simp
      · intro u _ hne
        have : e1 u ≠ x := fun h => hne (e1.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hunif, map_comp_eq]
    congr 1
    funext u
    change s.toFun u k 0 = s.toFun (e1.symm (e1 u)) k 0
    rw [e1.symm_apply_apply]
  unfold DetSection.coordEntropyVec Hq
  rw [Nat.cast_one, div_one, hH2_eq]

lemma indicator_rates :
    ∃ r s : ℝ, ![r,r,s] ∈ (J).R_ind ∧ 2*r+s < 2 ∧ s < 2/3 := by
  obtain ⟨S,hs,ha,hb⟩ := pack a h0 h1
  let n := Fintype.card F
  let ℓ := log2 n
  have hn : 3 ≤ n := by
    have h : ({0,1,a} : Finset F).card = 3 := by
      simp [Ne.symm h0, Ne.symm h1]
    exact h ▸ Finset.card_le_univ ({0,1,a} : Finset F)
  have hℓ : 3/2 < ℓ := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2^3) (by norm_num : (2 : ℝ)^3 < 3^2)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    unfold ℓ log2
    rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_le_log (by norm_num) hn']
  have hp : 0 < ℓ := by linarith
  let r := (ℓ - 2*S.card / (n : ℝ)) / ℓ
  let s := H2 (ProbDist.uniform (α := F)) (flag S) / ℓ
  obtain ⟨hss,hss'⟩ := flag_bounds S hs
  let bit (b : Bool) : F := if b then 1 else 0
  let sec : DetSection J 1 :=
    { hL := by decide
      toFun := fun u => Matrix.of fun k _ =>
        ![-shift S (a-1) (u 0 0), shift S a (u 0 0), bit (flag S (u 0 0))] k
      ker_F := by
        intro u; ext i j
        by_cases hu : u 0 0 ∈ S <;>
          simp [instK3, Matrix.mul_apply, Fin.sum_univ_three,shift,bit,flag,hu]
      sec_G := by
        intro u; ext i j; fin_cases i; fin_cases j
        by_cases hu : u 0 0 ∈ S <;>
          simp [instK3, Matrix.mul_apply, Fin.sum_univ_three,shift,bit,flag,hu] }
  refine ⟨r,s,?_,?_,?_⟩
  · rw [prop_foundations_a_ind]
    refine ⟨sec.coordEntropyVec, subset_closure ⟨1,sec,rfl⟩, fun k => ?_⟩
    rw [scalar_entropy]
    fin_cases k
    · exact div_le_div_of_nonneg_right ((H2_map_le _ (shift S (a-1)) (fun x => -x)).trans
        (shift_bound S (a-1) (sub_ne_zero.mpr h1) hb)) hp.le
    · exact div_le_div_of_nonneg_right (shift_bound S a h0 ha) hp.le
    · exact div_le_div_of_nonneg_right (H2_map_le _ (flag S) bit) hp.le
  · unfold r s
    rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hp]
    dsimp [n]
    rw [mul_div_assoc] at hss
    rw [mul_div_assoc (2 : ℝ) (S.card : ℝ)]
    linarith
  · unfold s
    rw [div_lt_iff₀ hp]
    linarith

/-- A single indicator and one time-sharing step suffice over every field with
a generic parameter, including when that parameter belongs to the prime field. -/
theorem thm_strict :
    R_Z_star J < 2/3 ∧ R_Z_lin_star J = 2/3 ∧ (J).R_lin ⊂ (J).R_ind := by
  obtain ⟨r,s,hv,hsum,hs⟩ := indicator_rates a h0 h1
  have hex : ∃ z : ℝ, (fun _ => z) ∈ (J).R_ind ∧ z < 2/3 := by
    by_cases h : r ≤ s
    · refine ⟨s, time_share a h0 h1 hv hv 0 le_rfl (by norm_num) ?_, hs⟩
      intro i; fin_cases i <;> simp [h]
    have hd : 0 < 1/2 + r - s := by linarith
    let t := (r-s)/(1/2 + r-s)
    have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    have hm : ![(1:ℝ)/2,1/2,1] ∈ (J).R_ind := by
      refine R_lin_subset_R_ind J (P_bin_sub_R_lin J ?_)
      rw [bin_region]
      constructor
      · intro i; fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_three]
    refine ⟨(r-s/2)/(1/2+r-s), time_share a h0 h1 hm hv t ht ht' ?_, ?_⟩
    · have he : t * (1/2 + r - s) = r - s := div_mul_cancel₀ _ hd.ne'
      intro i
      apply le_of_eq
      rw [eq_div_iff hd.ne']
      fin_cases i <;> simp
      · linear_combination (1/2 - r) * he
      · linear_combination (1/2 - r) * he
      · linear_combination (1 - s) * he
    · rw [div_lt_iff₀ hd]; linarith
  obtain ⟨z,hz,hlt⟩ := hex
  have hb : BddBelow {x : ℝ | (fun _ => x) ∈ (J).R_ind} :=
    ⟨0, fun x hx => (prop_foundations_b J hx).1 0⟩
  have he : R_Z_star J < 2/3 := (csInf_le hb hz).trans_lt hlt
  have hl := (thm_linear a h0 h1).2.2
  refine ⟨he,hl,R_lin_subset_R_ind J,fun h => ?_⟩
  have hle : R_Z_lin_star J ≤ z := csInf_le
    ⟨0, fun x hx => (prop_foundations_b J (R_lin_subset_R_ind J hx)).1 0⟩ (h hz)
  linarith

theorem thm_field (hq : 3 ≤ Fintype.card F) :
    ∃ (x : F) (hx : x ≠ 0) (hy : x ≠ 1), (instK3 x hx hy).R_lin ⊂ (instK3 x hx hy).R_ind := by
  have h : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
    by_contra! hh
    have hs : (Finset.univ : Finset F) ⊆ {0,1} := by
      intro x _
      by_cases he : x = 0
      · simp [he]
      · simp [hh x he]
    have hc := Finset.card_le_card hs
    simp at hc
    omega
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,ha,hb,(thm_strict a ha hb).2.2⟩

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
