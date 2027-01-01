import Mathlib.Algebra.BigOperators.Fin
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.ReadLaw
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.Interpolation

/-! Uniform reads from an arbitrary spanning family, including repeated and zero columns.
The sole rank hypothesis is that no proper subspace contains every column. -/
noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}
local notation "Space" => Submodule F (Fin k → F)
local notation "Line" => ProjLine F k
local notation "Cols" => Fin n → Fin k → F

def fullFamily (G : Cols) : Prop := ∀ V : Space, V ≠ ⊤ → ∃ j, G j ∉ V

def familyProb (G : Cols) (V : Space) :=
  ∑ j : Fin n with G j ∈ V, 1 / (n : ℝ)

def lineMass (G : Cols) (L : Line) :=
  ∑ j : Fin n with Submodule.span F {G j} = L.1, 1 / (n : ℝ)

def keepRate (G : Cols) := 1 - familyProb G ⊥

omit [Fintype F] [DecidableEq F] in
lemma family_top (G : Cols) (hn : 0 < n) : familyProb G ⊤ = 1 := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  simp [familyProb, h0]

omit [Fintype F] [DecidableEq F] in
lemma family_lt (G : Cols) (hG : fullFamily G) (hn : 0 < n) (V : Space) (hV : V ≠ ⊤) :
    familyProb G V < 1 := by
  rw [← family_top G hn]
  obtain ⟨j,hj⟩ := hG V hV
  apply sum_lt_sum_of_subset (fun a ha => mem_filter.mpr ⟨mem_univ _, Submodule.mem_top⟩)
    (i := j) (by simp) (by simp [hj]) (by positivity)
  intros; positivity

omit [Fintype F] [DecidableEq F] in
lemma keepRate_pos (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) :
    0 < keepRate G := by
  apply sub_pos.mpr (family_lt G hG hn ⊥ _)
  intro h
  have he := congrArg (fun U : Space => Module.finrank F U) h
  simp at he; omega

lemma lineMass_cumulative (G : Cols) (V : Space) :
    ∑ L : Line with L.1 ≤ V, lineMass G L = familyProb G V - familyProb G ⊥ := by
  unfold lineMass familyProb
  have he : ∀ L : Line, (∑ j : Fin n with Submodule.span F {G j} = L.1, 1 / (n : ℝ)) =
      ∑ j : Fin n, if Submodule.span F {G j} = L.1 then 1 / (n : ℝ) else 0 :=
    fun L => sum_filter _ _
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : G j = 0
  · have hh : ∀ L : Line, Submodule.span F {G j} ≠ L.1 := by
      intro L e
      have he := L.2
      have hb : L.1 = ⊥ := by rw [← e, h]; simp
      rw [hb, finrank_bot] at he
      omega
    simp only [ite_eq_right (hh _)]
    simp [h]
  let J : Line := ⟨Submodule.span F {G j}, finrank_span_singleton h⟩
  have e : ∀ L : Line, Submodule.span F {G j} = L.1 ↔ L = J := fun L =>
    ⟨fun e => Subtype.ext e.symm, fun e => by rw [e]⟩
  have hm : J.1 ≤ V ↔ G j ∈ V := Submodule.span_singleton_le_iff_mem _ _
  simp_rw [e]
  rw [sum_eq_single J]
  · simp [hm, h]
  · intro L _ he; simp [he]
  · simp

def inducedLaw (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) : ProjDist F k where
  prob L := lineMass G L / keepRate G
  nonneg L := div_nonneg (sum_nonneg fun _ _ => by positivity) (keepRate_pos G hG hn hk).le
  sum_one := by
    have he := lineMass_cumulative G ⊤
    rw [← sum_div]
    simp only [le_top, filter_true, family_top G hn] at he
    rw [he]
    exact div_self (keepRate_pos G hG hn hk).ne'
  fullRank V hV := by
    rw [← sum_div, lineMass_cumulative, div_lt_one (keepRate_pos G hG hn hk)]
    unfold keepRate; linarith [family_lt G hG hn V hV]

def sampledSpan (G : Cols) {m : ℕ} (w : Fin m → Fin n) : Space :=
  ⨆ j, Submodule.span F {G (w j)}

def sampleState (G : Cols) (V : Space) (m : ℕ) :=
  ∑ w : Fin m → Fin n with sampledSpan G w = V, (1 / (n : ℝ)) ^ m

omit [DecidableEq F] in
lemma sample_cumulative (G : Cols) (V : Space) (m : ℕ) :
    ∑ U with U ≤ V, sampleState G U m = familyProb G V ^ m := by
  unfold sampleState familyProb
  rw [sum_fiberwise_eq_sum_filter, sum_pow']
  simp only [prod_const, card_fin]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp [Fintype.mem_piFinset, sampledSpan, iSup_le_iff, Submodule.span_singleton_le_iff_mem]

theorem family_occupation (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k)
    (V : Space) (hV : V ≠ ⊤) :
    HasSum (sampleState G V) (occTime (inducedLaw G hG hn hk) V / keepRate G) := by
  let P := inducedLaw G hG hn hk
  let s := univ.filter (fun U : Space => U ≤ V)
  have hm : V ∈ s := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have hr := keepRate_pos G hG hn hk
  have he : 1 - subProb P V = (1 - familyProb G V) / keepRate G := by
    change 1 - ∑ L : Line with L.1 ≤ V, lineMass G L / keepRate G = _
    rw [← sum_div, lineMass_cumulative]
    field_simp
    unfold keepRate
    ring
  have ha : HasSum (fun m => ∑ U ∈ s, sampleState G U m)
      (∑ U ∈ s, occTime P U / keepRate G) := by
    simp only [s, sample_cumulative, ← sum_div, sum_occTime_le_eq_inv P hV, he]
    rw [inv_div, div_right_comm, div_self hr.ne', one_div]
    exact hasSum_geometric_of_lt_one (sum_nonneg fun _ _ => by positivity) (family_lt G hG hn V hV)
  have hb : HasSum (fun m => ∑ U ∈ s.erase V, sampleState G U m)
      (∑ U ∈ s.erase V, occTime P U / keepRate G) := by
    apply hasSum_sum (f := sampleState G) (a := fun U => occTime P U / keepRate G)
    intro U hU
    have h := mem_erase.mp hU
    have hle := (mem_filter.mp h.2).2
    exact family_occupation G hG hn hk U (fun e => hV (top_unique (e ▸ hle)))
  simpa only [sum_erase_eq_sub hm, sub_sub_cancel] using ha.sub hb
termination_by Module.finrank F V
decreasing_by
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle h.1)

def familyMean (G : Cols) (i : Fin k) : ℝ :=
  ∑' m : ℕ, ∑ w : Fin m → Fin n with stdBasisVec F i ∉ sampledSpan G w, (1 / (n : ℝ)) ^ m

theorem familyMean_eq (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) (i : Fin k) :
    familyMean G i = expTau (inducedLaw G hG hn hk) i / keepRate G := by
  have h := hasSum_sum (s := univ.filter (fun V : Space => stdBasisVec F i ∉ V))
    (f := sampleState G) (a := fun U => occTime (inducedLaw G hG hn hk) U / keepRate G)
    (fun U hU => family_occupation G hG hn hk U (fun e => (mem_filter.mp hU).2 (e.symm ▸ Submodule.mem_top)))
  simpa only [familyMean, expTau, sampleState, sum_fiberwise_eq_sum_filter, mem_filter,
    mem_univ, true_and, ← sum_div] using h.tsum_eq

def familyAvg (G : Cols) : ℝ := (1 / (k : ℝ)) * ∑ i, familyMean G i

theorem familyAvg_eq (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) :
    familyAvg G = Tavg (inducedLaw G hG hn hk) / keepRate G := by
  simp only [familyAvg, familyMean_eq G hG hn hk, ← sum_div, Tavg]
  ring

omit [Fintype F] [DecidableEq F] in
lemma keepRate_le (G : Cols) : keepRate G ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => by positivity)

/-- The full interpolation identity for the original iid uniform reads.
The normalized law has nonzero mass r = 1 - ρ. -/
theorem family_interpolation (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) :
    let P := inducedLaw G hG hn hk
    let c := 4 / Real.pi
    let I := ∫ x : ℝ in Set.Ioi 0, codeRemainder P (keepRate G) x (c * x ^ 2) / x ^ 2
    familyAvg G / k = (Real.sqrt (Real.pi * c) - (1 - familyProb G ⊥)) / c + (1/c) * I ∧
    Real.pi / 4 + (1/c) * I ≤ familyAvg G / k ∧
    Real.pi ^ 2 / (384 * Real.exp 1 * (k : ℝ)^3) ≤ (1/c) * I := by
  intro P c I
  rw [familyAvg_eq G hG hn hk, ← div_mul_eq_div_div_swap]
  exact interpolation_main P hk (keepRate_pos G hG hn hk) (keepRate_le G)

theorem family_pi4_lower (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) :
    Real.pi / 4 + Real.pi ^ 2 / (384 * Real.exp 1 * (k : ℝ)^3) ≤ familyAvg G / k := by
  have h := family_interpolation G hG hn hk
  exact (add_le_add_right h.2.2 _).trans h.2.1
def eraseMap (F : Type*) [Field F] {k : ℕ} (j : Fin (k+1)) :
    (Fin (k+1) → F) →ₗ[F] (Fin k → F) where
  toFun v i := v (j.succAbove i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] [DecidableEq F] in
lemma erase_surj (j : Fin (k+1)) : Function.Surjective (eraseMap F j) := by
  intro v
  exact ⟨j.insertNth 0 v, funext fun i => by simp [eraseMap]⟩

omit [Fintype F] [DecidableEq F] in
lemma erase_ker (j : Fin (k+1)) : LinearMap.ker (eraseMap F j) = (stdBasisLine F j).1 := by
  ext v
  change eraseMap F j v = 0 ↔ v ∈ Submodule.span F {stdBasisVec F j}
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨v j, ?_⟩
    ext i
    induction i using j.succAboveCases
    · simp [stdBasisVec]
    · rename_i i
      have he : v (j.succAbove i) = 0 := congr_fun h i
      simp [he, stdBasisVec, Fin.succAbove_ne _ _]
  · rintro ⟨t, rfl⟩
    ext i
    simp [eraseMap, stdBasisVec, Fin.succAbove_ne _ _]

def eraseFamily (G : Fin n → Fin (k+1) → F) (j : Fin (k+1)) : Cols :=
  fun a => eraseMap F j (G a)

omit [Fintype F] [DecidableEq F] in
lemma erase_full (G : Fin n → Fin (k+1) → F) (hG : fullFamily G) (j : Fin (k+1)) :
    fullFamily (eraseFamily G j) := by
  intro V hV
  have hn : V.comap (eraseMap F j) ≠ ⊤ := by
    intro h
    apply hV
    apply top_unique
    intro v _
    obtain ⟨w, rfl⟩ := erase_surj j v
    change w ∈ V.comap (eraseMap F j)
    simp [h]
  exact hG _ hn

omit [Fintype F] [DecidableEq F] in
lemma erase_mem (G : Fin n → Fin (k+1) → F) (j : Fin (k+1)) (i : Fin k)
    {m : ℕ} (w : Fin m → Fin n) :
    stdBasisVec F i ∈ sampledSpan (eraseFamily G j) w ↔
    stdBasisVec F (j.succAbove i) ∈ sampledSpan G w ⊔ (stdBasisLine F j).1 := by
  have he : sampledSpan (eraseFamily G j) w = (sampledSpan G w).map (eraseMap F j) := by
    unfold sampledSpan
    rw [Submodule.map_iSup]
    simp [Submodule.map_span, eraseFamily]
  have h : eraseMap F j (stdBasisVec F (j.succAbove i)) = stdBasisVec F i := by
    ext a
    simp [eraseMap, stdBasisVec, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
  rw [he, ← h, ← Submodule.mem_comap, Submodule.comap_map_eq, erase_ker]


theorem projected_family_mean (G : Fin n → Fin (k+1) → F) (hG : fullFamily G)
    (hn : 0 < n) (j : Fin (k+1)) (i : Fin k) :
    familyMean (eraseFamily G j) i =
      expTauProj (inducedLaw G hG hn (Nat.succ_pos _)) (j.succAbove i) j / keepRate G := by
  let P := inducedLaw G hG hn (Nat.succ_pos _)
  let Q := fun U : Submodule F (Fin (k+1) → F) =>
    stdBasisVec F (j.succAbove i) ∉ U ⊔ (stdBasisLine F j).1
  have h := hasSum_sum (s := univ.filter Q)
    (f := sampleState G) (a := fun U => occTime P U / keepRate G)
    (fun U hU => family_occupation G hG hn (Nat.succ_pos _) U
      (fun e => by have := (mem_filter.mp hU).2; simp [Q, e] at this))
  simp only [familyMean, erase_mem]
  simpa only [expTauProj, sampleState, sum_fiberwise_eq_sum_filter, mem_filter,
    mem_univ, true_and, ← sum_div, P, Q] using h.tsum_eq

theorem erase_keepRate (G : Fin n → Fin (k+1) → F) (hG : fullFamily G)
    (hn : 0 < n) (j : Fin (k+1)) :
    keepRate (eraseFamily G j) = keepRate G *
      (1 - (inducedLaw G hG hn (Nat.succ_pos _)).prob (stdBasisLine F j)) := by
  let P := inducedLaw G hG hn (Nat.succ_pos _)
  have he : familyProb (eraseFamily G j) ⊥ = familyProb G (stdBasisLine F j).1 := by
    unfold familyProb
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp [eraseFamily, ← erase_ker, LinearMap.mem_ker]
  have hr := keepRate_pos G hG hn (Nat.succ_pos _)
  change 1 - familyProb (eraseFamily G j) ⊥ = keepRate G * (1 - P.prob (stdBasisLine F j))
  rw [he, ← subProb_line]
  unfold subProb
  change _ = keepRate G * (1 - ∑ L with L.1 ≤ _, lineMass G L / keepRate G)
  rw [← sum_div, lineMass_cumulative]
  field_simp
  unfold keepRate
  ring

theorem projectedAverage_eq (G : Fin n → Fin (k+1) → F) (hG : fullFamily G)
    (hn : 0 < n) (hk : 0 < k) (j : Fin (k+1)) :
    projectedAverage (inducedLaw G hG hn (Nat.succ_pos _)) j =
      Tavg (inducedLaw (eraseFamily G j) (erase_full G hG j) hn hk) := by
  let P := inducedLaw G hG hn (Nat.succ_pos _)
  let D := inducedLaw (eraseFamily G j) (erase_full G hG j) hn hk
  have hh : ∀ i : Fin k, (1 - P.prob (stdBasisLine F j)) * expTauProj P (j.succAbove i) j =
      expTau D i := by
    intro i
    have h := projected_family_mean G hG hn j i
    rw [familyMean_eq _ (erase_full G hG j) hn hk] at h
    have h1 := keepRate_pos G hG hn (Nat.succ_pos _)
    have h2 := keepRate_pos _ (erase_full G hG j) hn hk
    have he := (div_eq_div_iff h2.ne' h1.ne').mp h
    rw [erase_keepRate G hG hn j] at he
    apply mul_right_cancel₀ h1.ne'
    dsimp [D, P]
    rw [he]
    ring
  unfold projectedAverage Tavg
  rw [Nat.cast_succ, add_sub_cancel_right, sum_erase_eq_sub (mem_univ j), Fin.sum_univ_succAbove _ j,
    add_sub_cancel_left]
  exact congrArg ((1/(k:ℝ)) * ·) (sum_congr rfl fun i _ => hh i)

/-- Remove zero columns by enumerating the complementary index set, preserving
all multiplicities and the normalized line law. -/
theorem remove_zeros (G : Cols) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) :
    ∃ (m : ℕ) (H : Fin m → Fin k → F), 0 < m ∧ fullFamily H ∧
      familyAvg H = Tavg (inducedLaw G hG hn hk) := by
  let s := univ.filter (fun j => G j ≠ 0)
  let e := (Fintype.equivFin (↥s)).symm
  let m := Fintype.card (↥s)
  let H : Fin m → Fin k → F := fun a => G (e a)
  have hH : fullFamily H := by
    intro V hV
    obtain ⟨j,hj⟩ := hG V hV
    have hm : j ∈ s := mem_filter.mpr ⟨mem_univ _, fun he => hj (he.symm ▸ V.zero_mem)⟩
    exact ⟨e.symm ⟨j,hm⟩, by simpa [H] using hj⟩
  have hm : 0 < m := by
    obtain ⟨a,_⟩ := hH ⊥ (by
      intro h
      have := congrArg (fun U : Space => Module.finrank F U) h
      simp at this; omega)
    exact Fin.pos a
  have hr : keepRate G = (m : ℝ) / n := by
    have he : ∑ j ∈ s, 1 / (n : ℝ) = 1 - familyProb G ⊥ := by
      rw [eq_sub_iff_add_eq, add_comm]
      conv_rhs => rw [← family_top G hn]
      simpa only [familyProb, s, Submodule.mem_bot, Submodule.mem_top, filter_true] using
        (sum_filter_add_sum_filter_not univ (fun j => G j = 0) (fun _ => 1 / (n : ℝ)))
    rw [keepRate, ← he]
    simp [m, div_eq_mul_inv]
  have hnz : ∀ a, H a ≠ 0 := fun a => (mem_filter.mp (e a).2).2
  have hs : keepRate H = 1 := by simp [keepRate, familyProb, hnz]
  have hp : inducedLaw H hH hm hk = inducedLaw G hG hn hk := by
    suffices (inducedLaw H hH hm hk).prob = (inducedLaw G hG hn hk).prob by
      revert this
      cases inducedLaw H hH hm hk
      cases inducedLaw G hG hn hk
      exact fun h => by cases h; rfl
    funext L
    have hi : ∀ j, Submodule.span F {G j} = L.1 → j ∈ s := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro hz
      have ht : L.1 = ⊥ := by rw [← hj, hz]; simp
      have := L.2
      rw [ht, finrank_bot] at this
      omega
    have hc : (univ.filter fun a => Submodule.span F {H a} = L.1).card =
        (univ.filter fun j => Submodule.span F {G j} = L.1).card := by
      apply card_bij (fun a _ => (e a).1)
      · exact fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
      · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
      · intro j hj
        have h := (mem_filter.mp hj).2
        refine ⟨e.symm ⟨j, hi j h⟩, ?_, ?_⟩
        · simpa [H] using h
        · simp
    change lineMass H L / keepRate H = lineMass G L / keepRate G
    rw [hs, hr, div_one]
    simp only [lineMass, sum_const, nsmul_eq_mul, hc]
    have hmn : (m : ℝ) ≠ 0 := by positivity
    have hnn : (n : ℝ) ≠ 0 := by positivity
    field_simp
  exact ⟨m, H, hm, hH, by rw [familyAvg_eq H hH hm hk, hs, div_one, hp]⟩

/-- The family of normalized costs uses only finite fields and finite column lists.
Repeated columns and zero columns are allowed. -/
def normCosts : Set ℝ :=
  {z | ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (d m : ℕ) (H : Fin m → Fin d → K),
    0 < d ∧ 0 < m ∧ fullFamily H ∧ z = familyAvg H / d}

def averageOptimum := sInf normCosts

lemma averageOptimum_lower {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n k : ℕ} (G : Fin n → Fin k → K) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) :
    (k : ℝ) * averageOptimum ≤ familyAvg G := by
  have hb : BddBelow normCosts := by
    refine ⟨0, ?_⟩
    rintro z ⟨K,f,e,d,D,m,H,hD,hm,hH,rfl⟩
    exact le_trans (by positivity) (family_pi4_lower H hH hm hD)
  rw [mul_comm, ← le_div_iff₀ (show 0 < (k:ℝ) by positivity)]
  apply csInf_le hb
  exact ⟨K, inferInstance, inferInstance, inferInstance, k,n,G,hk,hn,hG,rfl⟩

lemma averageOptimum_projective {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n k : ℕ} (G : Fin n → Fin k → K) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k) :
    (k : ℝ) * averageOptimum ≤ Tavg (inducedLaw G hG hn hk) ∧
    Tavg (inducedLaw G hG hn hk) ≤ familyAvg G := by
  obtain ⟨m,H,hm,hH,h⟩ := remove_zeros G hG hn hk
  constructor
  · rw [← h]
    exact averageOptimum_lower H hH hm hk
  rw [familyAvg_eq G hG hn hk]
  have hnn : 0 ≤ Tavg (inducedLaw G hG hn hk) := by
    rw [← h]
    have hf := le_trans (show (0:ℝ) ≤ _ by positivity) (family_pi4_lower H hH hm hk)
    simpa using (le_div_iff₀ (show (0:ℝ) < k by positivity)).mp hf
  exact le_div_iff₀ (keepRate_pos G hG hn hk) |>.mpr
    (mul_le_of_le_one_right hnn (keepRate_le G))

lemma averageOptimum_quotient {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n k : ℕ} (G : Fin n → Fin k → K) (hG : fullFamily G) (hn : 0 < n)
    (hk : 2 ≤ k) (j : Fin k) :
    ((k : ℝ) - 1) * averageOptimum ≤ projectedAverage (inducedLaw G hG hn (by omega)) j := by
  cases k with
  | zero => omega
  | succ k =>
    have hk' : 0 < k := by omega
    rw [projectedAverage_eq G hG hn hk' j, Nat.cast_succ, add_sub_cancel_right]
    exact (averageOptimum_projective _ (erase_full G hG j) hn hk').1

/-- Exact data of a finite generator matrix. The quantifiers over fields, lengths
and columns are inside the predicate, so they need not be fixed along a sequence. -/
def FamilyStatistics (k : ℕ) (A R : ℝ) (p B : Fin k → ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (n : ℕ) (G : Fin n → Fin k → K) (hG : fullFamily G) (hn : 0 < n) (hk : 0 < k),
    let P := inducedLaw G hG hn hk
    A = familyAvg G ∧ R = Ravg P ∧ p = (fun j => P.prob (stdBasisLine K j)) ∧
      B = projectedAverage P

open Filter Topology

/-- Proposition 1(3), including both directions of the projected optimality criterion.
A vanishing uniform upper bound on the basis masses is equivalent to their maximum
vanishing. The data need only be realized for all sufficiently large dimensions. -/
theorem family_projection_limit (W : ℝ) (A R m : ℕ → ℝ) (p B : (k : ℕ) → Fin k → ℝ)
    (hg : ∀ᶠ k in atTop, FamilyStatistics k (A k) (R k) (p k) (B k))
    (ha : Tendsto (fun k => A k - k * averageOptimum) atTop (𝓝 0))
    (hw : Tendsto (fun k => ∑ j, p k j) atTop (𝓝 W))
    (hm : Tendsto m atTop (𝓝 0))
    (hp : ∀ᶠ k in atTop, ∀ j, p k j ≤ m k) :
    (∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 ((1 - W) * averageOptimum)) ∧
      ∀ᶠ k in atTop, R k ≤ U k) ∧
    (Tendsto R atTop (𝓝 ((1 - W) * averageOptimum)) ↔
      Tendsto (fun (k : ℕ) => (1 / (k : ℝ)) * ∑ j, B k j - ((k : ℝ) - 1) * averageOptimum)
        atTop (𝓝 0)) := by
  let N (k : ℕ) := R k + (1 / (k : ℝ)) * ∑ j, B k j / (1 - p k j)
  have h : ∀ᶠ (k : ℕ) in atTop,
      (k : ℝ) * averageOptimum ≤ N k ∧ N k ≤ A k ∧
      (∀ j, 0 ≤ p k j) ∧ (∀ j, ((k : ℝ) - 1) * averageOptimum ≤ B k j) := by
    filter_upwards [hg, eventually_ge_atTop 2] with k hG hk
    obtain ⟨K, f, e, d, n, G, hs, hn, hk', hA, hR, hP, hB⟩ := hG
    have he : N k = Tavg (inducedLaw G hs hn hk') := by
      unfold N
      rw [hR, hP, hB, residual_projection_average _ hk, sub_add_cancel]
    rw [he, hA, hP, hB]
    have hopt := averageOptimum_projective G hs hn hk'
    exact ⟨hopt.1, hopt.2, fun j => (inducedLaw G hs hn hk').nonneg _,
      averageOptimum_quotient G hs hn hk⟩
  apply prop_proj_residual_part3_limit averageOptimum W N R m p B _ hw hm
  · filter_upwards [h, hp] with k hk hp'
    exact fun j => ⟨hk.2.2.1 j, hp' j⟩
  · exact h.mono fun _ hk => hk.2.2.2
  · exact Eventually.of_forall fun k => (add_sub_cancel_right (R k) _).symm
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
      (h.mono fun _ hk => sub_nonneg.mpr hk.1)
      (h.mono fun _ hk => by linarith [hk.2.1])
end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
