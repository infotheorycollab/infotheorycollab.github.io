import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Segments
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityCapacity

/-! Segmentation and the harmonic floor. The single-user strong secrecy theorem
is used in inverse-rate form: for k bits and any r strictly below the capacity,
one can use at most k/r channel symbols with arbitrarily small normalized
information deficit and normalized leakage, for every sufficiently large k. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
open Finset InfoTheory.Bridge Continuity Filter

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {K : ℕ} [NeZero K] {D : Fin K → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]

abbrev Bits (k : ℕ) := Fin k → Bool

def message (k : ℕ) : ProbDist (Bits k) := ProbDist.uniform

def SingleCoding (W : DMC X Y) (E : DMC X Z) (c : ℝ) :=
  ∀ r : ℝ, 0 < r → r < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, ∃ enc : DMC (Bits k) (Fin n → X),
      0 < n ∧ n * r ≤ (k : ℝ) ∧
      (k : ℝ) - ε*n ≤ mutualInfo ((cascade enc (W.power n)).joint (message k)) ∧
      mutualInfo ((cascade enc (E.power n)).joint (message k)) ≤ ε*n

variable (W : ∀ j, DMC X (D j)) (E : DMC X Z)

theorem common_rate (k : ℕ) (n : Fin K → ℕ)
    (enc : ∀ j, DMC (Bits k) (Fin (n j) → X)) (hn : ∀ j, 0 < n j)
    {ε : ℝ} (he : 0 ≤ ε)
    (hy : ∀ j, (k : ℝ) - ε*n j ≤ mutualInfo
      ((cascade (enc j) ((W j).power (n j))).joint (message k)))
    (hz : ∀ j, mutualInfo ((cascade (enc j) (E.power (n j))).joint (message k)) ≤ ε*n j) :
    (k : ℝ) / (∑ j, (n j : ℝ)) - 2*ε ≤ capacity W E := by
  have hcard : Fintype.card (Index n) = ∑ j, n j := by simp [Index,Fintype.card_sigma]
  have hpos : 0 < Fintype.card (Index n) := by
    rw [hcard]
    exact sum_pos (fun j _ => hn j) univ_nonempty
  have hreal : (0 : ℝ) < ∑ j, (n j : ℝ) := by exact_mod_cast (hcard ▸ hpos : 0 < ∑ j, n j)
  let p := scheme n enc (message k) hpos
  refine le_trans ?_ (blockScore_le_capacity W E p)
  have hlow : k - ε*(∑ j, (n j : ℝ)) ≤ univ.inf' univ_nonempty (fun j => blockInfo (W j) p) := by
    apply le_inf'
    intro j hj
    have hj' : (n j : ℝ) ≤ ∑ i, (n i : ℝ) :=
      single_le_sum (f := fun i => (n i : ℝ)) (fun _ _ => by positivity) hj
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hj' he) _).trans
      ((hy j).trans (scheme_receiver n enc (W j) (message k) hpos j))
  have hhigh : blockInfo E p ≤ ε*(∑ j, (n j : ℝ)) := by
    rw [mul_sum]
    exact (scheme_eve n enc E (message k) hpos).trans (sum_le_sum fun j _ => hz j)
  unfold blockScore
  rw [show p.n = ∑ j, n j from hcard,Nat.cast_sum,le_div_iff₀ hreal,sub_mul,div_mul_cancel₀ _ hreal.ne']
  linarith

def floorRate (c : Fin K → ℝ) := (∑ j, (c j)⁻¹)⁻¹

theorem common_floor (c : Fin K → ℝ) (hc : ∀ j, 0 < c j)
    (code : ∀ j, SingleCoding (W j) E (c j)) : floorRate c ≤ capacity W E := by
  have hH : 0 < floorRate c := inv_pos.mpr
    (sum_pos (fun j _ => inv_pos.mpr (hc j)) univ_nonempty)
  by_contra! hbad
  obtain ⟨R,hR,hRH⟩ := exists_between (max_lt hbad hH)
  obtain ⟨hcap,hpos⟩ := max_lt_iff.mp hR
  let ε := (R - capacity W E) / 3
  have he : 0 < ε := by unfold ε; linarith
  let r (j : Fin K) := R * c j / floorRate c
  have hr (j : Fin K) : 0 < r j := div_pos (mul_pos hpos (hc j)) hH
  have hrc (j : Fin K) : r j < c j := (div_lt_iff₀ hH).mpr
    (by rw [mul_comm (c j)]; exact mul_lt_mul_of_pos_right hRH (hc j))
  have all := eventually_all.mpr fun j => code j _ (hr j) (hrc j) ε he
  obtain ⟨k,hk⟩ := all.exists
  choose n enc hn hb hy hz using hk
  have h := common_rate W E k n enc hn he.le hy hz
  have g : R ≤ (k : ℝ) / ∑ j, (n j : ℝ) := by
    apply (le_div_iff₀ (sum_pos (fun i _ => Nat.cast_pos.mpr (hn i)) univ_nonempty)).mpr
    rw [mul_sum]
    calc
      _ ≤ ∑ j, ((k : ℝ) * floorRate c) * (c j)⁻¹ := by
        refine sum_le_sum fun j _ => ?_
        have t := hb j
        unfold r at t
        rw [← div_eq_mul_inv,le_div_iff₀ (hc j)]
        rw [← mul_div_assoc,div_le_iff₀ hH] at t
        linarith
      _ = k := by
        rw [← mul_sum, mul_assoc]
        have hm : (∑ j, (c j)⁻¹) ≠ 0 := (inv_pos.mp hH).ne'
        simp [floorRate,hm]
  unfold ε at h
  linarith


variable [Nonempty X]

def single (V : DMC X Y) (F : DMC X Z) := capacity (K := 1) (D := fun _ => Y) (fun _ => V) F

theorem nonneg : 0 ≤ capacity W E := by
  let p : Prefix X := {n := 1,hn := Nat.one_pos,U := Unit,law := ProbDist.uniform}
  have h (A : Type) [Fintype A] (P : ProbDist (Unit × A)) : mutualInfo P = 0 := by
    apply (mutualInfo_eq_zero_iff_indep P).mpr
    apply law_ext
    rintro ⟨u,a⟩
    have g := P.sum_one
    rw [Fintype.sum_prod_type] at g
    simp at g
    simp [ProbDist.prod,ProbDist.fst,ProbDist.snd,g]
  have g : blockInfo E p = 0 := h _ _
  apply le_trans _ (blockScore_le_capacity W E p)
  rw [blockScore,g,sub_zero]
  exact div_nonneg (by apply le_inf'; exact fun j _ => block_nonneg (W j) p) (by positivity)

theorem upper (i : Fin K) : capacity W E ≤ single (W i) E := by
  let p₀ : Prefix X := {n := 1,hn := Nat.one_pos,U := Unit,law := ProbDist.uniform}
  refine csSup_le ⟨_,Set.mem_range_self p₀⟩ ?_
  rintro _ ⟨p,rfl⟩
  apply le_trans _ (blockScore_le_capacity (K := 1) (D := fun _ => D i) (fun _ => W i) E p)
  exact div_le_div_of_nonneg_right
    (sub_le_sub (by apply le_inf'; exact fun _ _ => inf'_le _ (mem_univ i)) le_rfl) (Nat.cast_nonneg _)

theorem zero_of_single_zero (i : Fin K) (h : single (W i) E = 0) : capacity W E = 0 :=
  le_antisymm ((upper W E i).trans h.le) (nonneg W E)

theorem positivity (code : ∀ j, SingleCoding (W j) E (single (W j) E)) :
    0 < capacity W E ↔ ∀ j, 0 < single (W j) E := by
  refine ⟨fun h j => h.trans_le (upper W E j),fun h => ?_⟩
  exact lt_of_lt_of_le (inv_pos.mpr (sum_pos (fun j _ => inv_pos.mpr (h j))
    univ_nonempty)) (common_floor W E _ h code)

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
