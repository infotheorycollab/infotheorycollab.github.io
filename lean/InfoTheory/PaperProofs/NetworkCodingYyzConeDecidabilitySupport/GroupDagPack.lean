import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagWire
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupTable

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace IC
lemma bits_embed {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (h : bits X ≤ bits Y) : Nonempty (X ↪ Y) := by
  apply Function.Embedding.nonempty_of_card_le
  by_contra! he
  have hh := Real.log_lt_log (show (0:ℝ) < Fintype.card Y by positivity)
    (show (Fintype.card Y:ℝ) < Fintype.card X by exact_mod_cast he)
  exact h.not_gt (div_lt_div_of_pos_right hh (Real.log_pos one_lt_two))

lemma bits_fun (X : Type) [Fintype X] [Nonempty X] (k : ℕ) :
    bits (Fin k → X) = k * bits X := by
  rw [bits_pi (fun _ => X)]
  simp

lemma bits_word (t : ℕ) : bits (Word t) = t := by
  unfold bits Word log2
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

lemma bits_nonneg (X : Type) [Fintype X] [Nonempty X] : 0 ≤ bits X :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)) (Real.log_pos one_lt_two).le

def count (t : ℕ) (R : ℝ) := Nat.max 1 ⌊(2:ℝ)^((t:ℝ)*R)⌋₊

lemma bits_count (t : ℕ) {R : ℝ} (hr : 0 ≤ R) : bits (Fin (count t R)) ≤ (t:ℝ)*R := by
  have h : (1:ℝ) ≤ (2:ℝ)^((t:ℝ)*R) := Real.one_le_rpow one_le_two (by positivity)
  have he : (count t R : ℝ) ≤ (2:ℝ)^((t:ℝ)*R) := by
    unfold count
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le h (Nat.floor_le (by positivity))
  unfold bits log2
  rw [Fintype.card_fin,div_le_iff₀ (Real.log_pos one_lt_two)]
  exact (Real.log_le_log (by exact_mod_cast (show 0 < count t R from lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _))) he).trans_eq
    (Real.log_rpow (by norm_num) _)

variable {n : ℕ} (I : IC n)

lemma pack {c t m k : ℕ} (C : I.Code) [NeZero m]
    (hs : bits (Fin m) ≤ t * (c:ℝ))
    (hm : ∀ i, (I.w i:ℝ) * bits (Fin m) ≤ k * bits (C.X i))
    (hb : k * bits C.B ≤ I.bc * (t:ℝ)) :
    Nonempty (I.Packed c t m) := by
  have hside : ∀ i, Nonempty (I.Part m i ↪ (Fin (I.w i*c) → Word t)) := by
    intro i
    apply bits_embed
    unfold Part
    rw [bits_fun,bits_fun,bits_word,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq (by ring)
  have hx : ∀ i, Nonempty (I.Part m i ↪ (Fin k → C.X i)) := by
    intro i
    apply bits_embed
    unfold Part
    rw [bits_fun,bits_fun]
    exact hm i
  have hy : Nonempty ((Fin k → C.B) ↪ (Fin I.bc → Word t)) := by
    apply bits_embed
    rw [bits_fun,bits_fun,bits_word]
    exact hb
  let f := fun i => Classical.choice (hx i)
  let g := Classical.choice hy
  let batch (x : I.Block m) (a : Fin k) := C.enc (fun i => f i (I.slice m x i) a)
  refine ⟨⟨fun i => Classical.choice (hside i), fun x => g (batch x), ?_⟩⟩
  intro p hp x y e h
  apply (f p.1).injective
  funext a
  exact C.valid p hp _ _ (congrFun (g.injective e) a)
    (fun i hi => by rw [h i hi])

lemma many {K x b : ℝ} (hk : 0 < K) (hx : 0 ≤ x) (h : b < K*x) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)*b ≤ (⌊(t:ℝ)*K⌋₊ : ℝ)*x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x/(K*x-b)))] with t ht
  have h1 := (div_le_iff₀ (sub_pos.mpr h)).mp ht
  have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((t:ℝ)*K)).le hx
  linarith

lemma pack_eventually {c : ℕ} {r R : ℝ} (h : r ∈ I.zeroRates) (h0 : 0 ≤ R)
    (hr : R < r) (hc : R ≤ c) :
    ∀ᶠ t : ℕ in atTop, Nonempty (I.Packed c t (count t R)) := by
  let ε := (r-R)/(2*(1+R))
  have he : 0 < ε := div_pos (sub_pos.mpr hr) (by positivity)
  have hε : ε*(2*(1+R)) = r-R := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C,a,ha,hm,_,hb⟩ := h.2 ε he
  let K := a/(1+ε)
  have hk : 0 < K := by unfold K; positivity
  have hfit (i) : R * I.w i < K * bits (C.X i) := by
    unfold K
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < 1+ε)]
    have hw : (1:ℝ) ≤ I.w i := by exact_mod_cast I.pos i
    have hu : R*(1+ε) < r-ε := by linarith
    have hs : (I.w i:ℝ)*r - ε ≤ a * bits (C.X i) := hm i
    nlinarith only [hs,mul_lt_mul_of_pos_left hu (zero_lt_one.trans_le hw),
      mul_le_mul_of_nonneg_right hw he.le]
  have hb' : K * bits C.B ≤ I.bc := by
    unfold K
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+ε)]
    have hw : (1:ℝ) ≤ I.bc := by exact_mod_cast I.hbc
    have hu : a * bits C.B ≤ I.bc+ε := hb
    linarith [mul_le_mul_of_nonneg_right hw he.le]
  have hmany : ∀ᶠ t : ℕ in atTop, ∀ i, (t:ℝ)*(R*I.w i) ≤
      (⌊(t:ℝ)*K⌋₊ : ℝ)*bits (C.X i) :=
    eventually_all.mpr fun i => many hk (bits_nonneg _) (hfit i)
  filter_upwards [hmany] with t ht
  letI : NeZero (count t R) := ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  apply I.pack (k:=⌊(t:ℝ)*K⌋₊) C
  · exact (bits_count t h0).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  · intro i
    exact (mul_le_mul_of_nonneg_left (bits_count t h0) (Nat.cast_nonneg _)).trans
      (by linarith only [ht i])
  linarith only [mul_le_mul_of_nonneg_right (Nat.floor_le
      (show 0 ≤ (t:ℝ)*K by positivity)) (bits_nonneg C.B),
    mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg t)]

theorem dag_achievable {c : ℕ} {r R : ℝ} (h : r ∈ I.zeroRates) (h0 : 0 ≤ R)
    (hr : R < r) (hc : R ≤ c) : IsZeroErrorAchievable (I.dag c) R := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (I.pack_eventually h h0 hr hc)
  refine ⟨h0,N+1,Nat.succ_pos _,?_⟩
  intro t ht
  obtain ⟨P⟩ := hN t (by omega)
  letI : NeZero (count t R) := ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  exact ⟨P.flow,P.output,P.disabled,P.local_rule,fun _ _ _ _ _ _ => rfl,P.correct⟩

end IC

open Lean in
run_cmd do
  for n in #[``IC.dag_achievable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
