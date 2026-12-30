import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRead

/-! Integer overlap window for Lemma 10. A slightly later common
time places all required sums in the central half of the q-fold range. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def blockBase (n L : ℕ) := (n+1)*L+8
def mixCount (n : ℕ) := 2*n+6
def mixTime (n L : ℕ) := mixCount n * blockBase n L + 3 * (mixCount n * L) / 4

lemma mixTime_bounds (n L : ℕ) :
    0 < mixTime n L ∧ mixTime n L ≤ mixCount n*((n+2)*L+8+L) := by
  unfold mixTime
  constructor
  · unfold mixCount blockBase
    positivity
  rw [show (n+2)*L+8+L = blockBase n L + 2*L by unfold blockBase; ring,
    Nat.mul_add,show mixCount n * (2*L) = 2*(mixCount n*L) by ring]
  omega

lemma mixTime_target {n L r a : ℕ} (hL : 20 ≤ L) (hr : r ≤ (n+2)*L+8) (ha : a ≤ L/2) :
    ∃ v : ℕ, mixTime n L = r + (mixCount n*blockBase n L+v+a) ∧
    mixCount n*L ≤ 4*v ∧ 4*v ≤ 3*(mixCount n*L) := by
  have he : mixCount n*L = 2*((n+2)*L)+2*L := by unfold mixCount; ring
  refine ⟨3*(mixCount n*L)/4-r-a,?_⟩
  unfold mixTime
  omega

def mixEps (q : ℕ) := (1/(8*(q:ℝ)))^(q-1)/8

def permittedStart (v q : ℕ) := (v+(q-1))/q

lemma mix_choice {L q v : ℕ} (hq : 1 ≤ q) (hL : 8*q ≤ L)
    (hu : 4*v ≤ 3*(q*L)) (u : ℕ)
    (hl : permittedStart v q ≤ u) (hr : u ≤ permittedStart v q + L/(8*q)) :
    u ≤ L ∧ v ≤ q*u ∧ 4*(q*u) ≤ 4*v+L := by
  have hs : 0 < q := by omega
  have hd := Nat.mod_add_div (v+(q-1)) q
  have hm := Nat.mod_lt (v+(q-1)) hs
  have h1 := Nat.mul_le_mul_left q hl
  have h2 := Nat.mul_le_mul_left q hr
  unfold permittedStart at h1 h2
  rw [Nat.mul_add] at h2
  have hf := Nat.mul_div_le L (8*q)
  rw [Nat.mul_assoc] at hf
  have h3 : 4*(q*u) ≤ 4*v+L := by omega
  refine ⟨?_,by omega,h3⟩
  have he : L ≤ q*L := by simpa using Nat.mul_le_mul_right L hq
  exact Nat.le_of_mul_le_mul_left (by omega : q*u ≤ q*L) hs

structure PartialTotal (L q v i s : ℕ) : Prop where
  count : i < q
  lower : i*v ≤ q*s
  upper : 4*(q*s) ≤ 4*(i*v)+i*L

variable {L q v i s : ℕ}
lemma PartialTotal.last (h : PartialTotal L q v i s) (hv : q*L ≤ 4*v)
    (hu : 4*v ≤ 3*(q*L)) :
    s ≤ v ∧ (i+1=q → v-s ≤ L) := by
  obtain ⟨hc,h1,h2⟩ := h
  have h3 := Nat.mul_le_mul_right L hc.le
  have h4 := Nat.mul_le_mul_right v (show i+1 ≤ q from hc)
  rw [Nat.succ_mul] at h4
  have h5 : s ≤ v := Nat.le_of_mul_le_mul_left (by omega : q*s ≤ q*v) (by omega)
  refine ⟨h5,fun he => ?_⟩
  have he' : q*v = i*v+v := by rw [← he,Nat.succ_mul]
  have : q*v ≤ q*(s+L) := by rw [Nat.mul_add]; omega
  have : v ≤ s+L := Nat.le_of_mul_le_mul_left this (by omega)
  omega

lemma PartialTotal.step (h : PartialTotal L q v i s) (hi : i+1 < q)
    {u : ℕ} (h1 : v ≤ q*u) (h2 : 4*(q*u) ≤ 4*v+L) :
    PartialTotal L q v (i+1) (s+u) := by
  refine ⟨hi,?_,?_⟩
  · rw [Nat.succ_mul,Nat.mul_add]
    exact Nat.add_le_add h.lower h1
  rw [Nat.mul_add,Nat.succ_mul i v,Nat.succ_mul i L]
  have := h.upper
  omega

end
run_cmd do
  for result in #[``mixTime_bounds, ``mixTime_target, ``mix_choice, ``PartialTotal.last,
      ``PartialTotal.step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
