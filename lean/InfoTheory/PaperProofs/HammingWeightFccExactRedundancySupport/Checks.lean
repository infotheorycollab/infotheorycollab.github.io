module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.AtomTail
/-! # The finite checks in the lower-bound certificate -/
@[expose] public section
noncomputable section
open Real Set Finset
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box

variable {n : ℕ} (v : Fin n → Atom)
variable {l u x m h d : ℝ}

def mix (c : Atom → ℝ) (f : Atom → ℝ → ℝ) (x : ℝ) :=
  ∑ i, c (v i)*f (v i) x

theorem mix_diff (c : Atom → ℝ) {f g : Atom → ℝ → ℝ} (h : ∀ a, Diff (f a) (g a)) :
    Diff (mix v c f) (mix v c g) :=
  fun x => HasDerivAt.fun_sum fun i _ => (h (v i) x).const_mul _

theorem mix_abs (c : Atom → ℝ) {f : Atom → ℝ → ℝ} {B : Atom → ℝ}
    (h : ∀ a, |f a x| ≤ B a) :
    |mix v c f x| ≤ ∑ i, |c (v i)| * B (v i) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

def value (d x : ℝ) := mix v Atom.c Atom.spatial x + x/2-d/4
def slope (x : ℝ) := mix v Atom.c Atom.sp1 x + 1/2
def spatialCap (l u : ℝ) := ∑ i, |(v i).c| * (v i).spBound l u
def spectralCap (l u : ℝ) := ∑ i, |(v i).smooth| * (v i).frBound l u

def spatialCheck (d l u : ℝ) := ∃ m h : ℝ,
  m ∈ Icc l u ∧ m-l ≤ h ∧ u-m ≤ h ∧
    QuadBox (value v d m - |mix v Atom.c Atom.sp3 m| * h^3/6 -
      spatialCap v l u*h^4/24) (slope v m) (mix v Atom.c Atom.sp2 m) h

def spectralCheck (l u : ℝ) := ∃ m h : ℝ,
  m ∈ Icc l u ∧ m-l ≤ h ∧ u-m ≤ h ∧
    mix v Atom.smooth Atom.spectral m + |mix v Atom.smooth Atom.fr1 m| * h +
      spectralCap v l u*h^2/2 + (∑ i, (v i).penalty l u) ≤ 1

theorem value_diff (d : ℝ) : Diff (value v d) (slope v) :=
  fun x => (((mix_diff v Atom.c Atom.spatial_d x).add ((hasDerivAt_id' x).div_const (2:ℝ))).sub_const _)

theorem slope_diff : Diff (slope v) (mix v Atom.c Atom.sp2) :=
  fun x => (mix_diff v Atom.c Atom.spatial_dd x).add_const _

theorem spatial_ok (h : spatialCheck v d l u) (hl : 0 ≤ l) (hx : x ∈ Icc l u) :
    0 ≤ value v d x := by
  obtain ⟨m,t,hm,ha,hb,hq⟩ := h
  have ht : |x-m| ≤ t := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have he (z : ℝ) (hz : z ∈ Icc l u) : |mix v Atom.c Atom.sp4 z| ≤ spatialCap v l u :=
    mix_abs v Atom.c (B := fun a => a.spBound l u) (fun a => a.sp_bound hl hz)
  exact lower (value_diff v d) (slope_diff v) (mix_diff v Atom.c Atom.spatial_ddd)
    (mix_diff v Atom.c Atom.spatial_dddd) hm hx ht ((abs_nonneg _).trans (he x hx))
    (fun z hz => (abs_le.mp (he z hz)).1) hq

theorem spectral_ok (h : spectralCheck v l u) (hl : 0 ≤ l) (hx : x ∈ Icc l u) :
    mix v Atom.c Atom.spectral x ≤ 1 := by
  obtain ⟨m,t,hm,ha,hb,hq⟩ := h
  have ht : |x-m| ≤ t := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have he (z : ℝ) (hz : z ∈ Icc l u) :
      |mix v Atom.smooth Atom.fr2 z| ≤ spectralCap v l u :=
    mix_abs v Atom.smooth (B := fun a => a.frBound l u) (fun a => a.fr_bound hl hz)
  have hu := upper (mix_diff v Atom.smooth Atom.spectral_d)
    (mix_diff v Atom.smooth Atom.spectral_dd) hm hx ht ((abs_nonneg _).trans (he x hx))
    (fun z hz => (abs_le.mp (he z hz)).2)
  have hh : mix v Atom.c Atom.spectral x ≤ mix v Atom.smooth Atom.spectral x +
      ∑ i, (v i).penalty l u := by
    unfold mix
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => (v i).spike_upper hx
  exact hh.trans ((add_le_add_left hu _).trans hq)

/-- A finite binary partition of the exact outer endpoints. -/
inductive Cover (P : ℝ → ℝ → Prop) : ℝ → ℝ → Prop where
  | leaf {a b} : P a b → Cover P a b
  | split {a b c} : a ≤ c → c ≤ b → Cover P a c → Cover P c b → Cover P a b

theorem Cover.extend {P : ℝ → ℝ → Prop} (Q : ℝ → Prop)
    (h : ∀ l u, P l u → 0 ≤ l → ∀ x ∈ Icc l u, Q x)
    (hc : Cover P l u) (hl : 0 ≤ l) (hx : x ∈ Icc l u) : Q x := by
  induction hc with
  | leaf he => exact h _ _ he hl x hx
  | @split a b c h₁ h₂ _ _ ih ij =>
    rcases le_total x c with hx'|hx'
    · exact ih hl ⟨hx.1,hx'⟩
    exact ij (hl.trans h₁) ⟨hx',hx.2⟩

structure Checked (d : ℝ) : Prop where
  spatial : Cover (spatialCheck v d) 0 30
  spectral : Cover (spectralCheck v) 0 1000
  frequencies : ∀ i, (v i).w ≤ 1000
  space_tail : (∑ i, |(v i).c| * (v i).spTail 30) ≤ 30/2-d/4
  freq_tail : (∑ i, max (v i).c 0 * (v i).spectral 1000) ≤ 1

theorem spatial_global (hc : Checked v d) (hx : 0 ≤ x) : 0 ≤ value v d x := by
  rcases le_total x 30 with h|h
  · exact hc.spatial.extend (fun t => 0 ≤ value v d t)
      (fun _ _ he hl _ hh => spatial_ok v he hl hh) le_rfl ⟨hx,h⟩
  have hh := (mix_abs v Atom.c (f := Atom.spatial) (B := fun a => a.spTail 30)
    (fun a => a.sp_tail (by norm_num) h)).trans hc.space_tail
  unfold value
  linarith [(abs_le.mp hh).1]

theorem spectral_global (hc : Checked v d) (hx : 0 ≤ x) : mix v Atom.c Atom.spectral x ≤ 1 := by
  rcases le_total x 1000 with h|h
  · exact hc.spectral.extend (fun t => mix v Atom.c Atom.spectral t ≤ 1)
      (fun _ _ he hl _ hh => spectral_ok v he hl hh) le_rfl ⟨hx,h⟩
  exact (sum_le_sum (fun i _ => (v i).fr_major (hc.frequencies i) h)).trans hc.freq_tail
end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box
