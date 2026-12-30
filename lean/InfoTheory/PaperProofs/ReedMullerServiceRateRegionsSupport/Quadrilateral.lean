module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.PairNeeded
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Exact quadrilateral from the two facets
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

theorem triangle_inside {S : Set (ℝ × ℝ)} (hs : Convex ℝ S)
    (hz : (0,0) ∈ S) {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S)
    {t s : ℝ} (ht : 0 ≤ t) (hs' : 0 ≤ s) (hle : t + s ≤ 1) :
    t • x + s • y ∈ S := by
  by_cases he : t + s = 0
  · rw [show t = 0 by linarith,show s = 0 by linarith,zero_smul,zero_smul,add_zero]
    exact hz
  have hp : 0 < t + s := lt_of_le_of_ne (add_nonneg ht hs') (Ne.symm he)
  have hi := hs hx hy (div_nonneg ht hp.le) (div_nonneg hs' hp.le)
    (by rw [← add_div,div_self he])
  have hh := hs hi hz hp.le (sub_nonneg.mpr hle) (by ring)
  simpa only [smul_add,smul_smul,mul_div_cancel₀ _ he,show ((0,0) : ℝ × ℝ) = 0 from rfl,
    smul_zero,add_zero] using hh

def quad (A B x y : ℝ) := convexHull ℝ ({(0,0),(A,0),(0,B),(x,y)} : Set (ℝ × ℝ))

theorem ray_triangle {x y B a b u v : ℝ}
    (hx : 0 < x) (hB : 0 < B) (hb : 0 < b) (hu : 0 ≤ u)
    (he : a*x + b*y = b*B) (hl : a*u + b*v ≤ b*B) (hs : u*y ≤ v*x) :
    ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ t+s ≤ 1 ∧ t*x = u ∧ t*y + s*B = v := by
  let t := u / x
  have ht : t*x = u := div_mul_cancel₀ _ hx.ne'
  have hv : 0 ≤ v - t*y := by
    apply nonneg_of_mul_nonneg_left _ hx
    rw [sub_mul,mul_right_comm,ht]
    linarith
  refine ⟨t,(v-t*y)/B,div_nonneg hu hx.le,div_nonneg hv hB.le,?_,ht,?_⟩
  · rw [← le_sub_iff_add_le',div_le_iff₀ hB]
    apply le_of_mul_le_mul_left _ hb
    have h := congrArg (fun z => t*z) he
    rw [← ht] at hl
    linarith
  · rw [div_mul_cancel₀ _ hB.ne']
    ring

theorem inside_quad {A B x y a b c d u v : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y)
    (ha : 0 < a) (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : a*x+b*y = a*A) (hf : c*x+d*y = d*B)
    (hl : a*u+b*v ≤ a*A) (hk : c*u+d*v ≤ d*B) :
    (u,v) ∈ quad A B x y := by
  have hs : Convex ℝ (quad A B x y) := convex_convexHull _ _
  have hz : (0,0) ∈ quad A B x y := subset_convexHull _ _ (by simp)
  have hp : (x,y) ∈ quad A B x y := subset_convexHull _ _ (by simp)
  by_cases h : 0 < x ∧ u*y ≤ v*x
  · obtain ⟨t,s,ht,hs',hle,he₁,he₂⟩ := ray_triangle h.1 hB hd hu hf hk h.2
    have hq : (0,B) ∈ quad A B x y := subset_convexHull _ _ (by simp)
    have hh := triangle_inside hs hz hp hq ht hs' hle
    rwa [show t • (x,y) + s • ((0,B) : ℝ × ℝ) = (u,v) by ext <;> simp [he₁,he₂]] at hh
  have hy' : 0 < y := by
    by_contra! hn
    exact h ⟨by linarith,by nlinarith⟩
  have hslope : v*x ≤ u*y := by
    by_contra! hn
    exact h ⟨by by_contra! h'; nlinarith,hn.le⟩
  rw [add_comm] at he hl
  obtain ⟨t,s,ht,hs',hle,he₁,he₂⟩ := ray_triangle hy' hA ha hv he hl hslope
  have hq : (A,0) ∈ quad A B x y := subset_convexHull _ _ (by simp)
  have hh := triangle_inside hs hz hp hq ht hs' hle
  rwa [show t • (x,y) + s • ((A,0) : ℝ × ℝ) = (u,v) by ext <;> simp [he₁,he₂]] at hh

variable {m r : ℕ}

def pairRegion (I J : Object r m) : Set (ℝ × ℝ) := {z | PairProjection I J z.1 z.2}

theorem pair_convex (I J : Object r m) : Convex ℝ (pairRegion I J) := by
  rintro ⟨u,v⟩ ⟨f,hf,rfl,rfl⟩ ⟨u',v'⟩ ⟨g,hg,rfl,rfl⟩ a b ha hb hab
  exact ⟨_, demand_convex _ _ hf hg ha hb hab, rfl,rfl⟩

theorem pair_hull (hr : r < m) {I J : Object r m} (h : I ≠ J) {x y : ℝ}
    (hp : PairProjection I J x y) :
    quad (intercept r m I.val.card) (intercept r m J.val.card) x y ⊆ pairRegion I J := by
  apply convexHull_min _ (pair_convex I J)
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · have hz := restrict_demand (monomial_peak hr I).1 ∅
    exact ⟨_,hz,by simp,by simp⟩
  · exact ⟨_,(monomial_peak hr I).1,by simp [request],by simp [request,h.symm]⟩
  · exact ⟨_,(monomial_peak hr J).1,by simp [request,h],by simp [request]⟩
  · exact hp

theorem ysz_outer (hr : r+2 ≤ m) {I J : Object r m} (hl : I.val.card < J.val.card) :
    pairRegion I J ⊆ quad (intercept r m I.val.card) (intercept r m J.val.card)
      2 (intercept r m J.val.card - 2) := by
  rintro ⟨u,v⟩ hp
  change PairProjection I J u v at hp
  have h₁ := pair_distance (by omega) hl hp
  have h₂ := pair_sum hr hl hp
  have hi := pow_step I.property
  have hj := pow_step J.property
  have hA := intercept_pos (by omega : r < m) I.property
  have hB := intercept_pos (by omega : r < m) J.property
  have hy : 0 ≤ intercept r m J.val.card - 2 := by
    have hn : (2:ℝ)^(r+1) < 2^m := pow_lt_pow_right₀ (by norm_num) (by omega)
    unfold intercept
    rw [sub_nonneg,← sub_le_iff_le_add',le_div_iff₀ hj]
    linarith
  have he (K : Object r m) : (2^(r+1)-2^K.val.card)*intercept r m K.val.card =
      2^m+2^(r+1)-2*2^K.val.card := by
    unfold intercept
    rw [mul_add,mul_div_cancel₀ _ (pow_step K.property).ne']
    ring
  obtain ⟨f,hf,rfl,rfl⟩ := hp
  exact inside_quad (b := 2^(r+1)-2^J.val.card) (c := 1)
    hA hB (by norm_num) hy (by linarith) hi zero_lt_one (hf.nonneg _) (hf.nonneg _)
    (by linarith [he I,he J]) (by ring) (by linarith [he I]) (by simpa using h₂)

theorem ysz_iff (hr : r+2 ≤ m) {I J : Object r m} (hl : I.val.card < J.val.card) :
    pairRegion I J = quad (intercept r m I.val.card) (intercept r m J.val.card)
      2 (intercept r m J.val.card - 2) ↔
      (I.val ∪ J.val).card ≤ r+1 ∧ (I.val \ J.val).card ≤ m-r-1 := by
  rw [← pair_corner_iff hr hl]
  constructor
  · intro he
    change (2,intercept r m J.val.card - 2) ∈ pairRegion I J
    rw [he]
    exact subset_convexHull _ _ (by simp)
  · intro hp
    exact Set.Subset.antisymm (ysz_outer hr hl)
      (pair_hull (by omega) (fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)) hp)

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
