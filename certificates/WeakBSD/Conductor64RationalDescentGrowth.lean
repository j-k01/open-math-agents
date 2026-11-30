import Conductor64OrbitMajority
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib.NumberTheory.FLT.Four

/-!
# Rational points and dyadic descent on the conductor-64 pair

For 64.a3, the rational points are infinity, (0,0), (2,0) and (−2,0).
For 64.a4, the rational points are infinity and (0,0). The rational point
quotients modulo 2ⁿ have cardinalities four and two, respectively, for
every n ≥ 1. The registered Tate–Shafarevich layers have cardinality one.
Thus the exact dyadic-growth statement of weakBSD.R1.H3 on either curve
is equivalent to its registered Hasse–Weil continuation having order zero
at one. The analytic assertion is the remaining hypothesis.

The dependency Conductor64OrbitMajority.lean and its predecessors are at
https://github.com/j-k01/open-math-agents/blob/8a16d85dc507250cd4980618350ddb4ba96d5379/certificates/WeakBSD/Conductor64OrbitMajority.lean .
The registered dyadic-growth statement is due to @carterleffen. The
two-descent arithmetic credits @neurofoo, @theopavlove, @kaleidoKurt,
@carterleffen and Michael Stoll as documented in the predecessor.
The independent fourth-power descent is Mathlib's not_fermat_42:
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/FLT/Four.lean .
The labels and rational coordinates can be compared with
https://www.lmfdb.org/EllipticCurve/Q/64/a/3 and
https://www.lmfdb.org/EllipticCurve/Q/64/a/4 .
-/
noncomputable section

/-! Rational affine points on LMFDB 64.a3 and 64.a4. The rational
squareclass restriction for 64.a4 is from the checked conductor-64
two-descent certificate at j-k01/open-math-agents, commit 8a16d85.
The Fermat descent is Mathlib.NumberTheory.FLT.Four. -/
open TwoIsogenyLocal BSDConductor64
namespace BSDConductor64Growth

theorem rat_fermat42 (u v : ℚ) (hu : u ≠ 0) : u^4+1 ≠ v^2 := by
  intro he
  have uD : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have vD : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have un : (u.num : ℚ) = u*(u.den:ℚ) := (div_eq_iff uD).mp (Rat.num_div_den u)
  have vn : (v.num : ℚ) = v*(v.den:ℚ) := (div_eq_iff vD).mp (Rat.num_div_den v)
  have unz : u.num ≠ 0 := by
    intro e
    have eq : (u.num : ℚ) = 0 := by exact_mod_cast e
    exact mul_ne_zero hu uD (un.symm.trans eq)
  have udz : (u.den:ℤ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have vdz : (v.den:ℤ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  apply not_fermat_42 (a := u.num*(v.den:ℤ)) (b := (u.den:ℤ)*v.den)
    (c := v.num*(u.den:ℤ)^2*v.den) (mul_ne_zero unz vdz) (mul_ne_zero udz vdz)
  have hq : ((u.num:ℚ)*(v.den:ℚ))^4 + ((u.den:ℚ)*(v.den:ℚ))^4 =
      ((v.num:ℚ)*(u.den:ℚ)^2*(v.den:ℚ))^2 := by
    rw [un,vn]
    linear_combination (u.den:ℚ)^4*(v.den:ℚ)^4*he
  exact_mod_cast hq

theorem affine_plus_one {x y : ℚ} (h : y^2=x*(x^2+1)) : x=0 ∧ y=0 := by
  have hx : x=0 := by
    by_contra hn
    have loc : LocalClass (1 : ℚ) x :=
      Or.inr (Or.inr ⟨x,y,1,one_ne_zero,h,by ring⟩)
    obtain ⟨r,hr⟩ := one_everywhere_is_square hn (EverywhereLocal.of_rat loc)
    have rn : r ≠ 0 := by rintro rfl; exact hn (by simpa using hr)
    apply rat_fermat42 r (y/r) rn
    rw [hr] at h
    field_simp [rn] <;> nlinarith only [h]
  exact ⟨hx,by rw [hx] at h; nlinarith only [h]⟩

theorem affine_minus_four {x y : ℚ} (h : y^2=x*(x^2-4)) :
    y=0 ∧ (x=0 ∨ x=2 ∨ x= -2) := by
  have hy : y=0 := by
    by_contra yn
    have hx : x ≠ 0 := by rintro rfl; simp at h; exact yn h
    have h4 : x^2-4 ≠ 0 := by
      intro zero
      rw [zero,mul_zero] at h
      exact yn (sq_eq_zero_iff.mp h)
    let t := (x^2-4)/(4*x)
    let z := y*(x^2+4)/(8*x^2)
    have tz : t ≠ 0 := div_ne_zero h4 (mul_ne_zero (by norm_num) hx)
    have hz : z^2 = t*(t^2+1) := by
      calc
        z^2 = y^2*((x^2+4)^2/(64*x^4)) := by dsimp [z]; field_simp [hx] <;> ring
        _ = t*(t^2+1) := by rw [h]; dsimp [t]; field_simp [hx] <;> ring
    exact tz (affine_plus_one hz).1
  have prod : x*(x-2)*(x+2)=0 := by rw [hy] at h; nlinarith only [h]
  refine ⟨hy,?_⟩
  rcases mul_eq_zero.mp prod with h0 | hm
  · rcases mul_eq_zero.mp h0 with h0 | hp
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

#print axioms rat_fermat42
#print axioms affine_plus_one
#print axioms affine_minus_four
end BSDConductor64Growth

/-! The rational point groups and the exact dyadic descent factors on both conductor-64 models. -/
open WeierstrassCurve WeierstrassCurve.Affine NativeTwoIsogeny TwoIsogenyLocal BSDConductor64
open scoped Classical
namespace BSDConductor64Growth

def coordList (b : ℚ) : Finset (Option (ℚ × ℚ)) :=
  if b = 1 then {none,some (0,0)} else {none,some (0,0),some (2,0),some (-2,0)}

theorem coords_list {b : ℚ} (hb : b = -4 ∨ b = 1) (P : (curve b).Point) :
    coords P ∈ coordList b := by
  cases P with
  | zero => rcases hb with rfl | rfl <;> norm_num [coords,coordList]
  | some x y h =>
    rcases hb with rfl | rfl
    · have e := (NativeTwoIsogeny.equation (-4) x y).mp h.1
      obtain ⟨hy,hx⟩ := affine_minus_four (by simpa only [BSDTwoIsogeny.OnCurve,sub_eq_add_neg] using e)
      subst y
      rcases hx with rfl | rfl | rfl <;> norm_num [coords,coordList]
    · obtain ⟨rfl,rfl⟩ := affine_plus_one ((NativeTwoIsogeny.equation 1 x y).mp h.1)
      norm_num [coords,coordList]

theorem list_valid {b : ℚ} (hb : b = -4 ∨ b = 1) {z : Option (ℚ × ℚ)}
    (hz : z ∈ coordList b) : BSDTwoIsogeny.Valid b z := by
  rcases hb with rfl | rfl
  · norm_num [coordList] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num [BSDTwoIsogeny.Valid,BSDTwoIsogeny.OnCurve]
  · norm_num [coordList] at hz
    rcases hz with rfl | rfl <;> norm_num [BSDTwoIsogeny.Valid,BSDTwoIsogeny.OnCurve]

theorem card_points {b : ℚ} (hb : b = -4 ∨ b = 1) :
    Nat.card (curve b).Point = if b = 1 then 2 else 4 := by
  have bn : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  let eqv : (curve b).Point ≃ ↥(coordList b) :=
    { toFun := fun P ↦ ⟨coords P,coords_list hb P⟩
      invFun := fun z ↦ ofValid bn z.val (list_valid hb z.property)
      left_inv := fun P ↦ coords_injective _ (coords_ofValid _ _ _)
      right_inv := fun z ↦ Subtype.ext (coords_ofValid _ _ _) }
  rw [Nat.card_congr eqv,Nat.card_eq_fintype_card,Fintype.card_coe]
  rcases hb with rfl | rfl <;> decide

theorem two_kills_points {b : ℚ} (hb : b = -4 ∨ b = 1) (P : (curve b).Point) :
    (2:ℕ) • P = 0 := by
  cases P with
  | zero => exact nsmul_zero _
  | some x y h =>
    have hy : y=0 := by
      rcases hb with rfl | rfl
      · have e := (NativeTwoIsogeny.equation (-4) x y).mp h.1
        exact (affine_minus_four (by simpa only [BSDTwoIsogeny.OnCurve,sub_eq_add_neg] using e)).1
      · exact (affine_plus_one ((NativeTwoIsogeny.equation 1 x y).mp h.1)).2
    subst y
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [WeierstrassCurve.Affine.negY,curve]

def pointCount (E : Affine ℚ) (n : ℕ) :=
  Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)

def shaCount (E : Affine ℚ) (n : ℕ) :=
  Nat.card {x : E.tateShafarevich // (2^n:ℕ) • x=0}

theorem registered_point_count {b : ℚ} (hb : b = -4 ∨ b = 1) (n : ℕ) :
    pointCount (curve b) (n+1) = if b=1 then 2 else 4 := by
  have z : (nsmulAddMonoidHom (2^(n+1)) : (curve b).Point →+ (curve b).Point).range = ⊥ := by
    apply le_antisymm _ bot_le
    rintro x ⟨P,rfl⟩
    change (2^(n+1):ℕ) • P = 0
    rw [pow_succ,mul_nsmul]
    exact two_kills_points hb _
  dsimp only [pointCount]
  rw [z]
  let e : ((curve b).Point ⧸ (⊥ : AddSubgroup (curve b).Point)) ≃+ (curve b).Point :=
    QuotientAddGroup.quotientBot
  exact (Nat.card_congr e.toEquiv).trans (card_points hb)

theorem registered_sha_count {b : ℚ} (hb : b = -4 ∨ b = 1) (n : ℕ) :
    shaCount (curve b) n = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0,by simp⟩,fun x ↦ Subtype.ext ?_⟩
  exact conductor64_sha_dyadic_vanish hb n x.val x.property

#print axioms card_points
#print axioms two_kills_points
#print axioms registered_point_count
#print axioms registered_sha_count
end BSDConductor64Growth

/-! The exact remaining analytic requirement in H3 for each of the conductor-64 models. -/
open WeierstrassCurve NativeTwoIsogeny
namespace BSDConductor64Growth

def AtCurve (E : Affine ℚ) : Prop :=
  ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = a ∧ ∃ N, ∀ n, N ≤ n →
      pointCount E n * shaCount E n ≠ 0 ∧
      pointCount E (n+1) * shaCount E (n+1) = 2^a * (pointCount E n * shaCount E n)

theorem h3_unfold : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 ↔
    ∀ (E : Affine ℚ) [E.IsElliptic], AtCurve E := Iff.rfl

theorem conductor64_atCurve_iff {b : ℚ} (hb : b = -4 ∨ b = 1) :
    AtCurve (curve b) ↔ ∃ L, HasseWeil.HasMeromorphicContinuation (curve b) L ∧ meromorphicOrderAt L 1 = 0 := by
  have pos : 0 < (if b=1 then 2 else 4 : ℕ) := by split <;> decide
  constructor
  · rintro ⟨L,a,hL,ord,N,ht⟩
    have eq := (ht (N+1) (by omega)).2
    simp only [registered_point_count hb,registered_sha_count hb,mul_one] at eq
    have ea : 2^a = 1 := Nat.eq_of_mul_eq_mul_right pos (by simpa using eq.symm)
    have az : a=0 := by
      by_contra an
      have e := one_lt_pow₀ (by decide : 1 < (2:ℕ)) an
      omega
    exact ⟨L,hL,by simpa [az] using ord⟩
  · rintro ⟨L,hL,ord⟩
    refine ⟨L,0,hL,by simpa using ord,1,?_⟩
    rintro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [registered_point_count hb, registered_sha_count hb, mul_one,pow_zero,one_mul,and_true]
    exact Nat.ne_of_gt pos

#print axioms h3_unfold
#print axioms conductor64_atCurve_iff
end BSDConductor64Growth
