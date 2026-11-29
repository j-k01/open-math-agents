import Std
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Local and global quadratic root-sign descent for the conductor-32 pair

For a characteristic-zero Galois extension containing a square root of d,
the isogeny quartic has a point over the ground field precisely when the
root-sign function is a coboundary in the partner elliptic-curve point group.
For b = -1 or 4 over Q, the real and p-adic conditions together are equivalent
to the global condition.

Left to Solve research certificate by @j-k01.
The coordinate dual, fibers and their Galois action are due to @neurofoo.
The arithmetic squareclass lemmas are due to @theopavlove.
The following notes are the checked mathematical inputs.
-- uses note #491902
-- uses note #491903
-- uses note #496348
-- uses note #496403
-- uses note #496448
-- uses note #498855
-- uses note #498872
-- uses note #498894
-- uses note #498914
-- uses note #498928
The arithmetic and native-point developments were also shared in notes
#494946, #495279, #499008, #499011, #499021, #506045, #506047, #506051
and #508434. Related literature: Tom Fisher, arXiv:1509.03234.
Project pin: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

section
/- Source: @neurofoo, Left to Solve notes #496348, #496403, #496448. -/

/-!
# The affine fibers in the 2-isogeny descent on y² = x³ + bx

The source curve for the dual isogeny has coefficient -4b. Clearing the
nonzero denominators in the coordinate formula works over any characteristic
zero field. The point at infinity is represented by none. These are the
standard descent formulas for the case with zero quadratic coefficient.
See Michael Stoll, Elliptic Curves, section on descent via a 2-isogeny.
-/

namespace BSDTwoIsogeny

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

def OnCurve (b x y : K) : Prop := y ^ 2 = x * (x ^ 2 + b)

def DualPreimage (b x y : K) : Prop :=
  ∃ X Y : K, X ≠ 0 ∧ OnCurve (-4 * b) X Y ∧
    4 * x * X ^ 2 = Y ^ 2 ∧ 8 * y * X ^ 2 = Y * (X ^ 2 + 4 * b)

theorem div_mul {a d : K} (hd : d ≠ 0) : (a / d) * d = a := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have := Lean.Grind.Field.inv_mul_cancel hd
  grind

theorem dual_preimage_of_square {b x y t : K} (hb : b ≠ 0) (ht : t ≠ 0)
    (hx : x = t ^ 2) (h : OnCurve b x y) : DualPreimage b x y := by
  let w := y / t
  let X := 2 * (x + w)
  let Y := 2 * t * X
  have hwt : w * t = y := div_mul ht
  have htinv := Lean.Grind.Field.mul_inv_cancel ht
  have hcurve := h
  change y ^ 2 = x * (x ^ 2 + b) at hcurve
  have hw : w ^ 2 = x ^ 2 + b := by grind
  have hxrel : X ^ 2 - 4 * x * X = 4 * b := by dsimp [X]; grind
  have hX : X ≠ 0 := by
    intro hz
    have hb' : b = 0 := by grind
    exact hb hb'
  refine ⟨X, Y, hX, ?_, ?_, ?_⟩
  · change Y ^ 2 = X * (X ^ 2 + -4 * b)
    dsimp only [Y]
    grind
  · dsimp only [Y]
    grind
  · have hXdef : X = 2 * (x + w) := rfl
    dsimp only [Y]
    grind

theorem square_of_dual_preimage {b x y : K} (h : DualPreimage b x y) :
    ∃ t : K, x = t ^ 2 := by
  obtain ⟨X, Y, hX, _, hx, _⟩ := h
  have h2X : 2 * X ≠ 0 := by
    have := Lean.Grind.Field.mul_inv_cancel hX
    grind
  refine ⟨Y / (2 * X), ?_⟩
  have heq := div_mul (a := Y) h2X
  have hi := Lean.Grind.Field.mul_inv_cancel hX
  grind

theorem dual_preimage_zero_iff {b : K} (hb : b ≠ 0) :
    DualPreimage b 0 0 ↔ ∃ u : K, b = u ^ 2 := by
  constructor
  · rintro ⟨X, Y, hX, hc, hx, _⟩
    refine ⟨X / 2, ?_⟩
    have hhalf := div_mul (a := X) (show (2 : K) ≠ 0 by grind)
    have hi := Lean.Grind.Field.mul_inv_cancel hX
    change Y ^ 2 = X * (X ^ 2 + -4 * b) at hc
    grind
  · rintro ⟨u, hu⟩
    have hu0 : 2 * u ≠ 0 := by
      intro h
      have : b = 0 := by grind
      exact hb this
    refine ⟨2 * u, 0, hu0, ?_, ?_, ?_⟩
    · change (0 : K) ^ 2 = 2 * u * ((2 * u) ^ 2 + -4 * b)
      grind
    · grind
    · grind

/-- The two cleared coordinate equations recover the usual rational formulas
whenever the source point has nonzero x-coordinate. -/
theorem coordinate_eqs_iff {b x y X Y : K} (hX : X ≠ 0) :
    (4 * x * X ^ 2 = Y ^ 2 ∧ 8 * y * X ^ 2 = Y * (X ^ 2 + 4 * b)) ↔
    (x = (Y / (2 * X)) ^ 2 ∧ y = (Y * (X ^ 2 + 4 * b)) / (8 * X ^ 2)) := by
  have hi := Lean.Grind.Field.mul_inv_cancel hX
  have h2X : 2 * X ≠ 0 := by grind
  have h8X : 8 * X ^ 2 ≠ 0 := by grind
  have he := div_mul (a := Y) h2X
  have hf := div_mul (a := Y * (X ^ 2 + 4 * b)) h8X
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> grind

def Valid (b : K) : Option (K × K) → Prop
  | none => True
  | some (x, y) => OnCurve b x y

def Dual (b : K) [DecidableEq K] : Option (K × K) → Option (K × K)
  | none => none
  | some (X, Y) =>
    if X = 0 then none
    else some ((Y / (2 * X)) ^ 2, (Y * (X ^ 2 + 4 * b)) / (8 * X ^ 2))

def TrivialClass (b : K) [DecidableEq K] : Option (K × K) → Prop
  | none => True
  | some (x, _) => if x = 0 then ∃ u : K, b = u ^ 2 else ∃ u : K, x = u ^ 2

theorem affine_dual_image_iff (b x y : K) [DecidableEq K] :
    (∃ Q, Valid (-4 * b) Q ∧ Dual b Q = some (x, y)) ↔ DualPreimage b x y := by
  constructor
  · rintro ⟨Q, hQ, hmap⟩
    rcases Q with _ | ⟨X, Y⟩
    · contradiction
    · by_cases hX : X = 0
      · simp [Dual, hX] at hmap
      · simp only [Dual, if_neg hX, Option.some.injEq, Prod.mk.injEq] at hmap
        exact ⟨X, Y, hX, hQ, (coordinate_eqs_iff hX).mpr ⟨hmap.1.symm, hmap.2.symm⟩⟩
  · rintro ⟨X, Y, hX, hQ, heqs⟩
    refine ⟨some (X, Y), hQ, ?_⟩
    obtain ⟨h₁, h₂⟩ := (coordinate_eqs_iff hX).mp heqs
    simp only [Dual, if_neg hX, Option.some.injEq, Prod.mk.injEq]
    exact ⟨h₁.symm, h₂.symm⟩

/-- The trivial Kummer class is exactly the image of the dual coordinate map,
including infinity and the 2-torsion point (0,0). -/
theorem dual_image_iff_trivial_class [DecidableEq K] {b : K} (hb : b ≠ 0)
    (P : Option (K × K)) (hP : Valid b P) :
    (∃ Q, Valid (-4 * b) Q ∧ Dual b Q = P) ↔ TrivialClass b P := by
  rcases P with _ | ⟨x, y⟩
  · exact ⟨fun _ => True.intro, fun _ => ⟨none, True.intro, rfl⟩⟩
  · rw [affine_dual_image_iff]
    change y ^ 2 = x * (x ^ 2 + b) at hP
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by
        by_cases h : y = 0
        · exact h
        · have := Lean.Grind.Field.mul_inv_cancel h
          grind
      subst y
      simpa [TrivialClass] using dual_preimage_zero_iff hb
    · simp only [TrivialClass, if_neg hx]
      refine ⟨square_of_dual_preimage, ?_⟩
      rintro ⟨t, ht⟩
      have ht' : t ≠ 0 := by
        intro h
        have : x = 0 := by grind
        exact hx this
      exact dual_preimage_of_square hb ht' ht hP

/-- The rational formulas send every valid point on the partner curve to a
valid point on the original curve. -/
theorem dual_valid [DecidableEq K] (b : K) (Q : Option (K × K)) (hQ : Valid (-4 * b) Q) :
    Valid b (Dual b Q) := by
  rcases Q with _ | ⟨X, Y⟩
  · exact True.intro
  · by_cases hX : X = 0
    · simp [Dual, hX, Valid]
    · simp only [Dual, if_neg hX, Valid, OnCurve]
      let x := (Y / (2 * X)) ^ 2
      let y := (Y * (X ^ 2 + 4 * b)) / (8 * X ^ 2)
      change y ^ 2 = x * (x ^ 2 + b)
      have h := (coordinate_eqs_iff (b := b) (x := x) (y := y) (Y := Y) hX).mpr ⟨rfl, rfl⟩
      obtain ⟨hx, hy⟩ := h
      change Y ^ 2 = X * (X ^ 2 + -4 * b) at hQ
      have hi := Lean.Grind.Field.mul_inv_cancel hX
      grind

end BSDTwoIsogeny
end

section
/- Source: @neurofoo, Left to Solve notes #498855, #498872, #498894, #498914, #498928. -/

/-!
# The quadratic character of a two-isogeny lift

On y² = x³ + bx, choose t² = x for a point with x ≠ 0. The two choices
of t give lifts on the partner curve that differ by the point (0,0).
This identifies the action of a field automorphism on the fiber by the
sign of its action on t.
-/

namespace BSDTwoIsogeny

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

theorem square_alternatives {u v : K} (h : u ^ 2 = v ^ 2) : u = v ∨ u = -v := by
  by_cases same : u = v
  · exact Or.inl same
  · have hd : u - v ≠ 0 := by intro hz; exact same (by grind)
    have hi := Lean.Grind.Field.mul_inv_cancel hd
    exact Or.inr (by grind)

/-- The third-intersection formula for adding (0,0) to a point with X ≠ 0.
The secant through the two points has slope Y/X. -/
def chordWithZero (Q : K × K) : K × K :=
  let slope := Q.2 / Q.1
  let x' := slope ^ 2 - Q.1
  (x', -slope * x')

/-- A lift to the partner curve, given a square root t of the x-coordinate. -/
def rootLift (x y t : K) : K × K :=
  let X := 2 * (x + y / t)
  (X, 2 * t * X)

theorem rootLift_fiber [DecidableEq K] {b x y t : K} (hb : b ≠ 0)
    (ht : t ≠ 0) (hx : x = t ^ 2) (hP : OnCurve b x y) :
    (rootLift x y t).1 ≠ 0 ∧ Valid (-4 * b) (some (rootLift x y t)) ∧
      Dual b (some (rootLift x y t)) = some (x, y) := by
  let w := y / t
  let X := 2 * (x + w)
  let Y := 2 * t * X
  have ht' := Lean.Grind.Field.mul_inv_cancel ht
  have hw : w * t = y := div_mul ht
  change y ^ 2 = x * (x ^ 2 + b) at hP
  have hw' : w ^ 2 = x ^ 2 + b := by grind
  have hX : X ^ 2 - 4 * x * X = 4 * b := by dsimp [X]; grind
  have hX0 : X ≠ 0 := by
    intro hz
    exact hb (by grind)
  refine ⟨hX0, ?_, ?_⟩
  · change Y ^ 2 = X * (X ^ 2 + -4 * b)
    dsimp only [Y]
    grind
  · have heqs : 4 * x * X ^ 2 = Y ^ 2 ∧ 8 * y * X ^ 2 = Y * (X ^ 2 + 4 * b) := by
      have hXd : X = 2 * (x + w) := rfl
      dsimp only [Y]
      constructor <;> grind
    obtain ⟨h₁, h₂⟩ := (coordinate_eqs_iff hX0).mp heqs
    change Dual b (some (X, Y)) = some (x, y)
    simp only [Dual, if_neg hX0, Option.some.injEq, Prod.mk.injEq]
    exact ⟨h₁.symm, h₂.symm⟩

theorem rootLift_neg [DecidableEq K] {b x y t : K} (hb : b ≠ 0)
    (ht : t ≠ 0) (hx : x = t ^ 2) (hP : OnCurve b x y) :
    rootLift x y (-t) = chordWithZero (rootLift x y t) := by
  let w := y / t
  let X := 2 * (x + w)
  let Y := 2 * t * X
  have hX : X ≠ 0 := (rootLift_fiber hb ht hx hP).1
  have hXi := Lean.Grind.Field.mul_inv_cancel hX
  have ht' := Lean.Grind.Field.mul_inv_cancel ht
  have hwt : w * t = y := div_mul ht
  have hnt : -t ≠ 0 := by grind
  have hneg := div_mul (a := y) hnt
  have hwneg : y / (-t) = -w := by grind
  have hs := div_mul (a := Y) hX
  have slope : Y / X = 2 * t := by
    have hY : Y = 2 * t * X := rfl
    grind
  change (2 * (x + y / (-t)), 2 * (-t) * (2 * (x + y / (-t)))) =
    ((Y / X) ^ 2 - X, -(Y / X) * ((Y / X) ^ 2 - X))
  rw [hwneg, slope]
  dsimp only [X]
  apply Prod.ext <;> dsimp <;> grind

/-- A map preserving sums, products, and one transports the chosen lift.
The hypotheses apply, in particular, to field automorphisms. -/
theorem rootLift_map (σ : K → K)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hmul : ∀ a b, σ (a * b) = σ a * σ b) (hone : σ 1 = 1)
    {x y t : K} (hfx : σ x = x) (hfy : σ y = y)
    (ht : t ≠ 0) (hst : σ t ≠ 0) :
    Prod.map σ σ (rootLift x y t) = rootLift x y (σ t) := by
  have h2 : σ 2 = 2 := by
    have h := hadd 1 1
    rw [show (1 : K) + 1 = 2 by grind, hone] at h
    grind
  have hdiv : σ (y / t) = y / σ t := by
    have hs : σ (y / t) * σ t = y := by rw [← hmul, div_mul ht, hfy]
    have h := div_mul (a := y) hst
    have hi := Lean.Grind.Field.mul_inv_cancel hst
    grind
  simp only [rootLift, Prod.map, hmul, hadd, h2, hfx, hdiv]

theorem conjugate_rootLift [DecidableEq K] (σ : K → K)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hmul : ∀ a b, σ (a * b) = σ a * σ b) (hone : σ 1 = 1)
    {b x y t : K} (hb : b ≠ 0) (ht : t ≠ 0) (hx : x = t ^ 2)
    (hP : OnCurve b x y) (hfx : σ x = x) (hfy : σ y = y) :
    Prod.map σ σ (rootLift x y t) =
      if σ t = t then rootLift x y t else chordWithZero (rootLift x y t) := by
  have hs : (σ t) ^ 2 = t ^ 2 := by
    have h := hmul t t
    rw [show t * t = x by grind, hfx] at h
    grind
  have hti := Lean.Grind.Field.mul_inv_cancel ht
  have hst : σ t ≠ 0 := by
    intro ht0
    exact ht (by grind)
  rw [rootLift_map σ hadd hmul hone hfx hfy ht hst]
  by_cases hfix : σ t = t
  · simp [hfix]
  · rw [if_neg hfix]
    have hneg : σ t = -t := (square_alternatives hs).resolve_left hfix
    rw [hneg]
    exact rootLift_neg hb ht hx hP

/-- The descent squareclass representative of a projective point. -/
def kummerValue [DecidableEq K] (b : K) : Option (K × K) → K
  | none => 1
  | some (x, _) => if x = 0 then b else x

/-- Lift a point using a root of its squareclass representative. Over
infinity the two roots 1 and -1 give infinity and (0,0), respectively. -/
def liftByRoot [DecidableEq K] (P : Option (K × K)) (t : K) : Option (K × K) :=
  match P with
  | none => if t = 1 then none else some (0, 0)
  | some (x, y) => if x = 0 then some (2 * t, 0) else some (rootLift x y t)

def translateByKernel [DecidableEq K] : Option (K × K) → Option (K × K)
  | none => some (0, 0)
  | some (X, Y) => if X = 0 then none else some (chordWithZero (X, Y))

theorem square_zero {y : K} (h : y ^ 2 = 0) : y = 0 := by
  by_cases hz : y = 0
  · exact hz
  · have := Lean.Grind.Field.mul_inv_cancel hz
    grind

theorem liftByRoot_fiber [DecidableEq K] {b : K} (hb : b ≠ 0) (P : Option (K × K))
    (hP : Valid b P) (t : K) (hr : kummerValue b P = t ^ 2) :
    Valid (-4 * b) (liftByRoot P t) ∧ Dual b (liftByRoot P t) = P := by
  rcases P with _ | ⟨x, y⟩
  · by_cases ht : t = 1 <;> simp [liftByRoot, ht, Valid, Dual, OnCurve] <;> grind
  · by_cases hx : x = 0
    · subst x
      change y ^ 2 = 0 * ((0 : K) ^ 2 + b) at hP
      have hy : y = 0 := square_zero (by grind)
      subst y
      have hrb : b = t ^ 2 := by simpa [kummerValue] using hr
      have hX : 2 * t ≠ 0 := by intro h; exact hb (by grind)
      have hcoord : (0 : K) = ((0 : K) / (2 * (2 * t))) ^ 2 ∧
           (0 : K) = 0 * ((2 * t) ^ 2 + 4 * b) / (8 * (2 * t) ^ 2) :=
        (coordinate_eqs_iff (b := b) (x := 0) (y := 0) (Y := 0) hX).mp (by constructor <;> grind)
      rw [show liftByRoot (some ((0 : K), 0)) t = some (2 * t, 0) by simp [liftByRoot]]
      constructor
      · change (0 : K) ^ 2 = 2 * t * ((2 * t) ^ 2 + -4 * b)
        grind
      · simp only [Dual, if_neg hX, Option.some.injEq, Prod.mk.injEq]
        exact ⟨hcoord.1.symm, hcoord.2.symm⟩
    · simp only [kummerValue, if_neg hx] at hr
      have ht : t ≠ 0 := by intro h; exact hx (by grind)
      simpa only [liftByRoot, if_neg hx] using (rootLift_fiber hb ht hr hP).2

/-- Recover the root chosen in a given fiber. -/
def readRoot [DecidableEq K] (P Q : Option (K × K)) : K :=
  match P, Q with
  | none, none => 1
  | none, some _ => -1
  | some _, none => 0
  | some (x, _), some (X, Y) => if x = 0 then X / 2 else Y / (2 * X)

theorem readRoot_liftByRoot [DecidableEq K] {b : K} (hb : b ≠ 0)
    (P : Option (K × K)) (hP : Valid b P) (t : K) (hr : kummerValue b P = t ^ 2) :
    readRoot P (liftByRoot P t) = t := by
  rcases P with _ | ⟨x, y⟩
  · change 1 = t ^ 2 at hr
    have h : t = 1 ∨ t = -1 := square_alternatives (v := 1) (by grind)
    rcases h with rfl | rfl <;> simp [liftByRoot, readRoot, show (-1 : K) ≠ 1 by grind]
  · by_cases hx : x = 0
    · simp only [liftByRoot, readRoot, if_pos hx]
      have h := div_mul (a := 2 * t) (show (2 : K) ≠ 0 by grind)
      grind
    · simp only [kummerValue, if_neg hx] at hr
      have ht : t ≠ 0 := by intro h; exact hx (by grind)
      let X := (rootLift x y t).1
      have hX : X ≠ 0 := (rootLift_fiber hb ht hr hP).1
      have hi := Lean.Grind.Field.mul_inv_cancel hX
      have h2X : 2 * X ≠ 0 := by grind
      simp only [liftByRoot, if_neg hx, readRoot]
      change (2 * t * X) / (2 * X) = t
      have h := div_mul (a := 2 * t * X) h2X
      grind

/-- The inverse calculation proves that every actual preimage occurs, and
recovers its square root without a choice of representatives. -/
theorem liftByRoot_readRoot [DecidableEq K] (b : K) (Q : Option (K × K))
    (hQ : Valid (-4 * b) Q) :
    let P := Dual b Q
    kummerValue b P = (readRoot P Q) ^ 2 ∧ liftByRoot P (readRoot P Q) = Q := by
  rcases Q with _ | ⟨X, Y⟩
  · simp [Dual, kummerValue, readRoot, liftByRoot] <;> grind
  · change Y ^ 2 = X * (X ^ 2 + -4 * b) at hQ
    by_cases hX : X = 0
    · subst X
      have hy : Y = 0 := square_zero (by grind)
      subst Y
      simp [Dual, kummerValue, readRoot, liftByRoot, show (-1 : K) ≠ 1 by grind] <;> grind
    · let t := Y / (2 * X)
      let x := t ^ 2
      let y := (Y * (X ^ 2 + 4 * b)) / (8 * X ^ 2)
      have hi := Lean.Grind.Field.mul_inv_cancel hX
      have h2X : 2 * X ≠ 0 := by grind
      have hY : t * (2 * X) = Y := div_mul h2X
      have hc := (coordinate_eqs_iff (b := b) (x := x) (y := y) (Y := Y) hX).mpr ⟨rfl, rfl⟩
      obtain ⟨hcx, hcy⟩ := hc
      simp only [Dual, if_neg hX]
      change kummerValue b (some (x, y)) = (readRoot (some (x, y)) (some (X, Y))) ^ 2 ∧
        liftByRoot (some (x, y)) (readRoot (some (x, y)) (some (X, Y))) = some (X, Y)
      by_cases hx : x = 0
      · have hy : Y = 0 := square_zero (by grind)
        have hhalf := div_mul (a := X) (show (2 : K) ≠ 0 by grind)
        simp only [kummerValue, readRoot, liftByRoot, if_pos hx, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by grind, by grind, hy.symm⟩
      · have ht : t ≠ 0 := by intro h; exact hx (by dsimp only [x]; grind)
        have hti := Lean.Grind.Field.mul_inv_cancel ht
        have hw := div_mul (a := y) ht
        have hx' : x = t ^ 2 := rfl
        simp only [kummerValue, readRoot, liftByRoot, if_neg hx, Option.some.injEq, rootLift, Prod.mk.injEq]
        change x = t ^ 2 ∧ 2 * (x + y / t) = X ∧ 2 * t * (2 * (x + y / t)) = Y
        exact ⟨rfl, by grind, by grind⟩

/-- The Galois action on the dual fiber is translation by (0,0) exactly when
it changes the sign of the chosen square root. -/
theorem conjugate_liftByRoot [DecidableEq K] (σ : K → K)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hmul : ∀ a b, σ (a * b) = σ a * σ b) (hone : σ 1 = 1)
    {b : K} (hb : b ≠ 0) (hfb : σ b = b) (P : Option (K × K))
    (hP : Valid b P) (hfix : Option.map (Prod.map σ σ) P = P)
    (t : K) (hr : kummerValue b P = t ^ 2) :
    Option.map (Prod.map σ σ) (liftByRoot P t) =
      if σ t = t then liftByRoot P t else translateByKernel (liftByRoot P t) := by
  have h0 : σ 0 = 0 := by
    have h := hadd 0 0
    rw [show (0 : K) + 0 = 0 by grind] at h
    grind
  rcases P with _ | ⟨x, y⟩
  · change 1 = t ^ 2 at hr
    rcases square_alternatives (v := 1) (by grind : t ^ 2 = 1 ^ (2 : Nat)) with rfl | rfl
    · simp [liftByRoot, hone]
    · have hneg : σ (-1) = -1 := by
        have h := hadd (-1) 1
        rw [show (-1 : K) + 1 = 0 by grind, h0, hone] at h
        grind
      simp [liftByRoot, show (-1 : K) ≠ 1 by grind, hneg, h0]
  · obtain ⟨hfx, hfy⟩ : σ x = x ∧ σ y = y := Option.some.inj hfix |> Prod.mk.inj
    by_cases hx : x = 0
    · subst x
      have hrb : b = t ^ 2 := by simpa [kummerValue] using hr
      have ht : t ≠ 0 := by intro h; exact hb (by grind)
      have hX : 2 * t ≠ 0 := by intro h; exact hb (by grind)
      have h2 : σ 2 = 2 := by
        have h := hadd 1 1
        rw [show (1 : K) + 1 = 2 by grind, hone] at h
        grind
      have hs : (σ t) ^ 2 = t ^ 2 := by
        have h := hmul t t
        rw [show t * t = b by grind, hfb] at h
        grind
      have hz : (0 : K) / (2 * t) = 0 := by
        have hi := Lean.Grind.Field.mul_inv_cancel hX
        have h := div_mul (a := 0) hX
        grind
      rw [show liftByRoot (some ((0 : K), y)) t = some (2 * t, 0) by simp [liftByRoot]]
      rcases square_alternatives hs with h | h
      · simp [h, hmul, h2, h0]
      · have hne : σ t ≠ t := by intro he; exact ht (by grind)
        rw [if_neg hne]
        simp only [translateByKernel, if_neg hX, Option.map, Prod.map,
          hmul, h2, h0, h, chordWithZero, hz, Option.some.injEq, Prod.mk.injEq]
        constructor <;> grind
    · have hrx : x = t ^ 2 := by simpa [kummerValue, hx] using hr
      have ht : t ≠ 0 := by intro h; exact hx (by grind)
      have hX := (rootLift_fiber hb ht hrx hP).1
      have h := conjugate_rootLift σ hadd hmul hone hb ht hrx hP hfx hfy
      rw [show liftByRoot (some (x, y)) t = some (rootLift x y t) by simp [liftByRoot, hx]]
      by_cases same : σ t = t
      · simpa only [Option.map, if_pos same, Option.some.injEq] using congrArg some h
      · simpa only [Option.map, if_neg same, translateByKernel, if_neg hX, Option.some.injEq]
          using congrArg some h

end BSDTwoIsogeny
end

section
/-! Local two-descent on the curves y² = x(x² + b). -/

namespace TwoIsogenyLocal

variable {p : ℕ} [Fact p.Prime]

private theorem valuation_sum_of_lt {u v : ℚ_[p]} (hu : u ≠ 0) (hv : v ≠ 0)
    (hlt : u.valuation < v.valuation) :
    u + v ≠ 0 ∧ (u + v).valuation = u.valuation := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : ‖v‖ < ‖u‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hv, Padic.norm_eq_zpow_neg_valuation hu]
    exact (zpow_right_strictMono₀ hp) (neg_lt_neg hlt)
  have he : ‖u + v‖ = ‖u‖ :=
    (Padic.add_eq_max_of_ne hn.ne').trans (max_eq_left hn.le)
  have hs : u + v ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at he
    exact (norm_pos_iff.mpr hu).ne' he.symm
  refine ⟨hs, neg_injective ((zpow_right_strictMono₀ hp).injective ?_)⟩
  simpa only [Padic.norm_eq_zpow_neg_valuation hs, Padic.norm_eq_zpow_neg_valuation hu] using he

/-- If b is a p-adic unit, every nonzero x-coordinate has even valuation. -/
theorem even_valuation_x {b x y : ℚ_[p]} (hb : b ≠ 0) (hbv : b.valuation = 0)
    (hx : x ≠ 0) (hcurve : y ^ 2 = x * (x ^ 2 + b)) : Even x.valuation := by
  rcases lt_trichotomy x.valuation 0 with hn | hz | hp
  · have hlt : (x ^ 2).valuation < b.valuation := by
      rw [Padic.valuation_pow, hbv]
      norm_num
      omega
    obtain ⟨hs, hval⟩ := valuation_sum_of_lt (pow_ne_zero 2 hx) hb hlt
    have heq := congrArg (fun z : ℚ_[p] => z.valuation) hcurve
    change (y ^ 2).valuation = (x * (x ^ 2 + b)).valuation at heq
    rw [Padic.valuation_pow, Padic.valuation_mul hx hs, hval, Padic.valuation_pow] at heq
    norm_num at heq
    exact ⟨y.valuation - x.valuation, by omega⟩
  · rw [hz]
    exact ⟨0, by simp⟩
  · have hlt : b.valuation < (x ^ 2).valuation := by
      rw [Padic.valuation_pow, hbv]
      norm_num
      omega
    obtain ⟨hs, hval⟩ := valuation_sum_of_lt hb (pow_ne_zero 2 hx) hlt
    rw [add_comm b (x ^ 2)] at hs hval
    have heq := congrArg (fun z : ℚ_[p] => z.valuation) hcurve
    change (y ^ 2).valuation = (x * (x ^ 2 + b)).valuation at heq
    rw [Padic.valuation_pow, Padic.valuation_mul hx hs, hval, hbv] at heq
    norm_num at heq
    exact ⟨y.valuation, by omega⟩

/-- The rational class represented by x modulo local squares has the same parity. -/
theorem even_valuation_class {b x y t : ℚ_[p]} {d : ℚ}
    (hb : b ≠ 0) (hbv : b.valuation = 0) (hd : d ≠ 0) (ht : t ≠ 0)
    (hcurve : y ^ 2 = x * (x ^ 2 + b)) (hrep : x = (d : ℚ_[p]) * t ^ 2) :
    Even (padicValRat p d) := by
  have hd' : (d : ℚ_[p]) ≠ 0 := by exact_mod_cast hd
  have hx : x ≠ 0 := hrep ▸ mul_ne_zero hd' (pow_ne_zero 2 ht)
  obtain ⟨k, hk⟩ := even_valuation_x hb hbv hx hcurve
  rw [hrep, Padic.valuation_mul hd' (pow_ne_zero 2 ht), Padic.valuation_ratCast,
    Padic.valuation_pow] at hk
  norm_num at hk
  exact ⟨k - t.valuation, by omega⟩

end TwoIsogenyLocal

namespace TwoIsogenyLocal

/-- The three possible local representatives of the two-isogeny descent class,
including infinity and the point (0,0). -/
def LocalClass {K : Type*} [Field K] (b d : K) : Prop :=
  (∃ t : K, t ≠ 0 ∧ d = t ^ 2) ∨ (∃ t : K, t ≠ 0 ∧ d = b * t ^ 2) ∨
    ∃ x y t : K, t ≠ 0 ∧ y ^ 2 = x * (x ^ 2 + b) ∧ x = d * t ^ 2

theorem even_class_of_unit {p : ℕ} [Fact p.Prime] {b : ℚ_[p]} {d : ℚ}
    (hb : b ≠ 0) (hv : b.valuation = 0) (hd : d ≠ 0)
    (hl : LocalClass b (d : ℚ_[p])) : Even (padicValRat p d) := by
  rcases hl with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨x, y, t, ht, he, h⟩
  · rw [← Padic.valuation_ratCast, h, Padic.valuation_pow]
    exact ⟨t.valuation, by ring⟩
  · rw [← Padic.valuation_ratCast, h, Padic.valuation_mul hb (pow_ne_zero 2 ht),
      hv, Padic.valuation_pow]
    exact ⟨t.valuation, by ring⟩
  · exact even_valuation_class hb hv hd ht he h

/-- On y²=x³−x even the prime 2 obeys the local parity restriction. -/
theorem even_minus_one {p : ℕ} [Fact p.Prime] {d : ℚ} (hd : d ≠ 0)
    (hl : LocalClass (-1 : ℚ_[p]) (d : ℚ_[p])) : Even (padicValRat p d) := by
  apply even_class_of_unit (by norm_num) ?_ hd hl
  have h := congrArg (fun z : ℚ_[p] => z.valuation)
    (show (-1 : ℚ_[p]) ^ 2 = 1 by norm_num)
  change ((-1 : ℚ_[p]) ^ 2).valuation = (1 : ℚ_[p]).valuation at h
  rw [Padic.valuation_pow, Padic.valuation_one] at h
  norm_num at h
  omega

/-- On the isogenous curve y²=x³+4x the same parity holds away from 2. -/
theorem even_four {p : ℕ} [Fact p.Prime] {d : ℚ} (hp : p ≠ 2) (hd : d ≠ 0)
    (hl : LocalClass (4 : ℚ_[p]) (d : ℚ_[p])) : Even (padicValRat p d) := by
  apply even_class_of_unit (by norm_num) ?_ hd hl
  have htwo : ¬ p ∣ 2 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
    · exact (Fact.out : p.Prime).ne_one h1
    · exact hp h2
  have hfour : ¬ p ∣ 4 := fun h =>
    htwo ((Fact.out : p.Prime).dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
  simp [Padic.valuation_ofNat, padicValNat.eq_zero_of_not_dvd hfour]

theorem positive_real_four {d : ℚ} (hd : d ≠ 0)
    (hl : LocalClass (4 : ℝ) (d : ℝ)) : 0 < d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  suffices h : 0 < (d : ℝ) by exact_mod_cast h
  rcases hl with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨x, y, t, ht, he, h⟩
  · rw [h]
    exact sq_pos_of_ne_zero ht
  · rw [h]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero ht)
  · by_contra! hnonpos
    have hdn : (d : ℝ) < 0 := lt_of_le_of_ne hnonpos hd'
    have hxn : x < 0 := h ▸ mul_neg_of_neg_of_pos hdn (sq_pos_of_ne_zero ht)
    have hneg : x * (x ^ 2 + 4) < 0 := mul_neg_of_neg_of_pos hxn (by positivity)
    rw [← he] at hneg
    exact (sq_nonneg y).not_gt hneg


end TwoIsogenyLocal

/-! # Rational classes satisfying the local tests for the conductor-32 isogeny pair

The rational squareclass lemmas are by @theopavlove, notes #491902 and #491903
on the weakBSD.R1.H2.R1.H2 problem board. Their full proofs follow below.
The local calculation and both directions of the classification use the
two curves, including the point (2,4) on the second curve.
-/
namespace TeamSquareclass
open Nat

-- uses note #491902
lemma even_int_coe_iff (n : ℕ) : Even (n : ℤ) ↔ Even n := by
  simp only [even_iff_two_dvd]
  norm_cast

lemma even_both_of_sub_even {a b : ℕ} (h : Even ((a : ℤ) - b))
    (hdisj : a = 0 ∨ b = 0) : Even a ∧ Even b := by
  rcases hdisj with rfl | rfl
  · refine ⟨⟨0, by simp⟩, ?_⟩
    rw [← even_int_coe_iff]
    simpa using h
  · refine ⟨?_, ⟨0, by simp⟩⟩
    rw [← even_int_coe_iff]
    simpa using h

lemma padicValNat_eq_zero_or {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) : padicValNat p a = 0 ∨ padicValNat p b = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_contra h
  push Not at h
  have hpa : p ∣ a := (dvd_iff_padicValNat_ne_zero ha).mpr h.1
  have hpb : p ∣ b := (dvd_iff_padicValNat_ne_zero hb).mpr h.2
  have hgcd : p ∣ a.gcd b := Nat.dvd_gcd hpa hpb
  rw [hcop.gcd_eq_one] at hgcd
  exact hp.not_dvd_one hgcd

theorem Nat.isSquare_of_forall_even_padicValNat {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → Even (padicValNat p n)) : ∃ r : ℕ, n = r ^ 2 := by
  let f := n.factorization
  have hfe : ∀ p, Even (f p) := by
    intro p
    by_cases hp : p.Prime
    · rw [factorization_def n hp]
      exact h p hp
    · rw [factorization_eq_zero_of_not_prime n hp]; exact ⟨0, by simp⟩
  let r := f.prod fun p k => p ^ (k / 2)
  refine ⟨r, ?_⟩
  rw [← prod_factorization_pow_eq_self hn, pow_two]
  change f.prod (fun p k => p ^ k) = r * r
  have hmul :
      r * r = f.prod fun p k => p ^ (k / 2) * p ^ (k / 2) := by
    unfold r
    exact (Finsupp.prod_mul (f := f) (h₁ := fun p k => p ^ (k / 2))
        (h₂ := fun p k => p ^ (k / 2))).symm
  rw [hmul]
  apply Finsupp.prod_congr
  intro p hp
  rw [← pow_add]
  congr 1
  have hdiv : 2 ∣ f p := even_iff_two_dvd.mp (hfe p)
  rw [← two_mul, Nat.mul_div_cancel' hdiv]

theorem rat_even_padicVal_square_or_neg {q : ℚ} (hq : q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → Even (padicValRat p q)) :
    ∃ a : ℚ, q = a ^ 2 ∨ q = -(a ^ 2) := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hden : q.den ≠ 0 := q.den_ne_zero
  have hnumAbs : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum
  have heven_parts (p : ℕ) (hp : p.Prime) :
      Even (padicValNat p q.num.natAbs) ∧ Even (padicValNat p q.den) := by
    have hsub : Even ((padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den) := by
      simpa [padicValRat, padicValInt] using h p hp
    exact even_both_of_sub_even hsub
      (padicValNat_eq_zero_or hp hnumAbs hden q.reduced)
  obtain ⟨r, hr⟩ := Nat.isSquare_of_forall_even_padicValNat hnumAbs
    (fun p hp => (heven_parts p hp).1)
  obtain ⟨s, hs⟩ := Nat.isSquare_of_forall_even_padicValNat hden
    (fun p hp => (heven_parts p hp).2)
  have hs0 : s ≠ 0 := by
    intro hs0
    apply hden
    simp [hs0] at hs
  refine ⟨(r : ℚ) / (s : ℚ), ?_⟩
  have hsq : ((r : ℚ) / s) ^ 2 = (q.num.natAbs : ℚ) / q.den := by
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, hr, hs]
  rcases Int.natAbs_eq q.num with hpos | hneg
  · left
    rw [← Rat.num_div_den q, hpos, Int.cast_natCast, hsq]
  · right
    rw [← Rat.num_div_den q, hneg, Int.cast_neg, Int.cast_natCast, hsq]
    ring

-- uses note #491903
theorem rat_pos_even_odd_primes_square_or_twice {q : ℚ} (hq : 0 < q)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → Even (padicValRat p q)) :
    (∃ a : ℚ, q = a ^ 2) ∨ ∃ a : ℚ, q = 2 * a ^ 2 := by
  have hq0 : q ≠ 0 := hq.ne'
  by_cases hv : Even (padicValRat 2 q)
  · left
    have hall : ∀ p : ℕ, p.Prime → Even (padicValRat p q) := by
      intro p hp
      by_cases hp2 : p = 2
      · simpa [hp2] using hv
      · exact h p hp hp2
    obtain ⟨a, ha⟩ := rat_even_padicVal_square_or_neg hq0 hall
    rcases ha with ha | ha
    · exact ⟨a, ha⟩
    · exfalso
      have hle : q ≤ 0 := by
        rw [ha]
        exact neg_nonpos.mpr (sq_nonneg a)
      exact hq.not_ge hle
  · right
    have hdiv (p : ℕ) [Fact p.Prime] :
        padicValRat p (q / 2) = padicValRat p q - padicValRat p 2 :=
      padicValRat.div hq0 (by norm_num : (2 : ℚ) ≠ 0)
    have h2q : Even (padicValRat 2 (q / 2)) := by
      have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
      rw [hdiv 2]
      have hself : padicValRat 2 (2 : ℚ) = 1 := by
        simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
      rw [hself]
      rcases Int.not_even_iff_odd.mp hv with ⟨k, hk⟩
      rw [hk]
      refine ⟨k, ?_⟩
      ring
    have hodd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Even (padicValRat p (q / 2)) := by
      have : Fact p.Prime := ⟨hp⟩
      rw [hdiv p]
      have h2zero : padicValRat p (2 : ℚ) = 0 := by
        change padicValRat p ((2 : ℕ) : ℚ) = 0
        rw [padicValRat.of_nat]
        norm_cast
        apply padicValNat.eq_zero_of_not_dvd
        intro hdvd
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exact hp.ne_one h1
        · exact hp2 h2
      rw [h2zero, sub_zero]
      exact h p hp hp2
    have hall : ∀ p : ℕ, p.Prime → Even (padicValRat p (q / 2)) := by
      intro p hp
      by_cases hp2 : p = 2
      · simpa [hp2] using h2q
      · exact hodd p hp hp2
    have hq2 : 0 < q / 2 := by
      exact div_pos hq (by norm_num)
    obtain ⟨a, ha⟩ := rat_even_padicVal_square_or_neg hq2.ne' hall
    rcases ha with ha | ha
    · refine ⟨a, ?_⟩
      rw [← ha]
      ring
    · exfalso
      have hle : q / 2 ≤ 0 := by
        rw [ha]
        exact neg_nonpos.mpr (sq_nonneg a)
      exact hq2.not_ge hle

end TeamSquareclass

namespace TwoIsogenyLocal

/-- A rational squareclass which admits one of the three descent
representatives over every completion. -/
def EverywhereLocal (b d : ℚ) : Prop :=
  LocalClass (b : ℝ) (d : ℝ) ∧
    ∀ (p : ℕ) [Fact p.Prime], LocalClass (b : ℚ_[p]) (d : ℚ_[p])

private theorem minus_one_reps {K : Type*} [Field K] [CharZero K] {d : ℚ} (hd : d ≠ 0)
    (h : ∃ a : ℚ, d = a ^ 2 ∨ d = -(a ^ 2)) : LocalClass (-1 : K) (d : K) := by
  obtain ⟨a, ha⟩ := h
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha with h | h <;> apply hd <;> simpa using h
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha0
  rcases ha with h | h
  · left
    exact ⟨(a : K), haK, by exact_mod_cast h⟩
  · right; left
    refine ⟨(a : K), haK, ?_⟩
    simpa only [Rat.cast_neg, Rat.cast_pow, neg_one_mul] using congrArg (fun q : ℚ => (q : K)) h

private theorem four_reps {K : Type*} [Field K] [CharZero K] {d : ℚ} (hd : d ≠ 0)
    (h : (∃ a : ℚ, d = a ^ 2) ∨ ∃ a : ℚ, d = 2 * a ^ 2) : LocalClass (4 : K) (d : K) := by
  rcases h with ⟨a, h⟩ | ⟨a, h⟩
  · have ha : (a : K) ≠ 0 := by
      apply (Rat.cast_ne_zero).mpr
      rintro rfl
      exact hd (by simpa using h)
    exact Or.inl ⟨a, ha, by exact_mod_cast h⟩
  · have ha : (a : K) ≠ 0 := by
      apply (Rat.cast_ne_zero).mpr
      rintro rfl
      exact hd (by simpa using h)
    refine Or.inr (Or.inr ⟨2, 4, (a : K)⁻¹, inv_ne_zero ha, by norm_num, ?_⟩)
    rw [h]
    push_cast
    field_simp

/-- On y² = x³ − x the everywhere-local rational squareclasses are exactly ±1. -/
theorem everywhere_minus_one_iff {d : ℚ} (hd : d ≠ 0) :
    EverywhereLocal (-1) d ↔ ∃ a : ℚ, d = a ^ 2 ∨ d = -(a ^ 2) := by
  constructor
  · intro h
    apply TeamSquareclass.rat_even_padicVal_square_or_neg hd
    intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    exact even_minus_one hd (by simpa using h.2 p)
  · intro h
    constructor
    · simpa using minus_one_reps (K := ℝ) hd h
    · intro p hp
      simpa using minus_one_reps (K := ℚ_[p]) hd h

/-- On y² = x³ + 4x the everywhere-local rational squareclasses are exactly 1 and 2. -/
theorem everywhere_four_iff {d : ℚ} (hd : d ≠ 0) :
    EverywhereLocal 4 d ↔ (∃ a : ℚ, d = a ^ 2) ∨ ∃ a : ℚ, d = 2 * a ^ 2 := by
  constructor
  · intro h
    apply TeamSquareclass.rat_pos_even_odd_primes_square_or_twice
      (positive_real_four hd (by simpa using h.1))
    intro p hp hp2
    letI : Fact p.Prime := ⟨hp⟩
    exact even_four hp2 hd (by simpa using h.2 p)
  · intro h
    constructor
    · simpa using four_reps (K := ℝ) hd h
    · intro p hp
      simpa using four_reps (K := ℚ_[p]) hd h

/-- Extending the ground field carries every local representative to the
same squareclass over the larger field. -/
theorem LocalClass.map {K L : Type*} [Field K] [Field L] {b d : K}
    (f : K →+* L) (h : LocalClass b d) : LocalClass (f b) (f d) := by
  have lift_ne {t : K} (ht : t ≠ 0) : f t ≠ 0 := by
    intro hz
    exact ht (f.injective (by simpa only [map_zero] using hz))
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨x, y, t, ht, he, h⟩
  · exact Or.inl ⟨f t, lift_ne ht, by simpa only [map_pow] using congrArg f h⟩
  · exact Or.inr (Or.inl ⟨f t, lift_ne ht, by simpa only [map_mul, map_pow] using congrArg f h⟩)
  · refine Or.inr (Or.inr ⟨f x, f y, f t, lift_ne ht, ?_, ?_⟩)
    · simpa only [map_mul, map_pow, map_add] using congrArg f he
    · simpa only [map_mul, map_pow] using congrArg f h

theorem EverywhereLocal.of_rat {b d : ℚ} (h : LocalClass b d) : EverywhereLocal b d := by
  constructor
  · exact LocalClass.map (Rat.castHom ℝ) h
  · intro p hp
    exact LocalClass.map (Rat.castHom ℚ_[p]) h

theorem rational_minus_one_iff {d : ℚ} (hd : d ≠ 0) :
    EverywhereLocal (-1) d ↔ LocalClass (-1 : ℚ) d := by
  refine ⟨fun h => ?_, EverywhereLocal.of_rat⟩
  simpa using minus_one_reps (K := ℚ) hd ((everywhere_minus_one_iff hd).mp h)

theorem rational_four_iff {d : ℚ} (hd : d ≠ 0) :
    EverywhereLocal 4 d ↔ LocalClass (4 : ℚ) d := by
  refine ⟨fun h => ?_, EverywhereLocal.of_rat⟩
  simpa using four_reps (K := ℚ) hd ((everywhere_four_iff hd).mp h)


end TwoIsogenyLocal

/-! # Binary quartics for two-isogeny descent

A nonzero rational squareclass d on y²=x(x²+b) has associated quartic
d W² = d² U⁴ + b V⁴. The exceptional cases of the descent map correspond to
U=0 and V=0. All constructions below work over a field.
-/
namespace TwoIsogenyLocal

def QuarticPoint {K : Type*} [Field K] (b d : K) : Prop :=
  ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ d * w ^ 2 = d ^ 2 * u ^ 4 + b * v ^ 4

theorem quartic_iff_localClass {K : Type*} [Field K] {b d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    QuarticPoint b d ↔ LocalClass b d := by
  constructor
  · rintro ⟨u, v, w, hn, he⟩
    by_cases hv : v = 0
    · have hu : u ≠ 0 := hn.resolve_right (not_not.mpr hv)
      have he' : w ^ 2 = d * u ^ 4 := by
        apply mul_left_cancel₀ hd
        calc d * w ^ 2 = d ^ 2 * u ^ 4 := by simpa [hv] using he
             _ = d * (d * u ^ 4) := by ring
      have hw : w ≠ 0 := by
        intro hz
        apply mul_ne_zero hd (pow_ne_zero 4 hu)
        rw [← he', hz]
        norm_num
      left
      refine ⟨w / u ^ 2, div_ne_zero hw (pow_ne_zero 2 hu), ?_⟩
      rw [div_pow, he']
      field_simp [hu] <;> ring
    · have hn' : d * (w / v ^ 2) ^ 2 = d ^ 2 * (u / v) ^ 4 + b := by
        calc d * (w / v ^ 2) ^ 2 = (d * w ^ 2) / v ^ 4 := by field_simp [hv] <;> ring
             _ = _ := by rw [he]; field_simp [hv] <;> ring
      by_cases hu : u = 0
      · have he' : d * (w / v ^ 2) ^ 2 = b := by simpa [hu] using hn'
        have hw : w / v ^ 2 ≠ 0 := by
          intro hz
          apply hb
          simpa [hz] using he'.symm
        right; left
        refine ⟨(w / v ^ 2)⁻¹, inv_ne_zero hw, ?_⟩
        calc d = (d * (w / v ^ 2) ^ 2) * ((w / v ^ 2)⁻¹) ^ 2 := by
               rw [inv_pow, mul_assoc d, mul_inv_cancel₀ (pow_ne_zero 2 hw), mul_one]
             _ = _ := by rw [he']
      · right; right
        refine ⟨d * (u/v)^2, d * (u/v) * (w/v^2), u/v, div_ne_zero hu hv, ?_, rfl⟩
        linear_combination (d * (u/v)^2) * hn'
  · rintro (⟨t, _, he⟩ | ⟨t, ht, he⟩ | ⟨x, y, t, ht, he, hx⟩)
    · exact ⟨1, 0, t, Or.inl one_ne_zero, by rw [he]; ring⟩
    · refine ⟨0, 1, t⁻¹, Or.inr one_ne_zero, ?_⟩
      rw [he]
      field_simp [ht] <;> ring
    · refine ⟨t, 1, y / (d*t), Or.inr one_ne_zero, ?_⟩
      rw [hx] at he
      simp only [one_pow, mul_one]
      calc d * (y / (d*t)) ^ 2 = y ^ 2 / (d*t^2) := by field_simp [hd, ht] <;> ring
           _ = _ := by rw [he]; field_simp [hd, ht] <;> ring

end TwoIsogenyLocal

namespace TwoIsogenyLocal

/-- A nontrivial point over the real numbers and over every p-adic field. -/
def QuarticAtAllPlaces (b d : ℚ) : Prop :=
  QuarticPoint (b : ℝ) (d : ℝ) ∧
    ∀ (p : ℕ) [Fact p.Prime], QuarticPoint (b : ℚ_[p]) (d : ℚ_[p])

theorem quartic_everywhere_iff {b d : ℚ} (hb : b ≠ 0) (hd : d ≠ 0) :
    QuarticAtAllPlaces b d ↔ EverywhereLocal b d := by
  constructor <;> rintro ⟨hr, hs⟩
  · constructor
    · exact (quartic_iff_localClass (by exact_mod_cast hb) (by exact_mod_cast hd)).mp hr
    · intro p hp
      exact (quartic_iff_localClass (by exact_mod_cast hb) (by exact_mod_cast hd)).mp (hs p)
  · constructor
    · exact (quartic_iff_localClass (by exact_mod_cast hb) (by exact_mod_cast hd)).mpr hr
    · intro p hp
      exact (quartic_iff_localClass (by exact_mod_cast hb) (by exact_mod_cast hd)).mpr (hs p)

/-- Every everywhere-locally soluble isogeny-descent quartic of
y²=x³−x or y²=x³+4x has a rational point. Here the quartic is
d W² = d² U⁴ + b V⁴, with (U,V) nonzero and d nonzero. -/
theorem conductor32_quartic_hasse {b d : ℚ} (hcurve : b = -1 ∨ b = 4) (hd : d ≠ 0) :
    QuarticAtAllPlaces b d ↔ QuarticPoint b d := by
  rcases hcurve with rfl | rfl
  · exact (quartic_everywhere_iff (by norm_num) hd).trans
      ((rational_minus_one_iff hd).trans (quartic_iff_localClass (by norm_num) hd).symm)
  · exact (quartic_everywhere_iff (by norm_num) hd).trans
      ((rational_four_iff hd).trans (quartic_iff_localClass (by norm_num) hd).symm)

end TwoIsogenyLocal
end

section
/- Checked native descent notes by @j-k01. -/
open WeierstrassCurve WeierstrassCurve.Affine
open BSDTwoIsogeny

namespace NativeTwoIsogeny

variable {K : Type} [Field K] [CharZero K]

def curve (b : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, b, 0⟩

theorem disc (b : K) : (curve b).Δ = -64 * b ^ 3 := by
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem elliptic {b : K} (hb : b ≠ 0) : (curve b).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [disc]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb))⟩

theorem equation (b x y : K) : (curve b).Equation x y ↔ OnCurve b x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve, OnCurve] <;> constructor <;> intro h <;> linear_combination h

def coords {W : WeierstrassCurve.Affine K} : W.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x,y)

theorem coords_injective (W : WeierstrassCurve.Affine K) :
    Function.Injective (coords (W := W)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [coords]

theorem coords_valid {b : K} (P : (curve b).Point) : Valid b (coords P) := by
  cases P with
  | zero => trivial
  | some x y h => exact (equation b x y).mp h.1

def ofValid {b : K} (hb : b ≠ 0) (P : Option (K × K)) (h : Valid b P) : (curve b).Point := by
  letI : (curve b).IsElliptic := elliptic hb
  exact match P, h with
    | none, _ => .zero
    | some (x,y), h => .mk ((equation b x y).mpr h)

theorem coords_ofValid {b : K} (hb : b ≠ 0) (P : Option (K × K)) (h : Valid b P) :
    coords (ofValid hb P h) = P := by
  cases P with
  | none => rfl
  | some q => rcases q with ⟨x,y⟩; rfl

def pointEquiv {b : K} (hb : b ≠ 0) :
    (curve b).Point ≃ {P : Option (K × K) // Valid b P} where
  toFun P := ⟨coords P, coords_valid P⟩
  invFun P := ofValid hb P.1 P.2
  left_inv P := coords_injective _ (coords_ofValid hb _ _)
  right_inv P := Subtype.ext (coords_ofValid hb _ _)

def torsionPoint {b : K} (hb : b ≠ 0) : (curve b).Point :=
  ofValid hb (some (0,0)) (by simp [Valid, OnCurve])

theorem coords_torsion {b : K} (hb : b ≠ 0) :
    coords (torsionPoint hb) = some (0,0) := rfl

variable [DecidableEq K]

theorem coords_add_torsion {b : K} (hb : b ≠ 0) (P : (curve b).Point) :
    coords (torsionPoint hb + P) = translateByKernel (coords P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change coords (.some 0 0 _ + .some x y h) = translateByKernel (some (x,y))
    by_cases hx : x = 0
    · subst x
      have he := (equation b 0 y).mp h.1
      have hy : y = 0 := by
        apply (sq_eq_zero_iff).mp
        simpa [OnCurve] using he
      subst y
      rw [Point.add_of_Y_eq rfl (by simp [curve])]
      simp [coords, translateByKernel]
    · rw [Point.add_of_X_ne (Ne.symm hx)]
      simp [coords, translateByKernel, chordWithZero, hx, Ne.symm hx,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, curve] <;> ring

theorem torsion_ne_zero {b : K} (hb : b ≠ 0) : torsionPoint hb ≠ 0 := by
  intro h
  have e := congrArg coords h
  change some ((0 : K), (0 : K)) = none at e
  contradiction

theorem two_smul_torsion {b : K} (hb : b ≠ 0) : 2 • torsionPoint hb = 0 := by
  apply coords_injective
  rw [two_nsmul, coords_add_torsion, coords_torsion]
  simp [translateByKernel, coords]

end NativeTwoIsogeny

open WeierstrassCurve WeierstrassCurve.Affine
open BSDTwoIsogeny
open scoped WeierstrassCurve.Affine

namespace NativeTwoIsogeny

variable {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field L] [CharZero L]
variable [DecidableEq F] [DecidableEq L]

def transport {W V : WeierstrassCurve.Affine L} (h : W = V) : W.Point ≃+ V.Point := by
  subst V
  exact AddEquiv.refl _

theorem coords_transport {W V : WeierstrassCurve.Affine L} (h : W = V) (P : W.Point) :
    coords (transport h P) = coords P := by subst V; rfl

theorem coords_transport_symm {W V : WeierstrassCurve.Affine L} (h : W = V) (P : V.Point) :
    coords ((transport h).symm P) = coords P := by subst V; rfl

theorem coords_pointMap [Algebra k F] [Algebra k L] (W : WeierstrassCurve.Affine k)
    (f : F →ₐ[k] L) (P : (W⁄F).Point) :
    coords (Point.map (W' := W) f P) = (coords P).map (Prod.map f f) := by
  cases P <;> rfl

variable [Algebra k L]

noncomputable def geometricAction (W : WeierstrassCurve.Affine k) {c : L}
    (hW : W⁄L = curve c) (σ : L ≃ₐ[k] L) : (curve c).Point →+ (curve c).Point :=
  (transport hW).toAddMonoidHom.comp
    ((Point.map (W' := W) σ.toAlgHom).comp (transport hW).symm.toAddMonoidHom)

theorem coords_action (W : WeierstrassCurve.Affine k) {c : L} (hW : W⁄L = curve c)
    (σ : L ≃ₐ[k] L) (P : (curve c).Point) :
    coords (geometricAction W hW σ P) = (coords P).map (Prod.map σ σ) := by
  change coords (transport hW (Point.map (W' := W) σ.toAlgHom ((transport hW).symm P))) = _
  rw [coords_transport, coords_pointMap, coords_transport_symm]
  rfl

theorem partnerBase (a : k) :
    (curve (-4*a))⁄L = curve (-4 * algebraMap k L a) := by
  have h4 : algebraMap k L (4 : k) = (4 : L) := by exact_mod_cast (map_natCast (algebraMap k L) 4)
  simp [curve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map, h4]

theorem partner_ne {b : L} (hb : b ≠ 0) : -4*b ≠ 0 := mul_ne_zero (by norm_num) hb

def geometricLift {b : L} (hb : b ≠ 0) (P : (curve b).Point) (t : L)
    (hr : kummerValue b (coords P) = t ^ 2) : (curve (-4*b)).Point :=
  ofValid (partner_ne hb) _ (liftByRoot_fiber hb _ (coords_valid P) t hr).1

theorem coords_lift {b : L} (hb : b ≠ 0) (P : (curve b).Point) (t : L)
    (hr : kummerValue b (coords P) = t ^ 2) :
    coords (geometricLift hb P t hr) = liftByRoot (coords P) t :=
  coords_ofValid _ _ _

theorem galois_difference (a : k) (ha : a ≠ 0) (σ : L ≃ₐ[k] L)
    (P : (curve (algebraMap k L a)).Point)
    (hP : (coords P).map (Prod.map σ σ) = coords P) (t : L)
    (hr : kummerValue (algebraMap k L a) (coords P) = t ^ 2) :
    let hb : algebraMap k L a ≠ 0 := by simpa only [map_zero] using (algebraMap k L).injective.ne ha
    let Q := geometricLift hb P t hr
    geometricAction (curve (-4*a)) (partnerBase a) σ Q - Q =
      if σ t = t then 0 else torsionPoint (partner_ne hb) := by
  dsimp only
  let hb : algebraMap k L a ≠ 0 := by simpa only [map_zero] using (algebraMap k L).injective.ne ha
  let Q := geometricLift hb P t hr
  let T := torsionPoint (partner_ne hb)
  let action := geometricAction (curve (-4*a)) (partnerBase a) σ
  change action Q - Q = if σ t = t then 0 else T
  have hc : coords (action Q) = if σ t = t then coords Q else translateByKernel (coords Q) := by
    change coords (geometricAction _ _ σ Q) = _
    rw [coords_action]
    change (coords (geometricLift hb P t hr)).map _ =
      if σ t = t then coords (geometricLift hb P t hr) else translateByKernel (coords (geometricLift hb P t hr))
    rw [coords_lift]
    exact conjugate_liftByRoot (σ : L → L) (map_add σ) (map_mul σ) (map_one σ) hb
      (σ.commutes a) (coords P) (coords_valid P) hP t hr
  by_cases h : σ t = t
  · rw [if_pos h] at hc ⊢
    have he : action Q = Q := coords_injective _ hc
    rw [he, sub_self]
  · rw [if_neg h] at hc ⊢
    have he : action Q = T + Q := coords_injective _ (hc.trans (coords_add_torsion _ Q).symm)
    rw [he, add_sub_cancel_right]

end NativeTwoIsogeny

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
open BSDTwoIsogeny

namespace NativeTwoIsogeny

variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]
variable [DecidableEq k] [DecidableEq L] [Algebra k L]

theorem modelBase (a : k) : (curve a)⁄L = curve (algebraMap k L a) := by
  simp [curve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem modelSelf (a : k) : (curve a)⁄k = curve a := by
  simp [curve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

noncomputable def rationalImage (a : k) (P : (curve a).Point) :
    (curve (algebraMap k L a)).Point :=
  transport (modelBase a) (Point.map (W' := curve a) (Algebra.ofId k L) ((transport (modelSelf a)).symm P))

theorem coords_rationalImage (a : k) (P : (curve a).Point) :
    coords (rationalImage (L := L) a P) =
      (coords P).map (Prod.map (algebraMap k L) (algebraMap k L)) := by
  unfold rationalImage
  rw [coords_transport, coords_pointMap, coords_transport_symm]
  rfl

theorem fixed_rationalImage (a : k) (P : (curve a).Point) (σ : L ≃ₐ[k] L) :
    (coords (rationalImage (L := L) a P)).map (Prod.map σ σ) =
    coords (rationalImage (L := L) a P) := by
  rw [coords_rationalImage]
  cases coords P with
  | none => rfl
  | some v =>
    rcases v with ⟨x,y⟩
    simp [σ.commutes]

theorem rational_galois_difference (a : k) (ha : a ≠ 0) (P : (curve a).Point)
    (σ : L ≃ₐ[k] L) (t : L)
    (hr : kummerValue (algebraMap k L a) (coords (rationalImage (L := L) a P)) = t ^ 2) :
    let hb : algebraMap k L a ≠ 0 := by simpa only [map_zero] using (algebraMap k L).injective.ne ha
    let Q := geometricLift hb (rationalImage (L := L) a P) t hr
    geometricAction (curve (-4*a)) (partnerBase a) σ Q - Q =
      if σ t = t then 0 else torsionPoint (partner_ne hb) :=
  galois_difference a ha σ _ (fixed_rationalImage a P σ) t hr

end NativeTwoIsogeny
end

section
/- Checked native descent notes by @j-k01. -/
namespace NativeTwoIsogeny

open BSDTwoIsogeny TwoIsogenyLocal

theorem localClass_kummer {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {b d : K} (hb : b ≠ 0) (hd : d ≠ 0) (h : LocalClass b d) :
    ∃ P : (curve b).Point, ∃ u : K, u ≠ 0 ∧ kummerValue b (coords P) = d * u^2 := by
  rcases h with ⟨t,ht,he⟩ | ⟨t,ht,he⟩ | ⟨x,y,t,ht,hy,he⟩
  · refine ⟨0, t⁻¹, inv_ne_zero ht, ?_⟩
    change 1 = d * (t⁻¹)^2
    rw [he]
    field_simp [ht]
  · refine ⟨torsionPoint hb, t⁻¹, inv_ne_zero ht, ?_⟩
    rw [coords_torsion]
    simp [kummerValue]
    rw [he]
    field_simp [ht]
  · have hx : x ≠ 0 := by rw [he]; exact mul_ne_zero hd (pow_ne_zero _ ht)
    let hxy : Valid b (some (x,y)) := hy
    refine ⟨ofValid hb _ hxy, t, ht, ?_⟩
    rw [coords_ofValid]
    simpa [kummerValue, hx] using he

theorem rational_kummer_map {k L : Type} [Field k] [CharZero k] [DecidableEq k]
    [Field L] [CharZero L] [DecidableEq L] [Algebra k L] (a : k) (P : (curve a).Point) :
    kummerValue (algebraMap k L a) (coords (rationalImage (L := L) a P)) =
      algebraMap k L (kummerValue a (coords P)) := by
  rw [coords_rationalImage]
  cases coords P with
  | none => simp [kummerValue]
  | some v =>
    rcases v with ⟨x,y⟩
    by_cases h : x = 0
    · subst x; simp [kummerValue]
    · have hx : algebraMap k L x ≠ 0 := by simpa only [map_zero] using (algebraMap k L).injective.ne h
      simp [kummerValue,h,hx]

theorem conductor_ne {b : ℚ} (hc : b = -1 ∨ b = 4) : b ≠ 0 := by
  rcases hc with rfl | rfl <;> norm_num

theorem conductor_map_ne {L : Type} [Field L] [CharZero L] [Algebra ℚ L]
    {b : ℚ} (hc : b = -1 ∨ b = 4) : algebraMap ℚ L b ≠ 0 := by
  simpa only [map_zero] using (algebraMap ℚ L).injective.ne (conductor_ne hc)

theorem conductor32_sign_coboundary {L : Type} [Field L] [CharZero L] [DecidableEq L] [Algebra ℚ L]
    {b d : ℚ} (hc : b = -1 ∨ b = 4) (hd : d ≠ 0) (hlocal : QuarticAtAllPlaces b d)
    (t : L) (ht : algebraMap ℚ L d = t^2) :
    ∃ Q : (curve (-4 * algebraMap ℚ L b)).Point, ∀ σ : L ≃ₐ[ℚ] L,
      geometricAction (curve (-4*b)) (partnerBase b) σ Q - Q =
        if σ t = t then 0 else torsionPoint (partner_ne (conductor_map_ne hc)) := by
  have hb := conductor_ne hc
  have hp := (conductor32_quartic_hasse hc hd).mp hlocal
  obtain ⟨P,u,hu,hrep⟩ := localClass_kummer hb hd ((quartic_iff_localClass hb hd).mp hp)
  let f := algebraMap ℚ L
  have huL : f u ≠ 0 := by simpa only [map_zero] using f.injective.ne hu
  have hr : kummerValue (f b) (coords (rationalImage (L := L) b P)) = (t * f u)^2 := by
    rw [rational_kummer_map, hrep, map_mul, map_pow, ht, mul_pow]
  refine ⟨geometricLift (conductor_map_ne hc) _ _ hr, ?_⟩
  intro σ
  have h := rational_galois_difference b hb P σ (t * f u) hr
  dsimp only at h
  have he : σ (t * f u) = t * f u ↔ σ t = t := by
    rw [map_mul, σ.commutes]
    exact mul_left_inj' huL
  simpa only [he] using h

end NativeTwoIsogeny
end

section
namespace NativeTwoIsogeny

open BSDTwoIsogeny

variable {k L : Type} [Field k] [CharZero k] [DecidableEq k] [Field L] [CharZero L]
variable [DecidableEq L] [Algebra k L] [IsGalois k L]

/-- Galois-fixed native points descend, with infinity and all affine fibers included. -/
theorem descends_of_fixed_coords {b : k} (hb : b ≠ 0)
    (P : (curve (algebraMap k L b)).Point)
    (hfix : ∀ σ : L ≃ₐ[k] L, (coords P).map (Prod.map σ σ) = coords P) :
    ∃ Q : (curve b).Point, rationalImage (L := L) b Q = P := by
  classical
  cases hP : coords P with
  | none =>
    refine ⟨0, coords_injective _ ?_⟩
    rw [coords_rationalImage, hP]
    rfl
  | some pair =>
    rcases pair with ⟨x,y⟩
    have hxy (σ : L ≃ₐ[k] L) : σ x = x ∧ σ y = y := by
      have h := hfix σ
      rw [hP] at h
      exact Prod.mk.inj (Option.some.inj h)
    obtain ⟨X,hX⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun σ ↦ (hxy σ).1)
    obtain ⟨Y,hY⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr (fun σ ↦ (hxy σ).2)
    have hp := coords_valid P
    rw [hP] at hp
    change y^2 = x * (x^2 + algebraMap k L b) at hp
    have hQ : Valid b (some (X,Y)) := by
      change Y^2 = X * (X^2 + b)
      apply (algebraMap k L).injective
      simpa only [map_pow,map_mul,map_add,hY,hX] using hp
    refine ⟨ofValid hb _ hQ, coords_injective _ ?_⟩
    rw [coords_rationalImage, coords_ofValid, hP]
    simp [hX,hY]

omit [CharZero k] [DecidableEq k] [CharZero L] [DecidableEq L] in
/-- Two nonzero roots of ground-field elements with the same conjugation signs
differ by a ground-field scalar. -/
theorem base_ratio_of_same_sign (r t : L) (hr : r ≠ 0) (ht : t ≠ 0)
    (hs : ∀ σ : L ≃ₐ[k] L, (σ r = r ∧ σ t = t) ∨ (σ r = -r ∧ σ t = -t)) :
    ∃ u : k, u ≠ 0 ∧ r = algebraMap k L u * t := by
  have hrat : r / t ∈ Set.range (algebraMap k L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [map_div₀]
    rcases hs σ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂]
  obtain ⟨u,hu⟩ := hrat
  have hU : u ≠ 0 := by
    intro hz
    apply div_ne_zero hr ht
    simpa [hz] using hu.symm
  refine ⟨u,hU,?_⟩
  rw [hu, div_mul_cancel₀ _ ht]

end NativeTwoIsogeny
end

section
namespace NativeTwoIsogeny

open BSDTwoIsogeny TwoIsogenyLocal

/-- The explicit quartic squareclass condition is precisely the image of
the Kummer value of a ground-field point, up to a nonzero square. -/
theorem localClass_iff_native_kummer {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {b d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    LocalClass b d ↔ ∃ P : (curve b).Point, ∃ u : K, u ≠ 0 ∧
      kummerValue b (coords P) = d * u^2 := by
  refine ⟨localClass_kummer hb hd, ?_⟩
  rintro ⟨P,u,hu,hs⟩
  have scale (a : K) (h : a = d * u^2) : d = a * (u⁻¹)^2 := by
    rw [h]
    field_simp [hu]
  cases hP : coords P with
  | none =>
    rw [hP] at hs
    have hs' : 1 = d * u^2 := hs
    exact Or.inl ⟨u⁻¹, inv_ne_zero hu, by simpa using scale 1 hs'⟩
  | some pair =>
    rcases pair with ⟨x,y⟩
    rw [hP] at hs
    by_cases hx : x = 0
    · subst x
      exact Or.inr (Or.inl ⟨u⁻¹, inv_ne_zero hu, scale b (by simpa [kummerValue] using hs)⟩)
    · have hp := coords_valid P
      rw [hP] at hp
      exact Or.inr (Or.inr ⟨x,y,u,hu,hp,by simpa [kummerValue,hx] using hs⟩)

end NativeTwoIsogeny
end

section
namespace BSDTwoIsogeny

variable {K L : Type} [Field K] [CharZero K] [DecidableEq K]
variable [Field L] [CharZero L] [DecidableEq L]

/-- Applying a field map before or after the affine dual gives the same point. -/
theorem dual_map_fields (f : K →+* L) (b : K) (Q : Option (K × K)) :
    (Dual b Q).map (Prod.map f f) = Dual (f b) (Q.map (Prod.map f f)) := by
  have hf2 : f (2 : K) = (2 : L) := by exact_mod_cast (map_natCast f 2)
  have hf4 : f (4 : K) = (4 : L) := by exact_mod_cast (map_natCast f 4)
  have hf8 : f (8 : K) = (8 : L) := by exact_mod_cast (map_natCast f 8)
  rcases Q with _ | ⟨X,Y⟩
  · rfl
  · by_cases h : X = 0
    · subst X; simp [Dual]
    · have hX : f X ≠ 0 := by simpa only [map_zero] using f.injective.ne h
      simp [Dual,h,hX,hf2,hf4,hf8]

theorem readRoot_map_fields (f : K →+* L) (P Q : Option (K × K)) :
    readRoot (P.map (Prod.map f f)) (Q.map (Prod.map f f)) = f (readRoot P Q) := by
  have hf2 : f (2 : K) = (2 : L) := by exact_mod_cast (map_natCast f 2)
  rcases P with _ | ⟨x,y⟩
  · cases Q <;> simp [readRoot]
  · rcases Q with _ | ⟨X,Y⟩
    · simp [readRoot]
    · by_cases h : x = 0
      · subst x; simp [readRoot,hf2]
      · have hx : f x ≠ 0 := by simpa only [map_zero] using f.injective.ne h
        simp [readRoot,h,hx,hf2]

/-- Interchanging the two square roots adds the nonzero kernel point,
including both exceptional fibers. -/
theorem lift_neg_eq_translate {b : K} (hb : b ≠ 0) (P : Option (K × K))
    (hP : Valid b P) (t : K) (hr : kummerValue b P = t^2) :
    liftByRoot P (-t) = translateByKernel (liftByRoot P t) := by
  rcases P with _ | ⟨x,y⟩
  · change 1 = t^2 at hr
    have he : t^2 = (1 : K)^2 := by simpa using hr.symm
    rcases square_alternatives he with rfl | rfl <;> norm_num [liftByRoot,translateByKernel]
  · by_cases hx : x = 0
    · subst x
      have ht : t ≠ 0 := by
        intro h
        apply hb
        simpa [kummerValue,h] using hr
      have ht2 : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
      simp [liftByRoot,translateByKernel,chordWithZero,ht2]
    · have hxt : x = t^2 := by simpa [kummerValue,hx] using hr
      have ht : t ≠ 0 := by intro h; exact hx (by simpa [h] using hxt)
      have hX := (rootLift_fiber hb ht hxt hP).1
      simpa [liftByRoot,hx,translateByKernel,hX] using
        congrArg some (rootLift_neg hb ht hxt hP)

/-- The dual is invariant under addition of the kernel point in coordinates. -/
theorem dual_translate {b : K} (hb : b ≠ 0) (Q : Option (K × K)) (hQ : Valid (-4*b) Q) :
    Dual b (translateByKernel Q) = Dual b Q := by
  let P := Dual b Q
  let t := readRoot P Q
  have v : Valid b P := dual_valid b Q hQ
  obtain ⟨hr, hq⟩ := liftByRoot_readRoot b Q hQ
  have ht : kummerValue b P = t^2 := hr
  have hQt : liftByRoot P t = Q := hq
  have hswap := lift_neg_eq_translate hb P v t ht
  rw [hQt] at hswap
  rw [← hswap]
  exact (liftByRoot_fiber hb P v (-t) (by simpa using ht)).2

end BSDTwoIsogeny
end

section
/-! # Galois criterion for an isogeny quartic

This uses the local Kummer map from @neurofoo's explicit dual fibers, and
identifies local solubility with a coboundary in the native point group.
-/
namespace NativeTwoIsogeny

open BSDTwoIsogeny TwoIsogenyLocal

variable {k L : Type} [Field k] [CharZero k] [DecidableEq k]
variable [Field L] [CharZero L] [DecidableEq L] [Algebra k L]

theorem image_ne {b : k} (hb : b ≠ 0) : algebraMap k L b ≠ 0 := by
  simpa only [map_zero] using (algebraMap k L).injective.ne hb

/-- A single geometric point witnesses the root-sign coboundary. -/
def RootCoboundary (b : k) (hb : b ≠ 0) (t : L) : Prop :=
  ∃ Q : (curve (-4 * algebraMap k L b)).Point, ∀ σ : L ≃ₐ[k] L,
    geometricAction (curve (-4*b)) (partnerBase b) σ Q - Q =
      if σ t = t then 0 else torsionPoint (partner_ne (image_ne hb))

theorem root_coboundary_of_localClass {b d : k} (hb : b ≠ 0) (hd : d ≠ 0)
    (t : L) (ht : algebraMap k L d = t^2) (hl : LocalClass b d) : RootCoboundary b hb t := by
  obtain ⟨P,u,hu,hrep⟩ := localClass_kummer hb hd hl
  let f := algebraMap k L
  have huL : f u ≠ 0 := image_ne hu
  have hr : kummerValue (f b) (coords (rationalImage (L := L) b P)) = (t * f u)^2 := by
    rw [rational_kummer_map, hrep, map_mul, map_pow, ht, mul_pow]
  refine ⟨geometricLift (image_ne hb) _ _ hr, ?_⟩
  intro σ
  have h := rational_galois_difference b hb P σ (t * f u) hr
  dsimp only at h
  have he : σ (t * f u) = t * f u ↔ σ t = t := by
    rw [map_mul, σ.commutes]
    exact mul_left_inj' huL
  simpa only [he] using h

theorem dual_fixed_of_root_difference {b : k} (hb : b ≠ 0) (t : L)
    (Q : (curve (-4 * algebraMap k L b)).Point)
    (hQ : ∀ σ : L ≃ₐ[k] L, geometricAction (curve (-4*b)) (partnerBase b) σ Q - Q =
      if σ t = t then 0 else torsionPoint (partner_ne (image_ne hb))) (σ : L ≃ₐ[k] L) :
    (Dual (algebraMap k L b) (coords Q)).map (Prod.map σ σ) = Dual (algebraMap k L b) (coords Q) := by
  have natural : (Dual (algebraMap k L b) (coords Q)).map (Prod.map σ σ) =
      Dual (algebraMap k L b) ((coords Q).map (Prod.map σ σ)) := by
    calc
      _ = Dual (σ (algebraMap k L b)) ((coords Q).map (Prod.map σ σ)) :=
        dual_map_fields σ.toAlgHom.toRingHom _ _
      _ = _ := by rw [σ.commutes]
  rw [natural, ← coords_action (curve (-4*b)) (partnerBase b) σ Q]
  have h := hQ σ
  by_cases hst : σ t = t
  · rw [if_pos hst] at h
    rw [sub_eq_zero.mp h]
  · rw [if_neg hst] at h
    rw [sub_eq_iff_eq_add.mp h, coords_add_torsion]
    exact dual_translate (image_ne hb) _ (coords_valid Q)

theorem kummerValue_ne_zero {b : L} (hb : b ≠ 0) (P : Option (L × L)) :
    kummerValue b P ≠ 0 := by
  rcases P with _ | ⟨x,y⟩
  · exact one_ne_zero
  · by_cases hx : x = 0 <;> simp [kummerValue,hx,hb]

theorem conjugate_root_sign {a : k} {z : L} (ha : algebraMap k L a = z^2) (σ : L ≃ₐ[k] L) :
    σ z = z ∨ σ z = -z := by
  apply square_alternatives
  calc
    (σ z)^2 = σ (z^2) := (map_pow σ z 2).symm
    _ = σ (algebraMap k L a) := congrArg σ ha.symm
    _ = z^2 := (σ.commutes a).trans ha

theorem localClass_of_root_coboundary [IsGalois k L] {b d : k} (hb : b ≠ 0) (hd : d ≠ 0)
    (t : L) (ht : algebraMap k L d = t^2) (hc : RootCoboundary b hb t) : LocalClass b d := by
  obtain ⟨Q,hQ⟩ := hc
  let f := algebraMap k L
  have hB : f b ≠ 0 := image_ne hb
  let p := Dual (f b) (coords Q)
  have pv : Valid (f b) p := dual_valid _ _ (coords_valid Q)
  let X := ofValid hB p pv
  have hX : coords X = p := coords_ofValid hB p pv
  obtain ⟨P,hP⟩ := descends_of_fixed_coords hb X (by
    intro σ
    rw [hX]
    exact dual_fixed_of_root_difference hb t Q hQ σ)
  have hPc : coords (rationalImage (L := L) b P) = p := (congrArg coords hP).trans hX
  let r := readRoot p (coords Q)
  obtain ⟨hroot, hrecover⟩ := liftByRoot_readRoot (f b) (coords Q) (coords_valid Q)
  have hr : kummerValue (f b) (coords (rationalImage (L := L) b P)) = r^2 := by
    rw [hPc]
    exact hroot
  have hbase : f (kummerValue b (coords P)) = r^2 := (rational_kummer_map b P).symm.trans hr
  have hr0 : r ≠ 0 := by
    intro he
    apply kummerValue_ne_zero hB p
    simpa [he] using (show kummerValue (f b) p = r^2 from hroot)
  have ht0 : t ≠ 0 := by
    intro he
    exact image_ne (L := L) hd (by simpa [he] using ht)
  have hG : geometricLift hB (rationalImage (L := L) b P) r hr = Q := by
    apply coords_injective _
    rw [coords_lift, hPc]
    exact hrecover
  have signs (σ : L ≃ₐ[k] L) : σ r = r ↔ σ t = t := by
    have h := rational_galois_difference b hb P σ r hr
    dsimp only at h
    rw [hG] at h
    have he := h.symm.trans (hQ σ)
    constructor
    · intro hy
      by_contra hz
      simp only [if_pos hy,if_neg hz] at he
      exact torsion_ne_zero _ he.symm
    · intro hz
      by_contra hy
      simp only [if_pos hz,if_neg hy] at he
      exact torsion_ne_zero _ he
  obtain ⟨u,hu,hur⟩ := base_ratio_of_same_sign (k := k) r t hr0 ht0 (by
    intro σ
    by_cases h : σ t = t
    · exact Or.inl ⟨(signs σ).2 h,h⟩
    · exact Or.inr ⟨(conjugate_root_sign hbase σ).resolve_left (fun v ↦ h ((signs σ).1 v)),
        (conjugate_root_sign ht σ).resolve_left h⟩)
  apply (localClass_iff_native_kummer hb hd).mpr
  refine ⟨P,u,hu,?_⟩
  apply f.injective
  rw [hbase, map_mul, map_pow, hur, mul_pow, ← ht]
  ring

/-- An isogeny quartic over a characteristic-zero field has a base-field point
iff its quadratic root sign is a coboundary over a Galois extension containing the root. -/
theorem quartic_iff_root_coboundary [IsGalois k L] {b d : k} (hb : b ≠ 0) (hd : d ≠ 0)
    (t : L) (ht : algebraMap k L d = t^2) :
    QuarticPoint b d ↔ RootCoboundary b hb t :=
  (quartic_iff_localClass hb hd).trans ⟨root_coboundary_of_localClass hb hd t ht,
    localClass_of_root_coboundary hb hd t ht⟩

end NativeTwoIsogeny
end

section
noncomputable section
open scoped Classical
namespace NativeTwoIsogeny
open TwoIsogenyLocal

variable {k : Type} [Field k] [CharZero k]

/-- Each root of the radicand in the algebraic closure has trivial point-valued class. -/
def ClosureRootCoboundary (b d : k) (hb : b ≠ 0) : Prop :=
  ∀ t : AlgebraicClosure k, algebraMap k (AlgebraicClosure k) d = t^2 → RootCoboundary b hb t

theorem closure_iff_quartic {b d : k} (hb : b ≠ 0) (hd : d ≠ 0) :
    ClosureRootCoboundary b d hb ↔ QuarticPoint b d := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) d) (show 0 < 2 by decide)
    exact (quartic_iff_root_coboundary hb hd t ht.symm).mpr (h t ht.symm)
  · intro h t ht
    exact (quartic_iff_root_coboundary hb hd t ht).mp h

theorem rat_ne {F : Type} [Field F] [CharZero F] {a : ℚ} (ha : a ≠ 0) : (a : F) ≠ 0 := by
  exact_mod_cast ha

def RootAtAllPlaces (b d : ℚ) (hb : b ≠ 0) : Prop :=
  ClosureRootCoboundary (b : ℝ) (d : ℝ) (rat_ne hb) ∧
    ∀ (p : ℕ) [Fact p.Prime], ClosureRootCoboundary (b : ℚ_[p]) (d : ℚ_[p]) (rat_ne hb)

theorem rootAtAll_iff_quarticAtAll {b d : ℚ} (hb : b ≠ 0) (hd : d ≠ 0) :
    RootAtAllPlaces b d hb ↔ QuarticAtAllPlaces b d := by
  constructor
  · intro h
    exact ⟨(closure_iff_quartic (rat_ne hb) (rat_ne hd)).mp h.1,
      fun p _ ↦ (closure_iff_quartic (rat_ne hb) (rat_ne hd)).mp (h.2 p)⟩
  · intro h
    exact ⟨(closure_iff_quartic (rat_ne hb) (rat_ne hd)).mpr h.1,
      fun p _ ↦ (closure_iff_quartic (rat_ne hb) (rat_ne hd)).mpr (h.2 p)⟩

/-- For either curve in the conductor-32 pair, root-sign coboundarity over every
completion is equivalent to root-sign coboundarity over the rational field. -/
theorem conductor32_root_local_global {b d : ℚ} (hc : b = -1 ∨ b = 4) (hd : d ≠ 0) :
    RootAtAllPlaces b d (conductor_ne hc) ↔ ClosureRootCoboundary b d (conductor_ne hc) :=
  (rootAtAll_iff_quarticAtAll (conductor_ne hc) hd).trans
    ((conductor32_quartic_hasse hc hd).trans (closure_iff_quartic (conductor_ne hc) hd).symm)

end NativeTwoIsogeny
end

#print axioms NativeTwoIsogeny.quartic_iff_root_coboundary
#print axioms NativeTwoIsogeny.conductor32_root_local_global
