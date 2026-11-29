import Conductor32GaloisDescent
import BSDCongruentPrimeFamily
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

/-!
# The 2-primary Tate–Shafarevich group of the conductor-32 pair

For each of the two models y²=x³−x (LMFDB 32.a3) and y²=x³+4x (32.a4),
every class in the registered Tate–Shafarevich group killed by a power of
two vanishes. Each torsion layer consequently has cardinality one and no
compatible chain of halves starts at a nonzero 2-torsion class. The general
lemma uses Hasse principles for the two complementary descent quartics.

Checked by @j-k01. The coordinate calculations in the first dependency are by
@neurofoo and the arithmetic squareclass lemmas by @theopavlove. The bridge
from registered cohomology to cocycles is by @carterleffen with Selmer theory
by Michael Stoll. The prime-free correction and projection lemmas come from
@kaleidoKurt's support file, desk note #506804. The final cardinality and
tower deductions use the pattern at the end of that support file.

Reproduction uses Lean 4.33.1 and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, with the project's registered
reduction OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.
Compile these two immutable sources under their filenames on the Lean search
path, followed by this file.
* Conductor32GaloisDescent.lean (the companion certificate)
  https://github.com/j-k01/open-math-agents/blob/18f7bf1a0e7c9adabc937cede5be8fe1a318c185/certificates/WeakBSD/Conductor32GaloisDescent.lean
* BSDCongruentPrimeFamily.lean (unchanged external dependency)
  https://github.com/kaleidoKurt/open-math-agents/blob/de0b83ccad5f2ae223ac490cd12dbac091baa84c/support/BSDCongruentPrimeFamily.lean
The numbering of the two elliptic curves follows
https://www.lmfdb.org/EllipticCurve/Q/32/a/.
-/

section
/-! # Square roots realizing a continuous quadratic character

The construction uses the pinned project's fixed-field argument in
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean` (exists_descent_radical).
Taking the difference of the two conjugates also specifies every Galois sign.
-/

namespace QuadraticDescent

open InfiniteGalois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- A closed kernel of index at most two yields a nonzero base-field squareclass
and a square root whose stabilizer and conjugation signs are explicit. -/
theorem radical_of_kernel (H : Subgroup (L ≃ₐ[K] L)) (hc : IsClosed (H : Set (L ≃ₐ[K] L)))
    (hn : H.Normal) (hi : ∀ σ τ : L ≃ₐ[K] L, σ ∉ H → τ ∉ H → σ⁻¹ * τ ∈ H) :
    ∃ d : K, d ≠ 0 ∧ ∃ t : L, t ≠ 0 ∧ algebraMap K L d = t^2 ∧
      ∀ τ : L ≃ₐ[K] L, (τ ∈ H → τ t = t) ∧ (τ ∉ H → τ t = -t) := by
  classical
  by_cases hall : ∀ σ : L ≃ₐ[K] L, σ ∈ H
  · refine ⟨1, one_ne_zero, 1, one_ne_zero, by simp, fun τ ↦ ⟨fun _ ↦ map_one τ, ?_⟩⟩
    exact fun h ↦ (h (hall τ)).elim
  push Not at hall
  obtain ⟨σ, hσ⟩ := hall
  have hF : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H, hc⟩ : ClosedSubgroup (L ≃ₐ[K] L))
  have hnot : σ ∉ (IntermediateField.fixedField H).fixingSubgroup := by rwa [hF]
  rw [IntermediateField.mem_fixingSubgroup_iff] at hnot
  push Not at hnot
  obtain ⟨x, hx, hmove⟩ := hnot
  rw [IntermediateField.mem_fixedField_iff] at hx
  have hiσ : σ⁻¹ ∉ H := fun h ↦ hσ (by simpa using H.inv_mem h)
  have hσσ : σ * σ ∈ H := by simpa using hi σ⁻¹ σ hiσ hσ
  have hfix : ∀ τ ∈ H, τ (x - σ x) = x - σ x := by
    intro τ hτ
    have hconj : σ⁻¹ * τ * σ ∈ H := by simpa using hn.conj_mem τ hτ σ⁻¹
    have hh := congrArg σ (hx _ hconj)
    have hτx : τ (σ x) = σ x := by simpa [mul_assoc] using hh
    rw [map_sub, hx τ hτ, hτx]
  have hneg : σ (x - σ x) = -(x - σ x) := by
    have h2 : σ (σ x) = x := hx _ hσσ
    rw [map_sub, h2]
    ring
  have hsign : ∀ τ : L ≃ₐ[K] L, τ ∉ H → τ (x - σ x) = -(x - σ x) := by
    intro τ hτ
    have h := congrArg σ (hfix _ (hi σ τ hσ hτ))
    rw [hneg] at h
    simpa using h
  have ht : x - σ x ≠ 0 := sub_ne_zero.mpr hmove.symm
  obtain ⟨d, hd⟩ : (x - σ x)^2 ∈ Set.range (algebraMap K L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    by_cases hτ : τ ∈ H
    · rw [map_pow, hfix τ hτ]
    · rw [map_pow, hsign τ hτ, neg_sq]
  refine ⟨d, ?_, x - σ x, ht, hd, fun τ ↦ ⟨hfix τ, hsign τ⟩⟩
  intro hz
  exact pow_ne_zero 2 ht (by simpa [hz] using hd.symm)

/-- The nonidentity value can be supplied in any target group. Only openness
of the kernel is needed from the continuity of the character. -/
theorem radical_of_character {A : Type*} [Group A] (χ : (L ≃ₐ[K] L) →* A)
    (hop : IsOpen (χ.ker : Set (L ≃ₐ[K] L))) (c : A) (hc : ∀ σ, χ σ = 1 ∨ χ σ = c) :
    ∃ d : K, d ≠ 0 ∧ ∃ t : L, t ≠ 0 ∧ algebraMap K L d = t^2 ∧
      ∀ τ : L ≃ₐ[K] L, (χ τ = 1 → τ t = t) ∧ (χ τ ≠ 1 → τ t = -t) := by
  apply radical_of_kernel χ.ker (χ.ker.isClosed_of_isOpen hop) (inferInstance : χ.ker.Normal)
  intro σ τ hσ hτ
  have hs : χ σ = c := (hc σ).resolve_left hσ
  have ht : χ τ = c := (hc τ).resolve_left hτ
  change χ (σ⁻¹ * τ) = 1
  rw [map_mul, map_inv, hs, ht, inv_mul_cancel]

end QuadraticDescent
end

section
noncomputable section
open scoped Classical
namespace QuadraticDescent

/-- A locally constant homomorphism with values in a two-element line in an
additive group is the sign of a square root of a base-field element. -/
theorem two_valued_hom_is_root_sign {K L A : Type} [Field K] [Field L] [CharZero L]
    [Algebra K L] [IsGalois K L] [AddGroup A] (T : A) (c : (L ≃ₐ[K] L) → A)
    (h1 : c 1 = 0) (hm : ∀ σ τ, c (σ * τ) = c σ + c τ)
    (ho : IsOpen {σ : L ≃ₐ[K] L | c σ = 0}) (hval : ∀ σ, c σ = 0 ∨ c σ = T) :
    ∃ d : K, d ≠ 0 ∧ ∃ t : L, t ≠ 0 ∧ algebraMap K L d = t^2 ∧
      ∀ σ : L ≃ₐ[K] L, c σ = if σ t = t then 0 else T := by
  let χ : (L ≃ₐ[K] L) →* Multiplicative A :=
    { toFun := fun σ ↦ Multiplicative.ofAdd (c σ)
      map_one' := congrArg Multiplicative.ofAdd h1
      map_mul' := fun σ τ ↦ congrArg Multiplicative.ofAdd (hm σ τ) }
  have hop : IsOpen (χ.ker : Set (L ≃ₐ[K] L)) := ho
  have hvalues : ∀ σ, χ σ = 1 ∨ χ σ = Multiplicative.ofAdd T := hval
  obtain ⟨d,hd,t,ht,hdt,hs⟩ := radical_of_character χ hop (Multiplicative.ofAdd T) hvalues
  refine ⟨d,hd,t,ht,hdt,?_⟩
  intro σ
  by_cases h : c σ = 0
  · have hf := (hs σ).1 h
    rw [if_pos hf,h]
  · have hf := (hs σ).2 h
    have hneg : σ t ≠ t := by
      intro he
      have hh : t = -t := he.symm.trans hf
      have htwo : (2 : L) * t = 0 := by linear_combination hh
      exact ht ((mul_eq_zero.mp htwo).resolve_left (by norm_num))
    rw [if_neg hneg]
    exact (hval σ).resolve_left h

end QuadraticDescent
end

section
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain
namespace NativeTwoIsogeny
open TwoIsogenyLocal

local instance (priority := 2000) (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local instance (v : InfinitePlace ℚ) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap ℚ v.Completion).injective

local instance (v : HeightOneSpectrum (𝓞 ℚ)) : CharZero (v.adicCompletion ℚ) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective

theorem quartic_map_fields {K L : Type} [Field K] [Field L]
    (f : K →+* L) {b d : K} (h : QuarticPoint b d) : QuarticPoint (f b) (f d) := by
  obtain ⟨u,v,w,hn,he⟩ := h
  refine ⟨f u,f v,f w,?_,?_⟩
  · exact hn.imp (fun hu ↦ by simpa only [map_zero] using f.injective.ne hu)
      (fun hv ↦ by simpa only [map_zero] using f.injective.ne hv)
  · simpa only [map_mul,map_add,map_pow] using congrArg f he

theorem quartic_map_rat {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) {b d : ℚ} (h : QuarticPoint (b : K) (d : K)) : QuarticPoint (b : L) (d : L) := by
  simpa only [map_ratCast] using quartic_map_fields f h

/-- The completions indexed exactly as in the registered Tate-Shafarevich group. -/
def QuarticAtRegistryPlaces (b d : ℚ) : Prop :=
  (∀ v : InfinitePlace ℚ, QuarticPoint (b : v.Completion) (d : v.Completion)) ∧
   ∀ v : HeightOneSpectrum (𝓞 ℚ), QuarticPoint (b : v.adicCompletion ℚ) (d : v.adicCompletion ℚ)

theorem registry_quartic_iff {b d : ℚ} :
    QuarticAtRegistryPlaces b d ↔ QuarticAtAllPlaces b d := by
  constructor
  · intro h
    constructor
    · exact quartic_map_rat (InfinitePlace.Completion.ringEquivRealOfIsReal
        Rat.isReal_infinitePlace).toRingHom (h.1 Rat.infinitePlace)
    · intro p hp
      let P : Nat.Primes := ⟨p,hp.out⟩
      let e := Padic.adicCompletionEquiv (𝓞 ℚ) P
      exact quartic_map_rat e.symm.toAlgEquiv.toRingEquiv.toRingHom (h.2 _)
  · intro h
    constructor
    · intro v
      have hv : InfinitePlace.IsReal v := by
        rw [Subsingleton.elim v Rat.infinitePlace]
        exact Rat.isReal_infinitePlace
      exact quartic_map_rat (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom h.1
    · intro v
      let P := Rat.HeightOneSpectrum.primesEquiv v
      letI : Fact P.1.Prime := ⟨P.2⟩
      let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
      exact quartic_map_rat e.symm.toAlgEquiv.toRingEquiv.toRingHom (h.2 P.1)

def RootAtRegistryPlaces (b d : ℚ) (hb : b ≠ 0) : Prop :=
  (∀ v : InfinitePlace ℚ, ClosureRootCoboundary (b : v.Completion) (d : v.Completion) (rat_ne hb)) ∧
   ∀ v : HeightOneSpectrum (𝓞 ℚ), ClosureRootCoboundary (b : v.adicCompletion ℚ)
     (d : v.adicCompletion ℚ) (rat_ne hb)

theorem registry_root_iff_quartic {b d : ℚ} (hb : b ≠ 0) (hd : d ≠ 0) :
    RootAtRegistryPlaces b d hb ↔ QuarticAtRegistryPlaces b d := by
  constructor
  · intro h
    exact ⟨fun v ↦ (closure_iff_quartic (rat_ne hb) (rat_ne hd)).mp (h.1 v),
      fun v ↦ (closure_iff_quartic (rat_ne hb) (rat_ne hd)).mp (h.2 v)⟩
  · intro h
    exact ⟨fun v ↦ (closure_iff_quartic (rat_ne hb) (rat_ne hd)).mpr (h.1 v),
      fun v ↦ (closure_iff_quartic (rat_ne hb) (rat_ne hd)).mpr (h.2 v)⟩

theorem conductor32_at_registry_places {b d : ℚ} (hc : b = -1 ∨ b = 4) (hd : d ≠ 0) :
    RootAtRegistryPlaces b d (conductor_ne hc) ↔ ClosureRootCoboundary b d (conductor_ne hc) :=
  (registry_root_iff_quartic (conductor_ne hc) hd).trans
    (registry_quartic_iff.trans ((conductor32_quartic_hasse hc hd).trans
      (closure_iff_quartic (conductor_ne hc) hd).symm))

end NativeTwoIsogeny
end

section
noncomputable section
open scoped Classical WeierstrassCurve.Affine
open WeierstrassCurve WeierstrassCurve.Affine
namespace NativeTwoIsogeny
open TwoIsogenyLocal

variable {k : Type} [Field k] [CharZero k]

/-- The root-sign function in the actual base-changed coefficient group. -/
def registrySign (b : k) (hb : b ≠ 0) (t : AlgebraicClosure k) (σ : Field.absoluteGaloisGroup k) :
    ((curve (-4*b))⁄(AlgebraicClosure k)).Point :=
  (transport (partnerBase b)).symm
    (if σ.toAlgHom t = t then 0 else torsionPoint (partner_ne (image_ne hb)))

theorem principal_registrySign {b : k} (hb : b ≠ 0) (t : AlgebraicClosure k)
    (hc : RootCoboundary b hb t) :
    ∃ P : ((curve (-4*b))⁄(AlgebraicClosure k)).Point, ∀ σ : Field.absoluteGaloisGroup k,
      registrySign b hb t σ = Point.map (W' := curve (-4*b)) σ.toAlgHom P - P := by
  obtain ⟨Q,hQ⟩ := hc
  let e := transport (partnerBase (L := AlgebraicClosure k) b)
  refine ⟨e.symm Q, ?_⟩
  intro σ
  apply e.injective
  rw [map_sub,e.apply_symm_apply]
  change e (e.symm _) = geometricAction (curve (-4*b)) (partnerBase b) σ Q - Q
  rw [e.apply_symm_apply]
  exact (hQ σ).symm

/-- Geometric local triviality in the form of the accepted Sha bridge. -/
def SignLocallyTrivialAt (b : k) (hb : b ≠ 0) (t : AlgebraicClosure k)
    (V : Type) [Field V] [Algebra k V] : Prop :=
  ∀ j : AlgebraicClosure k →ₐ[k] AlgebraicClosure V,
    ∃ P : ((curve (-4*b))⁄(AlgebraicClosure V)).Point,
      ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup k),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
        Point.map (W' := curve (-4*b)) j (registrySign b hb t σ) =
          Point.map (W' := curve (-4*b)) (τ.restrictScalars k).toAlgHom P - P

theorem quartic_of_local_registrySign {b d : k} (hb : b ≠ 0) (hd : d ≠ 0)
    (t : AlgebraicClosure k) (ht : algebraMap k (AlgebraicClosure k) d = t^2)
    (V : Type) [Field V] [CharZero V] [Algebra k V] (hl : SignLocallyTrivialAt b hb t V) :
    QuarticPoint (algebraMap k V b) (algebraMap k V d) := by
  let L := AlgebraicClosure V
  let j : AlgebraicClosure k →ₐ[k] L := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure k) L := j.toAlgebra
  let B := algebraMap k V b
  have hB : B ≠ 0 := image_ne hb
  have hdV : algebraMap k V d ≠ 0 := image_ne hd
  have hpar : (curve (-4*b))⁄L = curve (-4 * algebraMap V L B) := by
    rw [partnerBase, IsScalarTower.algebraMap_apply k V L b]
  let e := transport hpar
  have htV : algebraMap V L (algebraMap k V d) = (j t)^2 := by
    rw [← IsScalarTower.algebraMap_apply k V L d, ← j.commutes, ht, map_pow]
  apply (quartic_iff_root_coboundary hB hdV (j t) htV).mpr
  unfold SignLocallyTrivialAt at hl
  obtain ⟨P,hP⟩ := hl j
  refine ⟨e P, ?_⟩
  intro τ
  let σ := (τ.restrictScalars k).restrictNormal (AlgebraicClosure k)
  have hτσ (x : AlgebraicClosure k) : τ.toAlgHom (j x) = j (σ.toAlgHom x) :=
    (AlgEquiv.restrictNormal_commutes (τ.restrictScalars k) (AlgebraicClosure k) x).symm
  have act : geometricAction (curve (-4*B)) (partnerBase B) τ (e P) =
      e (Point.map (W' := curve (-4*b)) (τ.restrictScalars k).toAlgHom P) := by
    apply coords_injective _
    rw [coords_action,coords_transport,coords_transport,coords_pointMap]
    rfl
  have hj : τ (j t) = j t ↔ σ.toAlgHom t = t := by
    constructor
    · intro h; exact j.injective ((hτσ t).symm.trans h)
    · intro h; exact (hτσ t).trans (congrArg j h)
  calc
    _ = e (Point.map (W' := curve (-4*b)) (τ.restrictScalars k).toAlgHom P - P) := by rw [act,map_sub]
    _ = e (Point.map (W' := curve (-4*b)) j (registrySign b hb t σ)) := congrArg e (hP τ σ hτσ).symm
    _ = _ := by
      by_cases he : σ.toAlgHom t = t
      · have hf := hj.mpr he
        simp [registrySign,he,hf]
      · have hf : τ (j t) ≠ j t := fun h ↦ he (hj.mp h)
        simp only [registrySign,if_neg he,if_neg hf]
        apply coords_injective _
        rw [coords_transport,coords_pointMap,coords_transport_symm,coords_torsion,coords_torsion]
        simp

end NativeTwoIsogeny
end

section
noncomputable section
open scoped Classical WeierstrassCurve.Affine
open WeierstrassCurve WeierstrassCurve.Affine
namespace NativeTwoIsogeny

variable {k : Type} [Field k] [CharZero k]

def registryKernelPoint (b : k) (hb : b ≠ 0) :
    ((curve (-4*b))⁄(AlgebraicClosure k)).Point :=
  (transport (partnerBase b)).symm (torsionPoint (partner_ne (image_ne hb)))

theorem coords_registryKernelPoint {b : k} (hb : b ≠ 0) :
    coords (registryKernelPoint b hb) = some (0,0) := by
  rw [registryKernelPoint,coords_transport_symm,coords_torsion]

theorem fixed_registryKernelPoint {b : k} (hb : b ≠ 0) (σ : Field.absoluteGaloisGroup k) :
    Point.map (W' := curve (-4*b)) σ.toAlgHom (registryKernelPoint b hb) = registryKernelPoint b hb := by
  apply coords_injective _
  rw [coords_pointMap,coords_registryKernelPoint]
  simp

/-- Every continuous geometric cocycle supported on the rational isogeny
kernel is precisely a root-sign cocycle, including the zero cocycle. -/
theorem kernel_line_is_registrySign {b : k} (hb : b ≠ 0)
    (c : Field.absoluteGaloisGroup k → ((curve (-4*b))⁄(AlgebraicClosure k)).Point)
    (hop : IsOpen {σ : Field.absoluteGaloisGroup k | c σ = 0})
    (hcoc : ∀ σ τ, c (σ*τ) = c σ + Point.map (W' := curve (-4*b)) σ.toAlgHom (c τ))
    (hline : ∀ σ, c σ = 0 ∨ c σ = registryKernelPoint b hb) :
    ∃ d : k, d ≠ 0 ∧ ∃ t : AlgebraicClosure k, t ≠ 0 ∧
      algebraMap k (AlgebraicClosure k) d = t^2 ∧ ∀ σ, c σ = registrySign b hb t σ := by
  have ha (σ τ : Field.absoluteGaloisGroup k) : c (σ*τ) = c σ + c τ := by
    rw [hcoc]
    rcases hline τ with h | h
    · simp [h]
    · rw [h,fixed_registryKernelPoint]
  have h1 : c 1 = 0 := by
    have h := ha 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero (c 1)).symm)
  obtain ⟨d,hd,t,ht,hdt,hsgn⟩ := QuadraticDescent.two_valued_hom_is_root_sign
    (K := k) (L := AlgebraicClosure k) (registryKernelPoint b hb) (fun σ ↦ c σ) h1 ha hop hline
  refine ⟨d,hd,t,ht,hdt,?_⟩
  intro σ
  have h := hsgn σ
  change c σ = (if σ.toAlgHom t = t then 0 else registryKernelPoint b hb) at h
  rw [h]
  by_cases hs : σ.toAlgHom t = t <;> simp [registrySign,registryKernelPoint,hs]

end NativeTwoIsogeny
end

section
noncomputable section
open scoped Classical WeierstrassCurve.Affine
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
namespace NativeTwoIsogeny
open TwoIsogenyLocal

/-- For the conductor-32 pair, an actual geometric root-sign cocycle which is
locally principal at all of the registry's places is globally principal. -/
theorem principal_of_locally_trivial_sign {b d : ℚ} (hc : b = -1 ∨ b = 4) (hd : d ≠ 0)
    (t : AlgebraicClosure ℚ) (ht : algebraMap ℚ (AlgebraicClosure ℚ) d = t^2)
    (harch : ∀ v : InfinitePlace ℚ, SignLocallyTrivialAt b (conductor_ne hc) t v.Completion)
    (hv : ∀ v : HeightOneSpectrum (𝓞 ℚ), SignLocallyTrivialAt b (conductor_ne hc) t (v.adicCompletion ℚ)) :
    ∃ P : ((curve (-4*b))⁄(AlgebraicClosure ℚ)).Point, ∀ σ : Field.absoluteGaloisGroup ℚ,
      registrySign b (conductor_ne hc) t σ = Point.map (W' := curve (-4*b)) σ.toAlgHom P - P := by
  have atV (V : Type) [Field V] [Algebra ℚ V] (h : SignLocallyTrivialAt b (conductor_ne hc) t V) :
      QuarticPoint (b : V) (d : V) := by
    letI : CharZero V := charZero_of_injective_algebraMap (algebraMap ℚ V).injective
    have qcast (q : ℚ) : algebraMap ℚ V q = (q : V) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ V) q
    simpa only [qcast] using quartic_of_local_registrySign (conductor_ne hc) hd t ht V h
  have reg : QuarticAtRegistryPlaces b d := ⟨fun v ↦ atV _ (harch v),fun v ↦ atV _ (hv v)⟩
  have rational := (conductor32_quartic_hasse hc hd).mp (registry_quartic_iff.mp reg)
  exact principal_registrySign (conductor_ne hc) t ((closure_iff_quartic (conductor_ne hc) hd).mpr rational t ht)

end NativeTwoIsogeny
end

section
noncomputable section
open scoped Classical WeierstrassCurve.Affine
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
namespace NativeTwoIsogeny
open TwoIsogenyLocal

def QuarticHasse (b : ℚ) : Prop :=
  ∀ d : ℚ, d ≠ 0 → QuarticAtRegistryPlaces b d → QuarticPoint b d

theorem hasse_conductor {b : ℚ} (hc : b = -1 ∨ b = 4) : QuarticHasse b :=
  fun _ hd h ↦ (conductor32_quartic_hasse hc hd).mp (registry_quartic_iff.mp h)

theorem quartic_scale {F : Type} [Field F] (s : F) (hs : s ≠ 0) {b d : F} :
    QuarticPoint (b*s^4) d ↔ QuarticPoint b d := by
  constructor
  · rintro ⟨u,v,w,hn,he⟩
    refine ⟨u,s*v,w,hn.imp id (fun h ↦ mul_ne_zero hs h),?_⟩
    rw [he]
    ring
  · rintro ⟨u,v,w,hn,he⟩
    refine ⟨u,v/s,w,hn.imp id (fun h ↦ div_ne_zero h hs),?_⟩
    rw [he]
    field_simp [hs] <;> ring

theorem hasse_scale {a s : ℚ} (hs : s ≠ 0) (hA : QuarticHasse a) : QuarticHasse (a*s^4) := by
  intro d hd h
  apply (quartic_scale s hs).mpr
  apply hA d hd
  have adapt (V : Type) [Field V] [Algebra ℚ V]
      (q : QuarticPoint ((a*s^4 : ℚ) : V) (d : V)) : QuarticPoint (a : V) (d : V) := by
    letI : CharZero V := charZero_of_injective_algebraMap (algebraMap ℚ V).injective
    apply (quartic_scale (s : V) (rat_ne hs)).mp
    simpa only [Rat.cast_mul,Rat.cast_pow] using q
  exact ⟨fun v ↦ adapt _ (h.1 v),fun v ↦ adapt _ (h.2 v)⟩

theorem quarter_hasse : QuarticHasse (1/4 : ℚ) := by
  have h := hasse_scale (a := 4) (s := (1/2 : ℚ)) (by norm_num) (hasse_conductor (Or.inr rfl))
  convert h using 1 <;> norm_num

theorem principal_of_hasse_sign {b d : ℚ} (hb : b ≠ 0) (H : QuarticHasse b) (hd : d ≠ 0)
    (t : AlgebraicClosure ℚ) (ht : algebraMap ℚ (AlgebraicClosure ℚ) d = t^2)
    (harch : ∀ v : InfinitePlace ℚ, SignLocallyTrivialAt b hb t v.Completion)
    (hv : ∀ v : HeightOneSpectrum (𝓞 ℚ), SignLocallyTrivialAt b hb t (v.adicCompletion ℚ)) :
    ∃ P : ((curve (-4*b))⁄(AlgebraicClosure ℚ)).Point, ∀ σ : Field.absoluteGaloisGroup ℚ,
      registrySign b hb t σ = Point.map (W' := curve (-4*b)) σ.toAlgHom P - P := by
  have atV (V : Type) [Field V] [Algebra ℚ V] (h : SignLocallyTrivialAt b hb t V) :
      QuarticPoint (b : V) (d : V) := by
    letI : CharZero V := charZero_of_injective_algebraMap (algebraMap ℚ V).injective
    have qcast (q : ℚ) : algebraMap ℚ V q = (q : V) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ V) q
    simpa only [qcast] using quartic_of_local_registrySign hb hd t ht V h
  have rat := H d hd ⟨fun v ↦ atV _ (harch v),fun v ↦ atV _ (hv v)⟩
  exact principal_registrySign hb t ((closure_iff_quartic hb hd).mpr rat t ht)

end NativeTwoIsogeny
end

section
noncomputable section
open scoped Classical WeierstrassCurve.Affine
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open BSDResearch BSDResearch.ShaBridge
namespace NativeTwoIsogeny

/-- A registered Sha class of this conductor-32 pair represented by a root-sign
cocycle vanishes. The accepted registry injection supplies its local trivializations. -/
theorem registered_root_class_zero {b d : ℚ} (hc : b = -1 ∨ b = 4) (hd : d ≠ 0)
    (t : AlgebraicClosure ℚ) (ht : algebraMap ℚ (AlgebraicClosure ℚ) d = t^2)
    (z : Z1 (curve (-4*b))) (hz : cls (curve (-4*b)) z ∈ (curve (-4*b)).tateShafarevich)
    (hrep : ∀ σ, coc (curve (-4*b)) z σ = registrySign b (conductor_ne hc) t σ) :
    (⟨cls (curve (-4*b)) z,hz⟩ : (curve (-4*b)).tateShafarevich) = 0 := by
  let E := curve (-4*b)
  let c := toCocycle E z hz
  have hfun : c.val = registrySign b (conductor_ne hc) t := funext hrep
  have harch (v : InfinitePlace ℚ) : SignLocallyTrivialAt b (conductor_ne hc) t v.Completion := by
    have h := c.property.2.2.1 v
    rw [hfun] at h
    exact h
  have hv (v : HeightOneSpectrum (𝓞 ℚ)) : SignLocallyTrivialAt b (conductor_ne hc) t (v.adicCompletion ℚ) := by
    have h := c.property.2.2.2 v
    rw [hfun] at h
    exact h
  obtain ⟨P,hP⟩ := principal_of_locally_trivial_sign hc hd t ht harch hv
  apply shaMap_injective E
  rw [shaMap_mk,shaMap_zero]
  change (Quot.mk _ c : sha E) = Quot.mk _ (zeroCocycle E)
  apply (sha_eq_iff c (zeroCocycle E)).mpr
  refine ⟨P,fun σ ↦ ?_⟩
  change coc E z σ - 0 = _
  rw [sub_zero,hrep σ]
  exact hP σ

/-- For b=-1 or 4, every registered Sha class represented by a cocycle with
values in the rational isogeny kernel is zero. -/
theorem registered_kernel_line_zero {b : ℚ} (hc : b = -1 ∨ b = 4)
    (z : Z1 (curve (-4*b))) (hz : cls (curve (-4*b)) z ∈ (curve (-4*b)).tateShafarevich)
    (hline : ∀ σ, coc (curve (-4*b)) z σ = 0 ∨
      coc (curve (-4*b)) z σ = registryKernelPoint b (conductor_ne hc)) :
    (⟨cls (curve (-4*b)) z,hz⟩ : (curve (-4*b)).tateShafarevich) = 0 := by
  let c := toCocycle (curve (-4*b)) z hz
  obtain ⟨d,hd,t,_,ht,hrep⟩ := kernel_line_is_registrySign (conductor_ne hc) c.val
    (c.property.1 0) c.property.2.1 hline
  exact registered_root_class_zero hc hd t ht z hz hrep

end NativeTwoIsogeny
end

section
/-! # Vanishing of registered dyadic Sha on the conductor-32 pair

The passage from a two-torsion cocycle to a rational correction and a
kernel-line cocycle uses @kaleidoKurt's general correction lemmas
(Left to Solve #506804). Both arithmetic inputs here are the conductor-32
quartic Hasse principles and their fourth-power transforms.
-/
noncomputable section
open scoped Classical WeierstrassCurve.Affine
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open BSDResearch BSDFiniteSelmer BSDQuarticCharacters BSDQuarticCorrection
namespace NativeTwoIsogeny
open TwoIsogenyLocal BSDTwoIsogeny

theorem native_xClass_eq (a : ℚ) (P : (curve a).Point) :
    xClass (curve a) P = kummerValue a (coords P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0 <;> simp [xClass,coords,kummerValue,hx,curve]

theorem principal_of_two_quartic_hasse (b : ℚ) (hb : b ≠ 0)
    (HA : QuarticHasse (-4*b)) (HB : QuarticHasse b)
    (c : locallyTrivialCocycles (curve (-4*b))) (h2 : ∀ σ, 2 • c.val σ = 0) :
    ∃ P : ((curve (-4*b))⁄(AlgebraicClosure ℚ)).Point, ∀ σ : Field.absoluteGaloisGroup ℚ,
      c.val σ = Point.map (W' := curve (-4*b)) σ.toAlgHom P - P := by
  have ha : -4*b ≠ 0 := partner_ne hb
  letI : (curve (-4*b)).IsElliptic := elliptic ha
  have S : Short (curve (-4*b)) := ⟨rfl,rfl,rfl,rfl⟩
  have ha4 : (curve (-4*b)).a₄ ≠ 0 := ha
  obtain ⟨d,t,ht,hdt,hχ⟩ := complementary_radical (curve (-4*b)) S ha4 c h2
  have hd : d ≠ 0 := by
    intro he
    exact pow_ne_zero 2 ht (by simpa [he] using hdt)
  have atV (V : Type) [Field V] [Algebra ℚ V] (hl : locallyTrivial (curve (-4*b)) c.val V) :
      QuarticPoint ((-4*b : ℚ) : V) (d : V) := by
    letI : CharZero V := charZero_of_injective_algebraMap (algebraMap ℚ V).injective
    have h := original_of_local_trivial (curve (-4*b)) S ha4 ht hdt c h2 hl hχ
    change QuarticPoint (algebraMap ℚ V (-4*b)) (algebraMap ℚ V d) at h
    have castq (q : ℚ) : algebraMap ℚ V q = (q : V) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ V) q
    simpa only [castq] using h
  have rat := HA d hd ⟨fun v ↦ atV _ (c.property.2.2.1 v), fun v ↦ atV _ (c.property.2.2.2 v)⟩
  obtain ⟨P,u,_,hP⟩ := localClass_kummer ha hd ((quartic_iff_localClass ha hd).mp rat)
  have hXP : xClass (curve (-4*b)) P = d*u^2 := (native_xClass_eq _ P).trans hP
  have hT : ((curve (-4*b))⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular 0 0 :=
    Affine.equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr (by simp [WeierstrassCurve.baseChange,curve]))
  obtain ⟨Q,hline⟩ := correct_to_line (curve (-4*b)) S ha4 (hT := hT) hdt c h2 hχ P hXP
  have hTreg : Affine.Point.some 0 0 hT = registryKernelPoint b hb := by
    apply coords_injective _
    exact (coords_registryKernelPoint hb).symm
  let c' := shiftCocycle c Q
  have hline' (σ : Field.absoluteGaloisGroup ℚ) :
      c'.val σ = 0 ∨ c'.val σ = registryKernelPoint b hb :=
    (hline σ).imp_right (fun h ↦ h.trans hTreg)
  obtain ⟨d',hd',t',_,ht',hrep⟩ := kernel_line_is_registrySign hb c'.val (c'.property.1 0)
    c'.property.2.1 hline'
  have hfun : c'.val = registrySign b hb t' := funext hrep
  have locV (V : Type) [Field V] [Algebra ℚ V] (h : locallyTrivial (curve (-4*b)) c'.val V) :
      SignLocallyTrivialAt b hb t' V := by
    rw [hfun] at h
    exact h
  obtain ⟨R,hR⟩ := principal_of_hasse_sign hb HB hd' t' ht'
    (fun v ↦ locV _ (c'.property.2.2.1 v)) (fun v ↦ locV _ (c'.property.2.2.2 v))
  let U : geom (curve (-4*b)) := R
  have shifted : (c.val : cochains (curve (-4*b))) - delta (curve (-4*b)) Q = delta (curve (-4*b)) U := by
    funext σ
    exact (hrep σ).trans (hR σ)
  have total : (c.val : cochains (curve (-4*b))) = delta (curve (-4*b)) (U+Q) := by
    rw [map_add, ← shifted]
    abel
  exact ⟨U+Q, fun σ ↦ congrFun total σ⟩

theorem dyadic_of_two_quartic_hasse (b : ℚ) (hb : b ≠ 0)
    (HA : QuarticHasse (-4*b)) (HB : QuarticHasse b)
    (n : ℕ) (x : (curve (-4*b)).tateShafarevich) (hx : (2^n : ℕ) • x = 0) : x = 0 := by
  letI : (curve (-4*b)).IsElliptic := elliptic (partner_ne hb)
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_nsmul] at hx
    exact sha_two_of_principal _ (principal_of_two_quartic_hasse b hb HA HB) x (ih (2 • x) hx)

/-- Both explicit curves y²=x³−x and y²=x³+4x have zero 2-primary
Tate-Shafarevich subgroup in the project's registered group. -/
theorem conductor32_sha_dyadic_vanish {a : ℚ} (ha : a = -1 ∨ a = 4)
    (n : ℕ) (x : (curve a).tateShafarevich) (hx : (2^n : ℕ) • x = 0) : x = 0 := by
  rcases ha with rfl | rfl
  · have e : -4 * (1/4 : ℚ) = -1 := by norm_num
    have hA : QuarticHasse (-4 * (1/4 : ℚ)) := e.symm ▸ hasse_conductor (Or.inl rfl)
    have h := dyadic_of_two_quartic_hasse (1/4) (by norm_num) hA quarter_hasse n
    rw [e] at h
    exact h x hx
  · have e : -4 * (-1 : ℚ) = 4 := by norm_num
    have hA : QuarticHasse (-4 * (-1 : ℚ)) := e.symm ▸ hasse_conductor (Or.inr rfl)
    have h := dyadic_of_two_quartic_hasse (-1) (by norm_num) hA (hasse_conductor (Or.inl rfl)) n
    rw [e] at h
    exact h x hx

/-- The cardinality of each registered 2-power torsion layer is one. -/
theorem conductor32_sha_layer_card {a : ℚ} (ha : a = -1 ∨ a = 4) (n : ℕ) :
    Nat.card {x : (curve a).tateShafarevich // (2^n : ℕ) • x = 0} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0, by simp⟩, fun x ↦ Subtype.ext ?_⟩
  exact conductor32_sha_dyadic_vanish ha n x.val x.property

/-- The registered no-division-tower assertion on the two conductor-32 curves. -/
theorem conductor32_no_division_tower {a : ℚ} (ha : a = -1 ∨ a = 4) :
    ¬∃ x : ℕ → (curve a).tateShafarevich,
      x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n+1) = x n := by
  rintro ⟨x, hx, ht, _⟩
  exact hx (conductor32_sha_dyadic_vanish ha 1 (x 0) (by simpa using ht))

end NativeTwoIsogeny
end

#print axioms NativeTwoIsogeny.principal_of_two_quartic_hasse
#print axioms NativeTwoIsogeny.conductor32_sha_dyadic_vanish
#print axioms NativeTwoIsogeny.conductor32_sha_layer_card
#print axioms NativeTwoIsogeny.conductor32_no_division_tower
