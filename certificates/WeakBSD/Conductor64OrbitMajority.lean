import Conductor32RegisteredDyadic
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

/-!
# Dyadic Tate–Shafarevich groups and orbit witnesses for two conductor-64 curves

The rational models y² = x³ − 4x and y² = x³ + x represent LMFDB 64.a3 and
64.a4. For each curve, every class of the registered Tate–Shafarevich group
annihilated by a power of two is zero. The singleton zero class and zero
cocycle satisfy the project's orbit-majority criterion at every dyadic level.
The same file checks the exact first-level cardinality criterion on all
rational curves. The conductor and model labels may be verified at
https://www.lmfdb.org/EllipticCurve/Q/64/a/ .

The arithmetic proof uses the classical descent through a rational
2-isogeny (John Cremona, https://johncremona.github.io/papers/d2.pdf ).
The previous registered two-descent certificate, including the dependencies
and credit to @neurofoo, @theopavlove, @carterleffen, @kaleidoKurt and
Michael Stoll, is
https://github.com/j-k01/open-math-agents/blob/2bdb7d9101eca7b5a51c51f86b308a6b794f53ba/certificates/WeakBSD/Conductor32RegisteredDyadic.lean .
The definition of the assigned orbit criterion and the orbit-annihilation
and majority lemmas come from @kaleidoKurt's merged reduction,
with contributions credited there to @carterleffen and @vavo:
https://github.com/lefttosolve2/open-math-agents/pull/119404 .

Prepared by @j-k01 with Lean 4.33.1, mathlib
0df444a360eaa60ab8c11dca51a86af692955474. Compile the two imports
on that toolchain, followed by this file. The source below includes
separate kernel axiom audits for the principal conclusions.
-/

noncomputable section


/-! Test the literal orbit-majority predicate at definite dyadic levels.
The arithmetic input for the two conductor-32 curves is the published
registered dyadic certificate 2bdb7d9101eca7b5a51c51f86b308a6b794f53ba. -/
open CategoryTheory ContinuousCohomology TopRep
open scoped Classical
namespace BSDMajorityChecker

abbrev Layer (E : WeierstrassCurve.Affine ℚ) (n : ℕ) :=
  {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0}

def AtLevel (E : WeierstrassCurve.Affine ℚ) (n : ℕ) : Prop :=
  ∃ S : Finset (Layer E n), Nat.card (Layer E n) < 2 * S.card ∧
    ∀ x ∈ S, ∃ z : cocycles E.galoisRepresentation 1,
      π E.galoisRepresentation 1 z = x.val.val ∧
      ¬2 ^ (n + 1) ∣ Nat.card (Set.range (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1))

theorem zero_witness (E : WeierstrassCurve.Affine ℚ) (n : ℕ)
    (hcard : Nat.card (Layer E n) ≤ 1) : AtLevel E n := by
  classical
  let x₀ : Layer E n := ⟨0, by simp⟩
  refine ⟨{x₀}, ?_, ?_⟩
  · simpa only [Finset.card_singleton, Nat.mul_one] using (show Nat.card (Layer E n) < 2 by omega)
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    refine ⟨0, ?_, ?_⟩
    · exact map_zero _
    · have hf : ((homogeneousCochains E.galoisRepresentation).iCycles 1
          (0 : cocycles E.galoisRepresentation 1)).1 1 =
          (fun _ : Field.absoluteGaloisGroup ℚ => (0 : E.galoisRepresentation)) := by
        have hz : (homogeneousCochains E.galoisRepresentation).iCycles 1
            (0 : cocycles E.galoisRepresentation 1) = 0 := map_zero _
        rw [hz]
        rfl
      rw [hf, Set.range_const]
      simp

theorem infinite_layer_passes (E : WeierstrassCurve.Affine ℚ) (n : ℕ)
    [Infinite (Layer E n)] : AtLevel E n :=
  zero_witness E n (by rw [Nat.card_eq_zero_of_infinite]; omega)

theorem conductor32_majority_every_level {a : ℚ} (ha : a = -1 ∨ a = 4) (n : ℕ) :
    AtLevel (NativeTwoIsogeny.curve a) n := by
  apply zero_witness
  exact (NativeTwoIsogeny.conductor32_sha_layer_card ha (n+1)).le

#print axioms zero_witness
#print axioms infinite_layer_passes
#print axioms conductor32_majority_every_level
end BSDMajorityChecker

/-! Exact first-level behavior of the registered orbit criterion. The
finite-layer implication uses the affine-orbit and majority arguments
in the merged reduction from project PR 119404. -/
open CategoryTheory ContinuousCohomology TopRep
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3
open scoped Classical
namespace BSDMajorityChecker

theorem registered_criterion_iff :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.H2 ↔
      ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ n, AtLevel E n := Iff.rfl

private theorem compact_absolute (K : Type*) [Field K] [NumberField K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  change CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  infer_instance

theorem zero_level_forces_trivial (E : WeierstrassCurve.Affine ℚ)
    (hfin : {x : E.tateShafarevich | (2^(0+1) : ℕ) • x = 0}.Finite)
    (h : AtLevel E 0) : ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 → x = 0 := by
  let X := E.galoisRepresentation
  letI : CompactSpace (Field.absoluteGaloisGroup ℚ) := compact_absolute ℚ
  letI : DiscreteTopology X.V := ⟨X.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  obtain ⟨S,hsize,horbit⟩ := h
  have low := all_low_of_majority (n := 0) hfin S hsize (by
    intro x hx
    obtain ⟨z,hclass,hd⟩ := horbit x hx
    let f := (((homogeneousCochains X).iCycles 1 z).1 1)
    have hzero := BSDCompactH1Torsion.card_range_annihilates X z
      ((isCompact_range f.continuous).finite_of_discrete)
    have kill : Nat.card (Set.range f) • x.val = 0 := by
      apply Subtype.ext
      change Nat.card (Set.range f) • x.val.val = 0
      rw [← hclass]
      exact hzero
    exact smaller_exponent x.val x.property kill hd)
  intro x hx
  simpa using low x (by simpa using hx)

theorem level_zero_iff_small_card (E : WeierstrassCurve.Affine ℚ) :
    AtLevel E 0 ↔ Nat.card (Layer E 0) ≤ 1 := by
  constructor
  · intro h
    rcases finite_or_infinite (Layer E 0) with hF | hI
    · letI := hF
      have fin : {x : E.tateShafarevich | (2^(0+1) : ℕ) • x = 0}.Finite :=
        Set.finite_coe_iff.mp hF
      have zero := zero_level_forces_trivial E fin h
      have card : Nat.card (Layer E 0) = 1 := by
        apply Nat.card_eq_one_iff_exists.mpr
        refine ⟨⟨0,by simp⟩,fun x ↦ Subtype.ext ?_⟩
        exact zero _ (by simpa using x.property)
      exact card.le
    · letI := hI
      rw [Nat.card_eq_zero_of_infinite]
      decide
  · exact zero_witness E 0

#print axioms registered_criterion_iff
#print axioms zero_level_forces_trivial
#print axioms level_zero_iff_small_card
end BSDMajorityChecker

/-! The two complementary 2-isogeny descents for y²=x³+x and y²=x³−4x.
At every prime the coefficient 1 is a unit. For the other curve only
the prime 2 can contribute an odd valuation; its rational two-torsion
exhibits all four possible squareclasses. The registered Sha bridge
is reused from the conductor-32 certificate
2bdb7d9101eca7b5a51c51f86b308a6b794f53ba. -/
open scoped Classical
open TwoIsogenyLocal NativeTwoIsogeny
namespace BSDConductor64

private theorem real_positive_one {d : ℚ} (hd : d ≠ 0) (h : LocalClass (1 : ℝ) (d : ℝ)) : 0 < d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  suffices hpos : 0 < (d : ℝ) by exact_mod_cast hpos
  rcases h with ⟨t,ht,h⟩ | ⟨t,ht,h⟩ | ⟨x,y,t,ht,he,h⟩
  · rw [h]
    exact sq_pos_of_ne_zero ht
  · rw [h,one_mul]
    exact sq_pos_of_ne_zero ht
  · by_contra! hn
    have dn : (d : ℝ) < 0 := lt_of_le_of_ne hn hd'
    have xn : x < 0 := h ▸ mul_neg_of_neg_of_pos dn (sq_pos_of_ne_zero ht)
    have bad : x * (x^2+1) < 0 := mul_neg_of_neg_of_pos xn (by positivity)
    rw [← he] at bad
    exact (sq_nonneg y).not_gt bad

theorem one_everywhere_is_square {d : ℚ} (hd : d ≠ 0) (h : EverywhereLocal 1 d) :
    ∃ r : ℚ, d = r^2 := by
  have pos := real_positive_one hd (by simpa using h.1)
  have ev (p : ℕ) (hp : p.Prime) : Even (padicValRat p d) := by
    letI : Fact p.Prime := ⟨hp⟩
    exact even_class_of_unit (b := (1 : ℚ_[p])) one_ne_zero Padic.valuation_one hd
      (by simpa using h.2 p)
  obtain ⟨r,rs | rs⟩ := TeamSquareclass.rat_even_padicVal_square_or_neg hd ev
  · exact ⟨r,rs⟩
  · nlinarith [sq_nonneg r]

private theorem even_neg_four {p : ℕ} [Fact p.Prime] {d : ℚ} (hp : p ≠ 2)
    (hd : d ≠ 0) (h : LocalClass (-4 : ℚ_[p]) (d : ℚ_[p])) : Even (padicValRat p d) := by
  apply even_class_of_unit (by norm_num) ?_ hd h
  have ht : ¬p ∣ 2 := by
    intro v
    rcases (Nat.dvd_prime Nat.prime_two).mp v with z | z
    · exact (Fact.out : p.Prime).ne_one z
    · exact hp z
  have hf : ¬p ∣ 4 := fun v ↦ ht ((Fact.out : p.Prime).dvd_of_dvd_pow (show p ∣ 2^2 from v))
  have hv : (4 : ℚ_[p]).valuation = 0 := by
    simp [Padic.valuation_ofNat,padicValNat.eq_zero_of_not_dvd hf]
  have he := congrArg (fun t : ℚ_[p] ↦ t.valuation)
    (show (-4 : ℚ_[p])^2 = (4 : ℚ_[p])^2 by ring)
  change ((-4 : ℚ_[p])^2).valuation = ((4 : ℚ_[p])^2).valuation at he
  rw [Padic.valuation_pow,Padic.valuation_pow,hv] at he
  norm_num at he
  omega

theorem negative_four_local_global {d : ℚ} (hd : d ≠ 0) (h : EverywhereLocal (-4) d) :
    LocalClass (-4 : ℚ) d := by
  have ev (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) : Even (padicValRat p d) := by
    letI : Fact p.Prime := ⟨hp⟩
    exact even_neg_four hne hd (by simpa using h.2 p)
  by_cases pos : 0 < d
  · rcases TeamSquareclass.rat_pos_even_odd_primes_square_or_twice pos ev with ⟨r,e⟩ | ⟨r,e⟩
    · refine Or.inl ⟨r,?_,e⟩
      rintro rfl
      exact hd (by simpa using e)
    · have hr : r ≠ 0 := by rintro rfl; exact hd (by simpa using e)
      refine Or.inr (Or.inr ⟨2,0,r⁻¹,inv_ne_zero hr,by norm_num,?_⟩)
      rw [e]
      field_simp
  · have pn : 0 < -d := by rcases lt_or_gt_of_ne hd with hn|hn <;> linarith
    have en (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) : Even (padicValRat p (-d)) := by
      simpa using ev p hp hne
    rcases TeamSquareclass.rat_pos_even_odd_primes_square_or_twice pn en with ⟨r,e⟩ | ⟨r,e⟩
    · have hr : r ≠ 0 := by rintro rfl; apply hd; linarith
      exact Or.inr (Or.inl ⟨r/2,div_ne_zero hr (by norm_num),by nlinarith⟩)
    · have hr : r ≠ 0 := by rintro rfl; apply hd; linarith
      have e' : d = -2*r^2 := by linarith
      refine Or.inr (Or.inr ⟨-2,0,r⁻¹,inv_ne_zero hr,by norm_num,?_⟩)
      rw [e']
      field_simp

theorem hasse_one : QuarticHasse 1 := by
  intro d hd h
  have loc := (quartic_everywhere_iff (by norm_num : (1:ℚ) ≠ 0) hd).mp (registry_quartic_iff.mp h)
  obtain ⟨r,e⟩ := one_everywhere_is_square hd loc
  apply (quartic_iff_localClass one_ne_zero hd).mpr
  refine Or.inl ⟨r,?_,e⟩
  rintro rfl
  exact hd (by simpa using e)

theorem hasse_neg_four : QuarticHasse (-4) := by
  intro d hd h
  have loc := (quartic_everywhere_iff (by norm_num : (-4:ℚ) ≠ 0) hd).mp (registry_quartic_iff.mp h)
  exact (quartic_iff_localClass (by norm_num) hd).mpr (negative_four_local_global hd loc)

theorem conductor64_sha_dyadic_vanish {a : ℚ} (ha : a = -4 ∨ a = 1)
    (n : ℕ) (x : (curve a).tateShafarevich) (hx : (2^n : ℕ) • x = 0) : x = 0 := by
  rcases ha with rfl | rfl
  · have e : -4*(1:ℚ) = -4 := by norm_num
    have hA : QuarticHasse (-4*(1:ℚ)) := e.symm ▸ hasse_neg_four
    have hh := dyadic_of_two_quartic_hasse 1 one_ne_zero hA hasse_one n
    rw [e] at hh
    exact hh x hx
  · have e : -4*(-1/4:ℚ) = 1 := by norm_num
    have hA : QuarticHasse (-4*(-1/4:ℚ)) := e.symm ▸ hasse_one
    have hb : QuarticHasse (-1/4 : ℚ) := by
      have scale := hasse_scale (a := -4) (s := 1/2) (by norm_num) hasse_neg_four
      convert scale using 1 <;> norm_num
    have hh := dyadic_of_two_quartic_hasse (-1/4) (by norm_num) hA hb n
    rw [e] at hh
    exact hh x hx

#print axioms one_everywhere_is_square
#print axioms negative_four_local_global
#print axioms conductor64_sha_dyadic_vanish
end BSDConductor64

/-! Concrete, explicit witnesses for the literal project criterion at
every dyadic level on the conductor-64 pair. The singleton and the
zero cocycle are already verified by BSDMajorityChecker.zero_witness. -/
open NativeTwoIsogeny BSDMajorityChecker
namespace BSDConductor64

theorem conductor64_layer_card {a : ℚ} (ha : a = -4 ∨ a = 1) (n : ℕ) :
    Nat.card (Layer (curve a) n) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0,by simp⟩,fun x ↦ Subtype.ext ?_⟩
  exact conductor64_sha_dyadic_vanish ha (n+1) x.val x.property

theorem conductor64_orbit_majority {a : ℚ} (ha : a = -4 ∨ a = 1) (n : ℕ) :
    AtLevel (curve a) n := zero_witness _ n (conductor64_layer_card ha n).le

#print axioms conductor64_layer_card
#print axioms conductor64_orbit_majority
end BSDConductor64
