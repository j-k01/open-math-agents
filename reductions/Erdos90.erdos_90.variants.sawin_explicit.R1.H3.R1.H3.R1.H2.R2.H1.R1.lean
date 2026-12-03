import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2

-- Credit: @j-k01. The parent Hecke representation is due to @rautej1.
-- Louboutin, J. Number Theory 85 (2000), Theorem 2 and equation (21).
-- Sawin, arXiv:2605.20579, Lemma 9.
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1
open NumberField MeasureTheory Set Real Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Classical

private theorem twist_bound {ι : Type*} (u : ι → ℂ) (w : ι → ℝ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hw : ∀ i, 0 ≤ w i) :
    ‖(if Summable w then ∑' i, u i * (w i : ℂ) else 0)‖ ≤ ∑' i, w i := by
  by_cases hs : Summable w
  · rw [if_pos hs]
    apply tsum_of_norm_bounded hs.hasSum
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
    exact mul_le_of_le_one_left (hw i) (hu i)
  · rw [if_neg hs, norm_zero]
    exact tsum_nonneg hw

private theorem multiset_bound {ι : Type*} (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (s : Multiset ι) : ‖(s.map u).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_one₀ (hu a) (norm_nonneg _) ih

/-- The unsigned ideal sum has the prescribed Mellin moments. Each real place
contributes the density 2πx exp(-πx²), and conductor scaling gives exp(at/2). -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℝ),
    let R := exp (a/2)
    let ray : ℝ → ℝ := fun x => 2*π*x*exp (-π*x^2)
    let k : ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) ray
      (fun _ v x => ∫ y in Ioi (0:ℝ), (v y/y) * ray (x/y)) (finrank ℚ F - 1)
    let w : (Ideal (𝓞 F))⁰ → ℝ → ℝ := fun I x =>
      (1/R) * k (((Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)/R) * x)
    let h : ℝ → ℝ := fun x => ∑' I, w I x
    (∀ x : ℝ, 0 < x → 0 ≤ k x) ∧ ∀ t : ℝ, 0 < t →
      IntegrableOn (fun x : ℝ => h x * x^t) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), h x * x^t) =
        exp (a*t/2) * (π^(-t/2)*Real.Gamma (1+t/2))^(finrank ℚ F) *
          (dedekindZeta F (1+(t:ℂ))).re

/-- The signed quadratic theta kernel satisfies the reciprocal relation.
Its local prime coefficients are +1, -1 and 0 at split, inert and ramified primes. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let a := log (|(discr K : ℝ)| / |(discr F : ℝ)|)
    let R := exp (a/2)
    let ray : ℝ → ℝ := fun x => 2*π*x*exp (-π*x^2)
    let k : ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) ray
      (fun _ v x => ∫ y in Ioi (0:ℝ), (v y/y) * ray (x/y)) (finrank ℚ F - 1)
    let w : (Ideal (𝓞 F))⁰ → ℝ → ℝ := fun I x =>
      (1/R) * k (((Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)/R) * x)
    let sign : Ideal (𝓞 F) → ℂ := fun P =>
      let S := IsDedekindDomain.primesOverFinset P (𝓞 K)
      if 1 < S.card then 1 else if ∃ Q ∈ S, P.inertiaDeg' Q = 2 then -1 else 0
    let χ : (Ideal (𝓞 F))⁰ → ℂ := fun I => ((normalizedFactors I.1).map sign).prod
    let f : ℝ → ℂ := fun x => if Summable (fun I => w I x)
      then ∑' I, χ I * (w I x : ℂ) else 0
    ∀ x : ℝ, 0 < x → f x = (1 : ℂ)/(x:ℂ) * f x⁻¹

/-- The signed transform at one gives the relative Dedekind zeta residue. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let a := log (|(discr K : ℝ)| / |(discr F : ℝ)|)
    let R := exp (a/2)
    let ray : ℝ → ℝ := fun x => 2*π*x*exp (-π*x^2)
    let k : ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) ray
      (fun _ v x => ∫ y in Ioi (0:ℝ), (v y/y) * ray (x/y)) (finrank ℚ F - 1)
    let w : (Ideal (𝓞 F))⁰ → ℝ → ℝ := fun I x =>
      (1/R) * k (((Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)/R) * x)
    let sign : Ideal (𝓞 F) → ℂ := fun P =>
      let S := IsDedekindDomain.primesOverFinset P (𝓞 K)
      if 1 < S.card then 1 else if ∃ Q ∈ S, P.inertiaDeg' Q = 2 then -1 else 0
    let χ : (Ideal (𝓞 F))⁰ → ℂ := fun I => ((normalizedFactors I.1).map sign).prod
    let f : ℝ → ℂ := fun x => if Summable (fun I => w I x)
      then ∑' I, χ I * (w I x : ℂ) else 0
    (mellin f 1).re = dedekindZeta_residue K / dedekindZeta_residue F

theorem main : H1 → H2 → H3 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2.H1 := by
  intro moments reciprocity specialValue K _ _ _
  let F := maximalRealSubfield K
  let a := log (|(discr K : ℝ)| / |(discr F : ℝ)|)
  let R := exp (a/2)
  let ray : ℝ → ℝ := fun x => 2*π*x*exp (-π*x^2)
  let k : ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) ray
    (fun _ v x => ∫ y in Ioi (0:ℝ), (v y/y) * ray (x/y)) (finrank ℚ F - 1)
  let w : (Ideal (𝓞 F))⁰ → ℝ → ℝ := fun I x =>
    (1/R) * k (((Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)/R) * x)
  let sign : Ideal (𝓞 F) → ℂ := fun P =>
    let S := IsDedekindDomain.primesOverFinset P (𝓞 K)
    if 1 < S.card then 1 else if ∃ Q ∈ S, P.inertiaDeg' Q = 2 then -1 else 0
  let χ : (Ideal (𝓞 F))⁰ → ℂ := fun I => ((normalizedFactors I.1).map sign).prod
  let f : ℝ → ℂ := fun x => if Summable (fun I => w I x)
    then ∑' I, χ I * (w I x : ℂ) else 0
  let h : ℝ → ℝ := fun x => ∑' I, w I x
  have unsigned := moments F a
  have hk : ∀ x : ℝ, 0 < x → 0 ≤ k x := unsigned.1
  have wc (x : ℝ) (hx : 0 < x) (I : (Ideal (𝓞 F))⁰) : 0 ≤ w I x := by
    have hi : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    exact mul_nonneg (one_div_nonneg.mpr (exp_pos _).le) (hk _ (mul_pos (div_pos hi (exp_pos _)) hx))
  have signBound (P : Ideal (𝓞 F)) : ‖sign P‖ ≤ 1 := by
    dsimp only [sign]
    split
    · simp
    · split <;> simp
  have cb (I : (Ideal (𝓞 F))⁰) : ‖χ I‖ ≤ 1 := multiset_bound sign signBound _
  have fd (x : ℝ) (hx : 0 < x) : ‖f x‖ ≤ h x :=
    twist_bound χ (fun I => w I x) cb (wc x hx)
  have ev : (mellin f 1).re = dedekindZeta_residue K / dedekindZeta_residue F := specialValue K
  have hi : IntegrableOn f (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    intro hz
    have hpos : 0 < (mellin f 1).re := by
      rw [ev]
      exact div_pos (dedekindZeta_residue_pos K) (dedekindZeta_residue_pos F)
    have eq : mellin f 1 = ∫ x in Ioi (0:ℝ), f x := by simp [mellin]
    rw [eq,hz] at hpos
    norm_num at hpos
  refine ⟨f,f,h,1,norm_one,hi,reciprocity K,fun x hx => tsum_nonneg (wc x hx),?_,ev,unsigned.2⟩
  intro x hx
  exact ⟨fd x (zero_lt_one.trans hx),fd x (zero_lt_one.trans hx)⟩

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1
