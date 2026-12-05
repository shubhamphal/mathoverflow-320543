module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Ring

/-!
# Finitistic Dimension Realisation by Two-Sided-Basic Indecomposable Bimodules

On MathOverflow (question 320543, January 10, 2019), `Mare` asks
whether every connected basic finite-dimensional algebra `A` over a field `k` admits an
indecomposable `(A, A)`-bimodule `W` that is basic both as a left `A`-module and as a right
`A`-module and whose one-sided projective dimensions equal the little finitistic dimensions of `A`
and `Aᵐᵒᵖ`, and whether such a `W` can even be chosen to be a basic tilting module on each side
(noting that `W = D(A)` suffices for Gorenstein algebras and crediting `Jeremy Rickard` for the
tensor-product construction `M ⊗_k N` when the basicness requirement is omitted).

We resolve both questions in the negative in every universe `u` and over every field `k : Type u`
(without any asymmetric-finitistic-dimension shortcut), and establish a sharp four-parameter
dichotomy for the radical-square-zero chain-bridge algebras `A = ChainAlg k d₁ d₂ q₁ q₂` of
dimension `2(d₁ + d₂) + 3 + q₁ + q₂` on `d₁ + d₂ + 2` vertices (`1 ≤ d₁`, `1 ≤ d₂`, `1 ≤ q₁`,
`1 ≤ q₂`):

1. **Exact little and big finitistic dimensions & opposite duality**: `A` is connected and
   split-basic (both on the left and on the right), satisfies `Aᵐᵒᵖ ≃ₐ[k] ChainAlg k d₂ d₁ q₂ q₁`,
   and has `finitisticDimension A = bigFinitisticDimension A = d₁` and
   `finitisticDimension Aᵐᵒᵖ = bigFinitisticDimension Aᵐᵒᵖ = d₂`.
2. **Arbitrary-cardinality finite-projective-dimension classification**: for `2 ≤ d₁` and
   `1 ≤ d₂`, every left `A`-module of finite projective dimension (without assuming finite
   generation) decomposes as a direct sum of copies of `2 d₁ + d₂ + 4` pairwise non-isomorphic
   finite-dimensional indecomposable modules, with additive subspace-dimension multiplicity
   functionals yielding multiplicity-free restriction to arbitrary direct summands of basic
   modules.
3. **Exact four-parameter realisation dichotomy**: for `2 ≤ d₁`, `2 ≤ d₂`, `1 ≤ q₁`, `1 ≤ q₂`, `A`
   admits an indecomposable two-sided-basic bimodule `W` with `pd(ₐW) = d₁` and `pd(Wₐ) = d₂` if
   and only if `q₁ = q₂`, and admits one with `pd(Wₐ) = d₁` and `pd(ₐW) = d₂` if and only if
   `d₁ = d₂ ∧ q₁ = q₂`. At `d₁ = d₂ = d ≥ 2`, both left- and right-module conventions coincide
   verbatim (`finitisticDimension A = finitisticDimension Aᵐᵒᵖ = d`); in particular, the
   `14`-dimensional algebra `ChainAlg k 2 2 2 1` (`d₁ = d₂ = 2`, `q₁ = 2`, `q₂ = 1`) refutes both
   conventions over every field `k : Type u`.
4. **Corner rigidity & non-tilting at `q₁ = q₂ ≥ 2`**: for `2 ≤ d₁`, `2 ≤ d₂`, `2 ≤ q` (including
   all self-opposite algebras `ChainAlg k d d q q`), every indecomposable two-sided-basic
   realising bimodule `W` is concentrated in the single corner `e₀ W e_{N'}`, has dimension
   `1 + q`, and has a single non-faithful indecomposable summand on each side, so it is never
   faithful and never a tilting module on either side.
5. **Sharpness of every hypothesis & the `d = 1` threshold**: dropping indecomposability yields an
   explicit `(2 + q₁ + q₂)`-dimensional two-sided-basic realising bimodule for all `q₁, q₂ ≥ 1`;
   dropping basicness yields an explicit `(1 + q₁)(1 + q₂)`-dimensional indecomposable tensor
   bimodule for all `q₁, q₂ ≥ 1`; the regular bimodule succeeds whenever both finitistic
   dimensions vanish; and at `d₁ = d₂ = 1`, an explicit `(10 + q₁ + q₂)`-dimensional
   indecomposable two-sided-basic bridge bimodule realises `(1, 1)` for all `q₁, q₂ ≥ 1`,
   including every `q₁ ≠ q₂`.
-/

@[expose] public section

namespace Mathoverflow320543

open CategoryTheory Limits ModuleCat Algebra.TensorProduct

universe u

/-! ## Section 1: Homological and Bimodule Definitions -/

/-- The little left finitistic dimension of a ring `A`: the supremum of the finite projective
dimensions of finitely generated left `A`-modules. -/
noncomputable def finitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  sSup {d : WithBot ℕ∞ | ∃ M : ModuleCat.{u} A,
    Module.Finite A M ∧ projectiveDimension M ≠ ⊤ ∧ projectiveDimension M = d}

/-- The big left finitistic dimension of a ring `A`: the supremum of the finite projective
dimensions of arbitrary left `A`-modules. -/
noncomputable def bigFinitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  sSup {d : WithBot ℕ∞ | ∃ M : ModuleCat.{u} A,
    projectiveDimension M ≠ ⊤ ∧ projectiveDimension M = d}

/-- An object of an abelian category is indecomposable if it is nonzero and admits no
decomposition as a biproduct of two nonzero objects. -/
def IsIndecomposable {C : Type*} [Category* C] [Abelian C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ Y Z : C, Nonempty (X ≅ biprod Y Z) → IsZero Y ∨ IsZero Z

/-- A left `A`-module is basic if it is isomorphic to a finite coproduct of pairwise
non-isomorphic indecomposable left `A`-modules. -/
def IsBasicModule {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∃ (n : ℕ) (S : Fin n → ModuleCat.{u} A),
    (∀ i, IsIndecomposable (S i)) ∧
      (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
        Nonempty (M ≅ ∐ S)

/-- A ring `A` is connected if it admits no decomposition as a direct product of two nontrivial
rings. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  ∀ (B C : Type u) [Ring B] [Ring C],
    Nonempty (A ≃+* B × C) → Subsingleton B ∨ Subsingleton C

/-- Left `A`-module underlying an `(A, A)`-bimodule `W` over `A ⊗[k] Aᵐᵒᵖ`. -/
noncomputable def leftRestrict (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : ModuleCat.{u} A :=
  (restrictScalars (includeLeftRingHom : A →+* TensorProduct k A (MulOpposite A))).obj W

/-- Right `A`-module (as a left `Aᵐᵒᵖ`-module) underlying an `(A, A)`-bimodule `W` over
`A ⊗[k] Aᵐᵒᵖ`. -/
noncomputable def rightRestrict (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : ModuleCat.{u} Aᵐᵒᵖ :=
  (restrictScalars
    (includeRight : Aᵐᵒᵖ →ₐ[k] TensorProduct k A (MulOpposite A)).toRingHom).obj W

/-- An `(A, A)`-bimodule `W` is a direct-paired two-sided-basic finitistic-dimension realiser if
`W` is indecomposable, left-basic, and right-basic, with `pd(ₐW) = finitisticDimension A` and
`pd(Wₐ) = finitisticDimension Aᵐᵒᵖ` (matching the right-module convention `pd(Wₐ) = r.findim A`
and `pd(ₐW) = r.findim Aᵐᵒᵖ`). -/
def IsDirectRealisingBimodule (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : Prop :=
  IsIndecomposable W ∧
    IsBasicModule (leftRestrict k A W) ∧
    IsBasicModule (rightRestrict k A W) ∧
    projectiveDimension (leftRestrict k A W) = finitisticDimension A ∧
    projectiveDimension (rightRestrict k A W) = finitisticDimension Aᵐᵒᵖ

/-- An `(A, A)`-bimodule `W` is a cross-paired two-sided-basic finitistic-dimension realiser if
`W` is indecomposable, left-basic, and right-basic, with `pd(Wₐ) = finitisticDimension A` and
`pd(ₐW) = finitisticDimension Aᵐᵒᵖ`. -/
def IsCrossRealisingBimodule (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : Prop :=
  IsIndecomposable W ∧
    IsBasicModule (leftRestrict k A W) ∧
    IsBasicModule (rightRestrict k A W) ∧
    projectiveDimension (rightRestrict k A W) = finitisticDimension A ∧
    projectiveDimension (leftRestrict k A W) = finitisticDimension Aᵐᵒᵖ

/-- A left `A`-module `M` is faithful if `a • m = 0` for all `m : M` implies `a = 0`. -/
def IsFaithfulModule {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∀ a : A, (∀ m : M, a • m = 0) → a = 0

/-- A left `A`-module `T` is a classical generalised tilting module (Miyashita) if `T` has finite
projective dimension, is self-orthogonal (`Ext^i_A(T, T) = 0` for all `i ≥ 1`), and embeds `A`
into a finite biproduct of copies of `T` (the first coresolution sp `0 → A → T₀ → ...`, which
in particular holds for every classical and Miyashita tilting module). -/
def IsGeneralisedTiltingModule {A : Type u} [Ring A] (T : ModuleCat.{u} A) : Prop :=
  projectiveDimension T ≠ ⊤ ∧
    (∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext.{u} T T i)) ∧
    ∃ (r : ℕ) (f : ModuleCat.of A A ⟶ ModuleCat.of A (Fin r → T)), Mono f

/-! ## Section 2: General Homological, Coproduct, and Bimodule Lemmas -/

private abbrev b6 := MulOpposite
private abbrev aD := AddCommGroup
private abbrev aH := DecidableEq
private abbrev a5 := Fintype
private abbrev av := TensorProduct
private noncomputable abbrev aF := algebraMap
private abbrev ax {R S A} [CommSemiring R] [Semiring S] [Semiring A] [Algebra R S]
 [Algebra R A] := @includeLeftRingHom R S A _ _ _ _ _
private abbrev bw {R A B} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
 [Algebra R B] := @includeRight R A B _ _ _ _ _
private abbrev a7 {X Y Z} := @congrArg₂ X Y Z
private abbrev ac {X Y} := @congrArg X Y
private abbrev aS {X Y} := @congrFun X Y
private abbrev ay {X Y f g} := @funext X Y f g
private abbrev ap := ModuleCat.of
private noncomputable abbrev aZ {R S : Type u} [Ring R] [Ring S]
 := @ModuleCat.restrictScalars R S _ _
private abbrev bP := Module.Projective
private abbrev aq {I M} [AddCommMonoid M] {s : Finset I} {f : I → M}
 := fun h => Finset.sum_eq_zero (s := s) (f := f) h
private abbrev az {I M} [AddCommMonoid M] {s : Finset I} {f : I → M}
 := fun a => Finset.sum_eq_single (s := s) (f := f) a
private abbrev aI {X} [Fintype X] := @Finset.mem_univ X _
private abbrev aJ {X M} [AddCommMonoid M] {s t : Finset X} {f g : X → M}
 := fun h => Finset.sum_congr (s₁ := s) (s₂ := t) (f := f) (g := g) h
private abbrev au {I : Type*} {M : I → Type*} [DecidableEq I] [∀ i, Zero (M i)]
 {i j : I} := @Pi.single_eq_of_ne I M _ _ i j
private abbrev aG {I : Type*} {M : I → Type*} [DecidableEq I] [∀ i, Zero (M i)]
 := @Pi.single_eq_same I M _ _
private abbrev aK {X p} {a b : Subtype p} := @Subtype.ext X p a b
private abbrev aX {n} {a b : Fin n} := @Fin.ext n a b
private lemma bl {X : Type*} (a b : ULift X) (h : a.down = b.down) : a = b := ULift.ext h
private abbrev bh {X M} [Zero M] {f g : X →₀ M} := @Finsupp.ext X M _ f g
private abbrev br {X} [Subsingleton X] := @Subsingleton.elim X _
private abbrev bg {X} {a b : X} := @Option.some.inj X a b
private noncomputable abbrev a6 {X} {p : X → Prop} := @Exists.choose_spec X p
private noncomputable abbrev bj {X} {p : X → Prop} := @Exists.choose X p
private abbrev a8 {R M N} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M]
 [Module R N] := @LinearEquiv.finrank_eq R M N _ _ _ _ _
private abbrev bm {X Y} := @Function.Surjective X Y
private abbrev cl {X Y} := @Function.Injective X Y
private abbrev bD {R M N} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
 [Module R N] := fun f : M →ₗ[R] N => LinearMap.ker f
private abbrev bZ := LinearMap.fst
private abbrev bF := LinearMap.snd
private abbrev bE {R I} [Semiring R] {P : I → Type*} [∀ i, AddCommMonoid (P i)]
 [∀ i, Module R (P i)] := @LinearMap.proj R I _ P _ _
private abbrev cp (R : Type*) {I : Type*} [Semiring R] (P : I → Type*) [∀ i, AddCommMonoid (P i)]
 [∀ i, Module R (P i)] [DecidableEq I] := @LinearMap.single R I _ P _ _ _
private abbrev cg {R M N} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
 {f g : M →ₗ[R] N} := LinearMap.ext (f := f) (g := g)
private abbrev dr {R M} [Semiring R] [AddCommMonoid M] [Module R M] := @LinearMap.id R M _ _ _
private noncomputable abbrev bo := leftRestrict
private noncomputable abbrev bc := rightRestrict
private abbrev cn := IsCrossRealisingBimodule
private abbrev af.{w} : PUnit.{w} := PUnit.unit
private abbrev cc := Submodule
private abbrev c3 {X} [Fintype X] := @Finset.univ X _
private abbrev fo := Finset
private abbrev cQ {X} := @MulOpposite.op X
private abbrev et {X} := @MulOpposite.unop_injective X
private abbrev cU {X M} [AddCommMonoid M] (s : Finset X) (b : M) := Finset.sum_const (s
 :=s) (b:=b)
private noncomputable abbrev ch (k V : Type u) [DivisionRing k] [AddCommGroup V]
 [Module k V] := Module.Basis.ofVectorSpace k V
private abbrev c0 (k V : Type u) [DivisionRing k] [AddCommGroup V] [Module k V]
 := Module.Basis.ofVectorSpaceIndex k V
private noncomputable abbrev b0 {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
 := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
private abbrev cI {C} [Category* C] [Abelian C] (X : C)
 := @projective_iff_hasProjectiveDimensionLE_zero C _ _ X
private abbrev dl {X} [Zero X] [One X] [NeZero (1 : X)] := @one_ne_zero X _ _ _
private abbrev d4 {X} {p : X → Prop} := @Subtype.val_injective X p
private abbrev dF := WithBot
private abbrev c8 := Nonempty
private abbrev ci := Nontrivial
private abbrev ds := Subsingleton
private abbrev fp := IsEmpty
private abbrev c4 {C} [Category* C] := @Projective C _
private abbrev aY := Field
private abbrev am {c : Prop} {d : Decidable c} (h : ¬c) {X : Sort*} {t e : X} := @if_neg c d h X t e
private abbrev aw {c : Prop} {d : Decidable c} (h : c) {X : Sort*} {t e : X} := @if_pos c d h X t e
private abbrev bu {I M} [AddCommMonoid M] {s : Finset I} {f g : I → M}
 := Finset.sum_add_distrib (s := s) (f := f) (g := g)
private abbrev bJ {X M} [AddCommMonoid M] [DecidableEq X] {a : X} {s : Finset X}
 {f : X → M} := fun h : a ∉ s => Finset.sum_insert (s := s) (f := f) h
private abbrev bM := @Fintype.card_fin
private abbrev dm {X Y} [Fintype X] [Fintype Y] := @Fintype.card_sum X Y _ _
private abbrev di (X : Type u) [Fintype X] := @Fintype.card_ulift X _
private abbrev cd {F R M N} [SMul R M] [SMul R N] [FunLike F M N]
 [MulActionHomClass F R M N] := @map_smul F R M N _ _ _ _
private abbrev bS {F X Y} [AddZeroClass X] [AddZeroClass Y] [FunLike F X Y]
 [AddHomClass F X Y] := fun f : F => map_add f
private abbrev bk {F X Y} [Zero X] [Zero Y] [FunLike F X Y] [ZeroHomClass F X Y]
 := fun f : F => map_zero f
private abbrev a2 {M} [MulZeroClass M] := @mul_zero M _
private abbrev cJ {M} [MulZeroClass M] := @zero_mul M _
private abbrev a3 {M} [AddZeroClass M] := @add_zero M _
private abbrev bI {M} [AddZeroClass M] := @zero_add M _
private abbrev bQ {M} [MulOneClass M] := @mul_one M _
private abbrev ed {M} [MulOneClass M] := @one_mul M _
private abbrev c9 {G} [AddGroup G] := @sub_self G _
private abbrev cm {R M} [Zero M] [SMulZeroClass R M] := @smul_zero R M _ _
private abbrev bL {R M} [Zero R] [Zero M] [SMulWithZero R M] := @zero_smul R M _ _ _
private abbrev dJ {M X} [Monoid M] [MulAction M X] := @one_smul M X _ _
private abbrev bq {M X} [Monoid M] [MulAction M X] := @mul_smul M X _ _
private abbrev b1 {R M} [AddZeroClass M] [DistribSMul R M] := @smul_add R M _ _
private abbrev da {R M} [Semiring R] [AddCommMonoid M] [Module R M] := @add_smul R M _ _ _
private abbrev b4 {R} [CommSemiring R] (A) [Semiring A] [Algebra R A] {M}
 [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
 := @algebraMap_smul R _ A _ _ M _ _ _ _
private abbrev co {X Y} {p q : X × Y} := @Prod.ext X Y p q
private abbrev dt {X Y} := @Prod.fst X Y
private abbrev eH {X Y} := @Prod.snd X Y
private abbrev cE {X} {a b : X} := @ULift.up.inj X a b
private abbrev ct {X Y} {a b : Y} := @Sum.inr.inj X Y a b
private abbrev ai {X Y} := @Sum.inl X Y
private abbrev aj {X Y} := @Sum.inr X Y
private abbrev cR {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
 := @ModuleCat.epi_iff_surjective R _ X Y
private abbrev ca {R M N} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
 [Module R M] [Module R N] [Module.Finite R M] := @Module.Finite.equiv R M N _ _ _ _ _ _
private theorem bi {R : Type u} [Ring R] (M : ModuleCat.{u} R) : IsZero M↔ds M:=by
 constructor
 · intro h;refine⟨fun x y=>?_⟩
   have nG:(𝟙 M:M⟶M)=0:=h.eq_of_src (𝟙 M) 0;have hx:x=0:=ac (fun f:M⟶M=>f.hom x) nG
   have hy:y=0:=ac (fun f:M⟶M=>f.hom y) nG;exact hx.trans hy.symm
 · intro h;rw[IsZero.iff_id_eq_zero];ext x;exact br _ _
private theorem bY {R : Type u} [Ring R] (M : ModuleCat.{u} R) : IsIndecomposable M ↔ ci M ∧
 ∀(P Q:Type u) [aD P] [Module R P] [aD Q] [Module R Q],Nonempty (M≃ₗ[R]P×Q)→ds P∨ds Q:=by
 constructor
 · rintro⟨hM,lj⟩
   refine⟨not_subsingleton_iff_nontrivial.mp (fun hs=>hM ((bi M).mpr hs)),fun P Q _ _ _ _ ⟨e⟩=>?_⟩
   have iso:M≅biprod (ap R P) (ap R Q):=e.toModuleIso.trans (biprodIsoProd (ap R P) (ap R Q)).symm
   rcases lj _ _ ⟨iso⟩ with hP|hQ
   · exact Or.inl ((bi (ap R P)).mp hP)
   · exact Or.inr ((bi (ap R Q)).mp hQ)
 · rintro⟨j6,lj⟩
   refine⟨fun h0=>not_subsingleton_iff_nontrivial.mpr j6 ((bi M).mp h0),fun Y Z ⟨iso⟩=>?_⟩
   have e:M≃ₗ[R]Y×Z:=(iso.trans (biprodIsoProd Y Z)).toLinearEquiv;rcases lj Y Z ⟨e⟩ with hY|hZ
   · exact Or.inl ((bi Y).mpr hY)
   · exact Or.inr ((bi Z).mpr hZ)
private theorem c7 {R : Type u} [Ring R] {M N : Type u}
 [aD M] [Module R M] [aD N] [Module R N] (e : M ≃ₗ[R] N)
 (hM : IsIndecomposable (ap R M)) : IsIndecomposable (ap R N) := by
 rw[bY]at hM ⊢
 refine⟨let⟨x,y,hxy⟩:=hM.1;⟨e x,e y,e.injective.ne hxy⟩,fun P Q _ _ _ _ ⟨e'⟩=>hM.2 P Q ⟨e.trans e'⟩⟩
private theorem cG {R : Type u} [Ring R] (M : Type u) [aD M] [Module R M] [ci M]
 (jg : ∀ f : M →ₗ[R] M, f.comp f = f → f = 0 ∨ f = dr) : IsIndecomposable (ap R M):=by
 rw[bY];refine⟨inferInstance,fun P Q _ _ _ _ ⟨e⟩=>?_⟩
 let p:M→ₗ[R]M:=
  e.symm.toLinearMap.comp ((LinearMap.inl R P Q).comp ((bZ R P Q).comp e.toLinearMap))
 have hp:p.comp p=p:=by
  ext x;simp [p]
 rcases jg p hp with h0|h1
 · left
   refine⟨fun a b=>?_⟩
   have ha:a=0:=by
    have:=ac (fun f:M→ₗ[R]M=>(e (f (e.symm (a,0)))).1) h0
    simpa [p] using this
   have hb:b=0:=by
    have:=ac (fun f:M→ₗ[R]M=>(e (f (e.symm (b,0)))).1) h0
    simpa [p] using this
   exact ha.trans hb.symm
 · right
   refine⟨fun a b=>?_⟩
   have ha:a=0:=by
    have:=ac (fun f:M→ₗ[R]M=>(e (f (e.symm (0,a)))).2) h1
    simpa [p] using this.symm
   have hb:b=0:=by
    have:=ac (fun f:M→ₗ[R]M=>(e (f (e.symm (0,b)))).2) h1
    simpa [p] using this.symm
   exact ha.trans hb.symm
private noncomputable def d0 {R : Type u} [Ring R] {n : ℕ}
 (S : Fin n → ModuleCat.{u} R) : (∐ S) ≅ ap R (∀ i : Fin n, S i) :=
 (biproduct.isoCoproduct S).symm.trans (biproductIsoPi S)
private theorem es {R : Type u} [Ring R] (M : ModuleCat.{u} R) : IsBasicModule M ↔
 ∃(n : ℕ) (S:Fin n→ModuleCat.{u} R),(∀ i,IsIndecomposable (S i)) ∧(∀ i j,i≠j→fp (S i≅S j)) ∧
 Nonempty (M≃ₗ[R]∀ i:Fin n,S i):=by
 refine⟨?_,?_⟩
 · rintro⟨n,S,hind,hne,⟨iso⟩⟩;exact⟨n,S,hind,hne,⟨(iso.trans (d0 S)).toLinearEquiv⟩⟩
 · rintro⟨n,S,hind,hne,⟨e⟩⟩;exact⟨n,S,hind,hne,⟨e.toModuleIso.trans (d0 S).symm⟩⟩
private theorem bV {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
 (iso : M ≅ N) (hM : IsBasicModule M) : IsBasicModule N := by
 rcases hM with⟨n,S,hind,hne,⟨h⟩⟩
 exact⟨n,S,hind,hne,⟨iso.symm.trans h⟩⟩
private theorem dE {R : Type u} [Ring R] {M : Type u}
 [aD M] [Module R M] {J : Type*} [Finite J] (S : J → ModuleCat.{u} R)
 (hind : ∀ j, IsIndecomposable (S j)) (hne : ∀ i j, i ≠ j → fp (S i ≅ S j))
 (e : M ≃ₗ[R] ∀ j : J, S j) : IsBasicModule (ap R M) := by
 cases nonempty_fintype J
 rw[es];let σ : Fin (Fintype.card J)≃J:=(Fintype.equivFin J).symm
 refine⟨Fintype.card J,fun i=>S (σ i),fun i=>hind (σ i),
  fun i j jD=>hne (σ i) (σ j) (σ.injective.ne jD),
  ⟨e.trans (LinearEquiv.ofBijective
    {toFun:=fun f i=>f (σ i),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
    ⟨fun fs fr h=>ay fun j=>by
      rw[← σ.apply_symm_apply j];exact aS h (σ.symm j),
    fun g=>⟨fun j=>cast (ac (fun x=>(S x:Type u)) (σ.apply_symm_apply j)) (g (σ.symm j)),
      ay fun i=>eq_of_heq ((cast_heq _ (g (σ.symm (σ i)))).trans (by rw[σ.symm_apply_apply]))⟩⟩)⟩⟩
private theorem fC {R : Type u} [Ring R] {M : ModuleCat.{u} R}
 (hM : IsIndecomposable M) : IsBasicModule M :=
 dE (fun _:Fin 1=>M) (fun _=>hM) (fun i j jD=>absurd (br i j) jD)
  (LinearEquiv.funUnique (Fin 1) R M).symm
private theorem ii {R : Type u} [Ring R] (M N : ModuleCat.{u} R)
 (hM : IsIndecomposable M) (hN : IsIndecomposable N) (hne : fp (M ≅ N)) :
 IsBasicModule (ap R (M×N)):=by
 let S:Fin 2→ModuleCat.{u} R:=Fin.cases M (fun _=>N);refine dE S ?_ ?_ ?_
 · intro i;refine Fin.cases hM (fun _=>hN) i
 · intro i j jD;rcases i with⟨_|_|i,hi⟩<;>rcases j with⟨_|_|j,hj⟩
   · exact absurd rfl jD
   · exact hne
   · lia
   · exact⟨fun e=>hne.false e.symm⟩
   · exact absurd rfl jD
   · lia
   · lia
   · lia
   · lia
 · exact
    {toFun:=fun p=>Fin.cases p.1 (fun _=>p.2),invFun:=fun f=>(f 0,f 1)
     map_add':=fun p q=>by
      ext i;refine Fin.cases rfl (fun j=>?_) i
      rcases j with⟨_|j,hj⟩
      · rfl
      · lia
     map_smul':=fun r p=>by
      ext i;refine Fin.cases rfl (fun j=>?_) i
      rcases j with⟨_|j,hj⟩
      · rfl
      · lia
     left_inv:=fun _=>rfl
     right_inv:=fun f=>by
      ext i;rcases i with⟨_|_|i,hi⟩
      · rfl
      · rfl
      · lia}
private theorem jG {R : Type u} [Ring R] {M N : Type u}
 [aD M] [Module R M] [aD N] [Module R N] (e : M ≃ₗ[R] N)
 (hM : IsBasicModule (ap R M)) : IsBasicModule (ap R N) := by
 rw[es]at hM ⊢
 rcases hM with⟨n,S,hind,hne,⟨eS⟩⟩
 exact⟨n,S,hind,hne,⟨e.symm.trans eS⟩⟩
private noncomputable def cF {R : Type u} [Ring R] {M N : Type u}
 [aD M] [Module R M] [aD N] [Module R N] (i : M →ₗ[R] N) (r : N →ₗ[R] M) (h : ∀ x, r (i x) = x) :
 Retract (ap R M) (ap R N) where
 i:=ofHom i
 r:=ofHom r
 retract:=by
  ext x;exact h x
private theorem fV {R : Type u} [Ring R] {K P M : Type u}
 [aD K] [Module R K] [aD P] [Module R P] [aD M] [Module R M]
 (f : K →ₗ[R] P) (g : P →ₗ[R] M) (hf : cl f) (hg : bm g)
 (iT : ∀ x, g (f x) = 0) (hex : ∀ p, g p = 0 → ∃ x, f x = p) :
 (ShortComplex.mk (ofHom f) (ofHom g) (by ext x;exact iT x)).ShortExact where
 mono_f:=(ModuleCat.mono_iff_injective (ofHom f)).mpr hf
 epi_g:=(cR (ofHom g)).mpr hg
 exact:=(ShortComplex.moduleCat_exact_iff_ker_sub_range _).mpr fun p hp=>hex p hp
private theorem cD {R : Type u} [Ring R] {K P M : Type u}
 [aD K] [Module R K] [aD P] [Module R P] [aD M] [Module R M]
 [bP R P] (f : K →ₗ[R] P) (g : P →ₗ[R] M) (hf : cl f) (hg : bm g)
 (iT : ∀ x, g (f x) = 0) (hex : ∀ p, g p = 0 → ∃ x, f x = p) (n : ℕ) :
 HasProjectiveDimensionLT (ap R M) (n+2) ↔HasProjectiveDimensionLT (ap R K) (n+1) :=
 (fV f g hf hg iT hex).hasProjectiveDimensionLT_X₃_iff n inferInstance
private theorem dS {R : Type u} [Ring R] {K P M : Type u}
 [aD K] [Module R K] [aD P] [Module R P] [aD M] [Module R M]
 [ci K] [ci M] (hP : IsIndecomposable (ap R P)) (f : K →ₗ[R] P) (g : P →ₗ[R] M)
 (hf : cl f) (hg : bm g) (iT : ∀ x, g (f x) = 0) (hex : ∀ p, g p = 0 → ∃ x, f x = p) :
 ¬ c4 (ap R M):=by
 intro iU;have pW:Epi (ofHom g):=(cR (ofHom g)).mpr hg
 obtain⟨sCat,og⟩:=Projective.factors (𝟙 (ap R M)) (ofHom g);let s:M→ₗ[R]P:=sCat.hom
 have hs:∀ m,g (s m)=m:=fun m=>ac (fun φ : ap R M⟶ap R M=>φ.hom m) og;let oS:K×M→ₗ[R]P:=f.coprod s
 have jI:Function.Bijective oS:=by
  refine⟨?_,?_⟩
  · rintro⟨p5,fM⟩ ⟨p8,fJ⟩ heq;have pr:fM=fJ:=by
     have:=ac g heq
     simpa [oS,iT,hs] using this
    subst pr;have sa:f p5=f p8:=by simpa [oS] using heq
    exact co (hf sa) rfl
  · intro p;have hE:g (p-s (g p))=0:=by simp [hs]
    obtain⟨qa,om⟩:=hex (p-s (g p)) hE;refine⟨(qa,g p),?_⟩
    simp [oS,om]
 rcases((bY (ap R P)).mp hP).2 K M ⟨(LinearEquiv.ofBijective oS jI).symm⟩ with hK|hM
 · exact not_subsingleton_iff_nontrivial.mpr ‹ci K› hK
 · exact not_subsingleton_iff_nontrivial.mpr ‹ci M› hM
private theorem fX {R : Type u} [Ring R] (M : ModuleCat.{u} R) (d : ℕ) : projectiveDimension M=d ↔
 HasProjectiveDimensionLE M d ∧ ¬ HasProjectiveDimensionLT M d:=by
 rw[← projectiveDimension_le_iff,← projectiveDimension_ge_iff,le_antisymm_iff]
private theorem fh {R : Type u} [Ring R] {K P M : Type u}
 [aD K] [Module R K] [aD P] [Module R P] [aD M] [Module R M] [bP R P] [ci K] [ci M]
 (hP : IsIndecomposable (ap R P)) (f : K →ₗ[R] P) (g : P →ₗ[R] M) (hf : cl f) (hg : bm g)
 (iT : ∀ x, g (f x) = 0) (hex : ∀ p, g p = 0 → ∃ x, f x = p)
 {d : ℕ} (hK : projectiveDimension (ap R K) = d) : projectiveDimension (ap R M)=(d+1 : ℕ):=by
 rw[fX]at hK ⊢
 rcases hK with⟨nw,hKlt⟩
 have gA:HasProjectiveDimensionLT (ap R M) (d+2):=(cD f g hf hg iT hex d).mpr nw;refine⟨gA,?_⟩
 rcases d with _|d'
 · rw[Nat.zero_add,← projective_iff_hasProjectiveDimensionLT_one];exact dS hP f g hf hg iT hex
 · intro i6;exact hKlt ((cD f g hf hg iT hex d').mp i6)
private theorem dP {R : Type u} [Ring R] {J : Type u} [Finite J]
 (F : J → Type u) [∀ j, aD (F j)] [∀ j, Module R (F j)] (n : ℕ)
 (h : ∀ j, HasProjectiveDimensionLT (ap R (F j)) n) :
 HasProjectiveDimensionLT (ap R (∀ j,F j)) n:=by
 cases nonempty_fintype J
 let P:∀(m : ℕ) (G:Fin m→Type u) [∀ i,aD (G i)] [∀ i,Module R (G i)],
   (∀ i,HasProjectiveDimensionLT (ap R (G i)) n) →
   HasProjectiveDimensionLT (ap R (∀ i,G i)) n:=by
  intro m
  induction m with
  | zero=>
   intro G _ _ _;have hz:IsZero (ap R (∀ i:Fin 0,G i)):=(bi _).mpr inferInstance
   have h0:HasProjectiveDimensionLT (ap R (∀ i:Fin 0,G i)) 0:=hz.hasProjectiveDimensionLT_zero
   exact hasProjectiveDimensionLT_of_ge _ 0 n (Nat.zero_le n)
  | succ m ih=>
   intro G _ _ hG;have rf:HasProjectiveDimensionLT (ap R (∀ i:Fin m,G i.succ)) n:=
    ih (fun i=>G i.succ) (fun i=>hG i.succ)
   have q7:HasProjectiveDimensionLT (ap R (G 0)) n:=hG 0
   have o9:HasProjectiveDimensionLT (biprod (ap R (G 0)) (ap R (∀ i:Fin m,G i.succ))) n:=
    inferInstance
   let eqv:(G 0×∀ i:Fin m,G i.succ)≃ₗ[R]∀ i:Fin (m+1),G i:=
    {toFun:=fun p=>Fin.cases p.1 p.2,invFun:=fun f=>(f 0,fun i=>f i.succ)
     map_add':=fun p q=>by
      ext i;exact Fin.cases rfl (fun _=>rfl) i
     map_smul':=fun r p=>by
      ext i;exact Fin.cases rfl (fun _=>rfl) i
     left_inv:=fun _=>rfl
     right_inv:=fun f=>by
      ext i;exact Fin.cases rfl (fun _=>rfl) i}
   exact hasProjectiveDimensionLT_of_iso ((biprodIsoProd (ap R (G 0))
     (ap R (∀ i:Fin m,G i.succ))).trans eqv.toModuleIso) n
 let σ : Fin (Fintype.card J)≃J:=(Fintype.equivFin J).symm
 have gz:HasProjectiveDimensionLT (ap R (∀ i,F (σ i))) n:=
  P (Fintype.card J) (fun i=>F (σ i)) (fun i=>h (σ i))
 let eqJ:(∀ j:J,F j)≃ₗ[R]∀ i:Fin (Fintype.card J),F (σ i):=LinearEquiv.ofBijective
   {toFun:=fun f i=>f (σ i),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
   ⟨fun fs fr h=>ay fun j=>by
     rw[← σ.apply_symm_apply j];exact aS h (σ.symm j),
   fun g=>⟨fun j=>cast (ac F (σ.apply_symm_apply j)) (g (σ.symm j)),
     ay fun i=>eq_of_heq ((cast_heq _ (g (σ.symm (σ i)))).trans (by rw[σ.symm_apply_apply]))⟩⟩
 exact hasProjectiveDimensionLT_of_iso eqJ.symm.toModuleIso n
private theorem jr {R : Type u} [Ring R] {J : Type u} [Finite J]
 (F : J → Type u) [∀ j, aD (F j)] [∀ j, Module R (F j)] {d : ℕ}
 (gA : ∀ j, projectiveDimension (ap R (F j)) ≤ d)
 (heq : ∃ j, projectiveDimension (ap R (F j)) = d) : projectiveDimension (ap R (∀ j,F j))=d:=by
 refine le_antisymm ?_ ?_
 · rw[projectiveDimension_le_iff]
   exact dP F (d+1) (fun j=>(projectiveDimension_le_iff _ d).mp (gA j))
 · rcases heq with⟨fN,lM⟩
   classical
   let ret:Retract (ap R (F fN)) (ap R (∀ j,F j)):=cF (cp R F fN) (bE fN) (fun x=>aG fN x);rw[← lM]
   exact ret.projectiveDimension_le
private theorem cW {R : Type u} [Ring R] (ι : Type u) (P : Type u) [aD P] [Module R P] [bP R P] :
 Module.Projective R (ι →₀P):=by
 classical
 refine Module.Projective.of_lifting_property ?_
 intro E N _ _ _ _ f g hg;have h7:∀ i : ι,∃ h:P→ₗ[R]E,f.comp h=g.comp (Finsupp.lsingle i):=
  fun i=>Module.projective_lifting_property f (g.comp (Finsupp.lsingle i)) hg
 let fn:∀ i : ι,P→ₗ[R]E:=fun i=>bj (h7 i)
 have jM:∀(i : ι) (p:P),(Finsupp.single i p).sum (fun j q=>fn j q)=fn i p:=
  fun i p=>Finsupp.sum_single_index (bk (fn i))
 let H:(ι →₀P)→ₗ[R]E:=
  {toFun:=fun x=>x.sum (fun i p=>fn i p)
   map_add':=fun x y=>Finsupp.sum_add_index' (fun i=>bk (fn i)) (fun i=>bS (fn i))
   map_smul':=fun r x=>by
    change(r•x).sum (fun i p=>fn i p)=r•x.sum (fun i p=>fn i p)
    induction x using Finsupp.induction with
    | zero=>simp
    | single_add i p y _ _ ih=>
     rw[b1,Finsupp.sum_add_index' (fun j=>bk (fn j)) (fun j=>bS (fn j)),
      Finsupp.sum_add_index' (fun j=>bk (fn j)) (fun j=>bS (fn j)),
      b1,ih,Finsupp.smul_single,jM,jM,cd]}
 refine⟨H,?_⟩
 ext i p;have hi:=ac (fun φ : P→ₗ[R]N=>φ p) (a6 (h7 i))
 change f ((Finsupp.single i p).sum (fun j q=>fn j q))=g (Finsupp.single i p);rwa[jM]
private theorem eq {R : Type u} [Ring R] {J : Type u} [Finite J]
 (P : J → Type u) [∀ j, aD (P j)] [∀ j, Module R (P j)] [∀ j, bP R (P j)] : bP R (∀ j, P j) := by
 cases nonempty_fintype J
 classical
 refine Module.Projective.of_lifting_property ?_
 intro E N _ _ _ _ f g hg;have h7:∀ j:J,∃ h:P j→ₗ[R]E,f.comp h=g.comp (cp R P j):=
  fun j=>Module.projective_lifting_property f (g.comp (cp R P j)) hg
 refine⟨∑ j:J,(bj (h7 j)).comp (bE j),?_⟩
 refine cg fun x=>?_
 have hx:x=∑ j:J,cp R P j (x j):=by
  ext j';change x j'=(∑ j:J,Pi.single j (x j)) j';simp [Finset.sum_apply]
 have hsum:(∑ j:J,(bj (h7 j)).comp (bE j)) x =∑ j:J,(bj (h7 j)) (x j):=by
  refine Finset.induction_on (motive:=fun s=>(∑ j∈s,(bj (h7 j)).comp (bE j)) x =
     ∑ j∈s,(bj (h7 j)) (x j)) c3 rfl fun j s hj ih=>?_
  rw[Finset.sum_insert hj,Finset.sum_insert hj,LinearMap.add_apply,ih];rfl
 change f ((∑ j:J,(bj (h7 j)).comp (bE j)) x)=g x;rw[hsum,map_sum]
 conv_rhs=>rw[hx,map_sum]
 refine aJ rfl fun j _=>?_
 exact ac (fun φ : P j→ₗ[R]N=>φ (x j)) (a6 (h7 j))
private theorem fE {R : Type u} [Ring R] (ι : Type u) : ∀(d : ℕ) (M:Type u) [aD M] [Module R M],
 HasProjectiveDimensionLE (ap R M) d →HasProjectiveDimensionLE (ap R (ι →₀M)) d
 | 0,M,_,_,hM=>by
  have hP:c4 (ap R M) :=(cI (ap R M)).mpr hM
  have rL:bP R M:=Module.Projective.of_lifting_property fun{E N} _ _ _ _ f g hg=>by
    have _:Epi (ofHom f):=(cR (ofHom f)).mpr hg;obtain⟨s,hs⟩:=Projective.factors (ofHom g) (ofHom f)
    exact⟨s.hom,cg fun m=>ac (fun φ : ap R M⟶ap R N=>φ.hom m) hs⟩
  have _:bP R (ι →₀M):=@cW R _ ι M _ _ rL
  exact(cI _).mp (@ModuleCat.projective_of_categoryTheory_projective R _ (ap R (ι →₀M)) ‹_›)
 | d+1,M,_,_,hM=>by
  let P:Type u:=M→₀R;let g:P→ₗ[R]M:=Finsupp.linearCombination R id
  have hg:bm g:=fun m=>⟨Finsupp.single m 1,by
    change Finsupp.linearCombination R id (Finsupp.single m (1:R))=m
    rw[Finsupp.linearCombination_single,id,one_smul]⟩
  let f:(bD g)→ₗ[R]P:=(bD g).subtype;have hf:cl f:=d4;let _:aD (bD g):=Submodule.addCommGroup _
  have iT:∀ x,g (f x)=0:=fun x=>x.2;have hex:∀ p,g p=0→∃ x:bD g,f x=p:=fun p hp=>⟨⟨p,hp⟩,rfl⟩
  have hK:HasProjectiveDimensionLE (ap R (bD g)) d:=(cD f g hf hg iT hex d).mp hM
  have rR:=fE ι d (bD g) hK;have _:bP R (ι →₀P):=cW ι P
  let Ff:(ι →₀bD g)→ₗ[R](ι →₀P):=Finsupp.mapRange.linearMap f
  let Fg:(ι →₀P)→ₗ[R](ι →₀M):=Finsupp.mapRange.linearMap g
  have si:cl Ff:=fun x y hxy=>bh fun i=>hf (ac (fun z : ι →₀P=>z i) hxy:f (x i)=f (y i))
  have rT:bm Fg:=by
   classical
   intro z;refine⟨z.mapRange (fun m=>if m=0 then 0 else bj (hg m)) (aw rfl),bh fun i=>?_⟩
   change g (if z i=0 then 0 else bj (hg (z i)))=z i;split_ifs with h0
   · rw[h0,map_zero]
   · exact a6 (hg (z i))
  have qj:∀ x,Fg (Ff x)=0:=fun x=>bh fun i=>
   iT (x i)
  have qP:∀ p,Fg p=0→∃ x,Ff x=p:=fun p hp=>by
   have hi:∀ i,g (p i)=0:=fun i=>ac (fun z : ι →₀M=>z i) hp
   classical
   refine⟨Finsupp.onFinset p.support (fun i=>⟨p i,hi i⟩)
    (fun i hne=>Finsupp.mem_support_iff.mpr fun h0=>hne (aK h0)),?_⟩
   exact bh fun _=>rfl
  exact(cD (K:=ι →₀bD g) (P:=ι →₀P) (M:=ι →₀M) Ff Fg si rT qj qP d).mpr rR
private theorem fx {A : Type u} [Ring A] (d : ℕ)
 (ra : ∀ M : ModuleCat.{u} A, projectiveDimension M ≠ ⊤ → projectiveDimension M ≤ d)
 (pC : ∃ M : ModuleCat.{u} A, Module.Finite A M ∧ projectiveDimension M = d) :
 finitisticDimension A=d∧bigFinitisticDimension A=d:=by
 rcases pC with⟨W,hWfin,hWpd⟩
 have hne:(d:dF ℕ∞)≠⊤:=by
  intro h;exact ENat.natCast_ne_top d (WithBot.coe_inj.mp h)
 have lZ:bigFinitisticDimension A≤d:=by
  refine sSup_le ?_
  rintro _ ⟨M,hM,rfl⟩;exact ra M hM
 have l8:finitisticDimension A≤d:=by
  refine sSup_le ?_
  rintro _ ⟨M,_,hM,rfl⟩;exact ra M hM
 have nb:(d:dF ℕ∞)≤finitisticDimension A:=le_sSup ⟨W,hWfin,hWpd.symm ▸ hne,hWpd⟩
 have nx:(d:dF ℕ∞)≤bigFinitisticDimension A:=le_sSup ⟨W,hWpd.symm ▸ hne,hWpd⟩
 exact⟨le_antisymm l8 nb,le_antisymm lZ nx⟩
private theorem ge {A B : Type u} [Ring A] [Ring B]
 (F : ModuleCat.{u} A ≌ ModuleCat.{u} B) (M : ModuleCat.{u} A) :
 projectiveDimension (F.functor.obj M)=projectiveDimension M:=by
 have i6:∀(i : ℕ) (X:ModuleCat.{u} A),
   HasProjectiveDimensionLT (F.functor.obj X) i↔HasProjectiveDimensionLT X i:=by
  intro i
  induction i with
  | zero=>
   intro X;simp only[hasProjectiveDimensionLT_zero_iff_isZero]
   exact⟨fun h=>IsZero.of_iso (F.inverse.map_isZero h) (F.unitIso.app X),
    fun h=>F.functor.map_isZero h⟩
  | succ i ih=>
   intro X;rcases i with _|j
   · refine projective_iff_hasProjectiveDimensionLT_one.symm.trans
      (Iff.trans ?_ projective_iff_hasProjectiveDimensionLT_one)
     exact⟨fun h=>Projective.of_iso (F.unitIso.app X).symm
       (F.inverse.projective_obj_of_projective h),
      fun h=>F.functor.projective_obj_of_projective h⟩
   · let P:Type u:=X→₀A;let g:P→ₗ[A]X:=Finsupp.linearCombination A id
     have hg:bm g:=fun m=>⟨Finsupp.single m 1,by
       change Finsupp.linearCombination A id (Finsupp.single m (1:A))=m
       rw[Finsupp.linearCombination_single,id,one_smul]⟩
     let _:aD (bD g):=Submodule.addCommGroup _;let f:(bD g)→ₗ[A]P:=(bD g).subtype
     let S:=ShortComplex.mk (ofHom (X:=ap A (bD g)) f) (ofHom g) (hom_ext (cg fun x=>x.2))
     have hS:S.ShortExact:=fV (K:=bD g) (P:=P) (M:=X) f g d4 hg (fun x=>x.2) fun p h=>⟨⟨p,h⟩,rfl⟩
     have hP:c4 S.X₂:=inferInstanceAs (c4 (ap A P))
     have hFS:(S.map F.functor).ShortExact:=hS.map_of_exact F.functor
     have sb:c4 (S.map F.functor).X₂:=F.functor.projective_obj_of_projective hP
     exact(hFS.hasProjectiveDimensionLT_X₃_iff j sb).trans
      ((ih S.X₁).trans (hS.hasProjectiveDimensionLT_X₃_iff j hP).symm)
 simp only[projectiveDimension,i6]
private theorem ei {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B) :
 finitisticDimension A=finitisticDimension B ∧bigFinitisticDimension A=bigFinitisticDimension B:=by
 let F:ModuleCat.{u} A ≌ ModuleCat.{u} B:=(b0 e).symm
 have kn:∀ M:ModuleCat.{u} A,projectiveDimension (F.functor.obj M) =projectiveDimension M:=ge F
 have gz:∀ M:ModuleCat.{u} A,Module.Finite B (F.functor.obj M)↔Module.Finite A M:=by
  intro M;let M':ModuleCat.{u} B:=F.functor.obj M;let nE : ↥M→↥M':=fun x=>x
  let o3 : ↥M'→↥M:=fun x=>x
  constructor
  · rintro⟨⟨s,hs⟩⟩
    classical
    refine⟨⟨s.image o3,top_unique fun m _=>?_⟩⟩
    have hm:nE m∈Submodule.span B (s:Set M'):=hs ▸ Submodule.mem_top
    exact Submodule.span_induction (p:=fun x _=>o3 x∈Submodule.span A (s.image o3:Set ↥M))
     (fun x hx=>Submodule.subset_span (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
     (Submodule.zero_mem _) (fun _ _ _ _ hx hy=>Submodule.add_mem _ hx hy)
     (fun b x _ hx=>Submodule.smul_mem _ (e.symm b) hx) hm
  · rintro⟨⟨s,hs⟩⟩
    classical
    refine⟨⟨s.image nE,top_unique fun m _=>?_⟩⟩
    have hm:o3 m∈Submodule.span A (s:Set M):=hs ▸ Submodule.mem_top
    refine Submodule.span_induction (p:=fun x _=>nE x∈Submodule.span B (s.image nE:Set ↥M'))
     (fun x hx=>Submodule.subset_span (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
     (Submodule.zero_mem _) (fun _ _ _ _ hx hy=>Submodule.add_mem _ hx hy)
     (fun a x _ hx=>?_) hm
    have iE:nE (a•x)=(e a)•nE x:=by change a•x=e.symm (e a)•x;rw[e.symm_apply_apply]
    rw[iE];exact Submodule.smul_mem _ (e a) hx
 have nU:{d:dF ℕ∞ | ∃ M:ModuleCat.{u} A,
                                   Module.Finite A M∧projectiveDimension M≠⊤ ∧
                                     projectiveDimension M=d} =
  {d:dF ℕ∞ | ∃ N:ModuleCat.{u} B,
   Module.Finite B N∧projectiveDimension N≠⊤∧projectiveDimension N=d}:=by
  ext d
  constructor
  · rintro⟨M,qV,hMt,rfl⟩;exact⟨F.functor.obj M,(gz M).mpr qV,by rwa[kn],kn M⟩
  · rintro⟨N,hNf,hNt,rfl⟩;let M:ModuleCat.{u} A:=F.inverse.obj N
    have iso:F.functor.obj M≅N:=F.counitIso.app N
    have hMN:projectiveDimension M=projectiveDimension N:=
     (kn M).symm.trans (projectiveDimension_eq_of_iso iso)
    have qV:Module.Finite B (F.functor.obj M):=ca iso.toLinearEquiv.symm
    exact⟨M,(gz M).mp qV,hMN.symm ▸ hNt,hMN⟩
 have oq:{d:dF ℕ∞ | ∃ M:ModuleCat.{u} A,projectiveDimension M≠⊤∧projectiveDimension M=d} =
  {d:dF ℕ∞ | ∃ N:ModuleCat.{u} B,projectiveDimension N≠⊤∧projectiveDimension N=d}:=by
  ext d
  constructor
  · rintro⟨M,hMt,rfl⟩;exact⟨F.functor.obj M,by rwa[kn],kn M⟩
  · rintro⟨N,hNt,rfl⟩;let M:ModuleCat.{u} A:=F.inverse.obj N
    have hMN:projectiveDimension M=projectiveDimension N:=
     (kn M).symm.trans (projectiveDimension_eq_of_iso (F.counitIso.app N))
    exact⟨M,hMN.symm ▸ hNt,hMN⟩
 exact⟨ac sSup nU,ac sSup oq⟩
private theorem dX {A B : Type u} [Ring A] [Ring B]
 (E : ModuleCat.{u} A ≌ ModuleCat.{u} B) (X : ModuleCat.{u} A)
 (hX : IsIndecomposable X) : IsIndecomposable (E.functor.obj X) := by
 refine⟨fun h0=>hX.1 (IsZero.of_iso (E.inverse.map_isZero h0) (E.unitIso.app X)),fun Y Z ⟨hYZ⟩=>?_⟩
 have o9:E.inverse.obj (biprod Y Z)≅biprod (E.inverse.obj Y) (E.inverse.obj Z):=
  {hom:=biprod.lift (E.inverse.map biprod.fst) (E.inverse.map biprod.snd)
   inv:=biprod.desc (E.inverse.map biprod.inl) (E.inverse.map biprod.inr)
   hom_inv_id:=by
    have _:E.inverse.Additive:=E.inverse.additive_of_preserves_binary_products
    rw[biprod.lift_desc,← E.inverse.map_comp,← E.inverse.map_comp,← E.inverse.map_add,
     biprod.total,E.inverse.map_id]
   inv_hom_id:=by
    apply biprod.hom_ext'<;>apply biprod.hom_ext<;>
     simp [← E.inverse.map_comp]}
 rcases hX.2 (E.inverse.obj Y) (E.inverse.obj Z)
  ⟨(E.unitIso.app X).trans ((E.inverse.mapIso hYZ).trans o9)⟩ with hY|hZ
 · exact Or.inl (IsZero.of_iso (E.functor.map_isZero hY) (E.counitIso.app Y).symm)
 · exact Or.inr (IsZero.of_iso (E.functor.map_isZero hZ) (E.counitIso.app Z).symm)
private theorem cL {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B)
 (N : ModuleCat.{u} B) (hN : IsBasicModule N) : IsBasicModule ((aZ e.toRingHom).obj N):=by
 let F:=b0 e;rcases hN with⟨n,S,hind,hne,⟨iso⟩⟩
 let P₁:ModuleCat.{u} A:=F.functor.obj (ap B (∀ i:Fin n,S i))
 let P₂:ModuleCat.{u} A:=ap A (∀ i:Fin n,F.functor.obj (S i));let piIso:P₁≅P₂:=
  {hom:=ofHom (X:=P₁) (Y:=P₂)
    {toFun:=fun x=>x,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
   inv:=ofHom (X:=P₂) (Y:=P₁) {toFun:=fun x=>x,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
   hom_inv_id:=rfl
   inv_hom_id:=rfl}
 exact⟨n,fun i=>F.functor.obj (S i),fun i=>dX F (S i) (hind i),
  fun i j jD=>⟨fun h=>(hne i j jD).false
   ((F.unitIso.app (S i)).trans ((F.inverse.mapIso h).trans (F.unitIso.app (S j)).symm))⟩,
  ⟨(F.functor.mapIso (iso.trans (d0 S))).trans (piIso.trans (d0 _).symm)⟩⟩
private theorem fB {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B) (N : ModuleCat.{u} B) :
 IsBasicModule ((aZ e.toRingHom).obj N)↔IsBasicModule N:=by
 refine⟨fun h=>?_,cL e N⟩
 have h':=cL e.symm ((aZ e.toRingHom).obj N) h;exact bV ((b0 e).unitIso.app N).symm h'
private theorem cC {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B) (N : ModuleCat.{u} B) :
 projectiveDimension ((aZ e.toRingHom).obj N) =projectiveDimension N :=
 ge (b0 e) N

/-! ### Constructing and Splitting Bimodules over `A ⊗[k] Aᵐᵒᵖ` -/

private structure b5 (k A B : Type u) [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] where
 carrier:Type u
 [ag:aD carrier]
 [mK:Module k carrier]
 [mL:Module A carrier]
 [tL:IsScalarTower k A carrier]
 [mR:Module B carrier]
 [tR:IsScalarTower k B carrier]
 smul_comm:∀(a:A) (b:B) (x:carrier),a•(b•x)=b•(a•x)
private structure bA {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) where
 val:S.carrier
private instance {k A B : Type u} [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
 (S : b5 k A B) : aD (bA S) :=
 let g:=S.ag
 {add:=fun x y=>⟨@Add.add _ g.toAdd x.val y.val⟩
  zero:=⟨@Zero.zero _ g.toZero⟩
  neg:=fun x=>⟨@Neg.neg _ g.toNeg x.val⟩
  sub:=fun x y=>⟨@Sub.sub _ g.toSub x.val y.val⟩
  nsmul:=fun n x=>⟨g.nsmul n x.val⟩
  zsmul:=fun n x=>⟨g.zsmul n x.val⟩
  add_assoc:=fun x y z=>ac bA.mk (g.add_assoc x.val y.val z.val)
  zero_add:=fun x=>ac bA.mk (g.zero_add x.val)
  add_zero:=fun x=>ac bA.mk (g.add_zero x.val)
  add_comm:=fun x y=>ac bA.mk (g.add_comm x.val y.val)
  sub_eq_add_neg:=fun x y=>ac bA.mk (g.sub_eq_add_neg x.val y.val)
  nsmul_zero:=fun x=>ac bA.mk (g.nsmul_zero x.val)
  nsmul_succ:=fun n x=>ac bA.mk (g.nsmul_succ n x.val)
  zsmul_zero':=fun x=>ac bA.mk (g.zsmul_zero' x.val)
  zsmul_succ':=fun n x=>ac bA.mk (g.zsmul_succ' n x.val)
  zsmul_neg':=fun n x=>ac bA.mk (g.zsmul_neg' n x.val)
  neg_add_cancel:=fun x=>ac bA.mk (g.neg_add_cancel x.val)}
private instance {k A B : Type u} [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
 (S : b5 k A B) : Module k (bA S) :=
 {smul:=fun c x=>⟨@SMul.smul _ _ S.mK.toSMul c x.val⟩
  one_smul:=fun x=>ac bA.mk (S.mK.one_smul x.val)
  mul_smul:=fun c d x=>ac bA.mk (S.mK.mul_smul c d x.val)
  smul_zero:=fun c=>ac bA.mk (S.mK.smul_zero c)
  smul_add:=fun c x y=>ac bA.mk (S.mK.smul_add c x.val y.val)
  add_smul:=fun c d x=>ac bA.mk (S.mK.add_smul c d x.val)
  zero_smul:=fun x=>ac bA.mk (S.mK.zero_smul x.val)}
private instance {k A B : Type u} [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
 (S : b5 k A B) : Module A (bA S) :=
 {smul:=fun a x=>⟨@SMul.smul _ _ S.mL.toSMul a x.val⟩
  one_smul:=fun x=>ac bA.mk (S.mL.one_smul x.val)
  mul_smul:=fun a b x=>ac bA.mk (S.mL.mul_smul a b x.val)
  smul_zero:=fun a=>ac bA.mk (S.mL.smul_zero a)
  smul_add:=fun a x y=>ac bA.mk (S.mL.smul_add a x.val y.val)
  add_smul:=fun a b x=>ac bA.mk (S.mL.add_smul a b x.val)
  zero_smul:=fun x=>ac bA.mk (S.mL.zero_smul x.val)}
private instance {k A B : Type u} [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
 (S : b5 k A B) : IsScalarTower k A (bA S) :=
 ⟨fun c a x=>ac bA.mk (S.tL.smul_assoc c a x.val)⟩
private structure ck {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) where
 val:S.carrier
private instance {k A B : Type u} [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
 (S : b5 k A B) : aD (ck S) :=
 let g:=S.ag
 {add:=fun x y=>⟨@Add.add _ g.toAdd x.val y.val⟩
  zero:=⟨@Zero.zero _ g.toZero⟩
  neg:=fun x=>⟨@Neg.neg _ g.toNeg x.val⟩
  sub:=fun x y=>⟨@Sub.sub _ g.toSub x.val y.val⟩
  nsmul:=fun n x=>⟨g.nsmul n x.val⟩
  zsmul:=fun n x=>⟨g.zsmul n x.val⟩
  add_assoc:=fun x y z=>ac ck.mk (g.add_assoc x.val y.val z.val)
  zero_add:=fun x=>ac ck.mk (g.zero_add x.val)
  add_zero:=fun x=>ac ck.mk (g.add_zero x.val)
  add_comm:=fun x y=>ac ck.mk (g.add_comm x.val y.val)
  sub_eq_add_neg:=fun x y=>ac ck.mk (g.sub_eq_add_neg x.val y.val)
  nsmul_zero:=fun x=>ac ck.mk (g.nsmul_zero x.val)
  nsmul_succ:=fun n x=>ac ck.mk (g.nsmul_succ n x.val)
  zsmul_zero':=fun x=>ac ck.mk (g.zsmul_zero' x.val)
  zsmul_succ':=fun n x=>ac ck.mk (g.zsmul_succ' n x.val)
  zsmul_neg':=fun n x=>ac ck.mk (g.zsmul_neg' n x.val)
  neg_add_cancel:=fun x=>ac ck.mk (g.neg_add_cancel x.val)}
private instance {k A B : Type u} [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
 (S : b5 k A B) : Module B (ck S) :=
 {smul:=fun b x=>⟨@SMul.smul _ _ S.mR.toSMul b x.val⟩
  one_smul:=fun x=>ac ck.mk (S.mR.one_smul x.val)
  mul_smul:=fun a b x=>ac ck.mk (S.mR.mul_smul a b x.val)
  smul_zero:=fun b=>ac ck.mk (S.mR.smul_zero b)
  smul_add:=fun b x y=>ac ck.mk (S.mR.smul_add b x.val y.val)
  add_smul:=fun a b x=>ac ck.mk (S.mR.add_smul a b x.val)
  zero_smul:=fun x=>ac ck.mk (S.mR.zero_smul x.val)}
private def b5.leftAlgHom {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) : A →ₐ[k] Module.End k (bA S) :=
 Algebra.lsmul k k (bA S)
private def b5.rightAlgHom {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) : Aᵐᵒᵖ →ₐ[k] Module.End k (bA S) where
 toFun b:=
  {toFun:=fun x=>⟨@SMul.smul _ _ S.mR.toSMul (eR b) x.val⟩
   map_add':=fun x y=>ac bA.mk (S.mR.smul_add (eR b) x.val y.val)
   map_smul':=fun c x=>ac bA.mk (by
    have h1:@SMul.smul _ _ S.mR.toSMul (c•eR b) x.val =
      @SMul.smul _ _ S.mK.toSMul c (@SMul.smul _ _ S.mR.toSMul (eR b) x.val):=
     S.tR.smul_assoc c (eR b) x.val
    have mD:@SMul.smul _ _ S.mR.toSMul (c•(1:B)) x.val=@SMul.smul _ _ S.mK.toSMul c x.val:=
     (S.tR.smul_assoc c (1:B) x.val).trans (ac (@SMul.smul _ _ S.mK.toSMul c) (S.mR.one_smul x.val))
    have qx:c•eR b=eR b*(c•(1:B)):=by rw[Algebra.smul_def,Algebra.smul_def,mul_one,Algebra.commutes]
    have h3:@SMul.smul _ _ S.mR.toSMul (c•eR b) x.val =
      @SMul.smul _ _ S.mR.toSMul (eR b) (@SMul.smul _ _ S.mK.toSMul c x.val):=
     (ac (fun r=>@SMul.smul _ _ S.mR.toSMul r x.val) qx).trans
      ((S.mR.mul_smul (eR b) (c•(1:B)) x.val).trans (ac (@SMul.smul _ _ S.mR.toSMul (eR b)) mD))
    exact h3.symm.trans h1)}
 map_one':=cg fun x=>ac bA.mk ((ac (fun b=>@SMul.smul _ _ S.mR.toSMul b x.val) eR.map_one).trans
   (S.mR.one_smul x.val))
 map_mul' f8 gl:=cg fun x=>ac bA.mk
  ((ac (fun b=>@SMul.smul _ _ S.mR.toSMul b x.val) (eR.map_mul f8 gl)).trans
   (S.mR.mul_smul (eR f8) (eR gl) x.val))
 map_zero':=cg fun x=>ac bA.mk ((ac (fun b=>@SMul.smul _ _ S.mR.toSMul b x.val) eR.map_zero).trans
   (S.mR.zero_smul x.val))
 map_add' f8 gl:=cg fun x=>ac bA.mk
  ((ac (fun b=>@SMul.smul _ _ S.mR.toSMul b x.val) (eR.map_add f8 gl)).trans
   (S.mR.add_smul (eR f8) (eR gl) x.val))
 commutes' c:=cg fun x=>ac bA.mk ((ac (fun r=>@SMul.smul _ _ S.mR.toSMul r x.val)
    ((eR.commutes c).trans (Algebra.algebraMap_eq_smul_one c))).trans
   ((S.tR.smul_assoc c (1:B) x.val).trans
    (ac (@SMul.smul _ _ S.mK.toSMul c) (S.mR.one_smul x.val))))
private noncomputable def b5.ah {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) :
 TensorProduct k A (b6 A) →ₐ[k] Module.End k (bA S) :=
 Algebra.TensorProduct.algHomOfLinearMapTensorProduct (TensorProduct.lift
   {toFun:=fun a=>
     {toFun:=fun b=>S.leftAlgHom a*S.rightAlgHom eR b
      map_add':=fun f8 gl=>by rw[map_add,mul_add]
      map_smul':=fun c b=>by rw[map_smul,mul_smul_comm];rfl}
    map_add':=fun dw eg=>cg fun b=>by
     change S.leftAlgHom (dw+eg)*S.rightAlgHom eR b =
      S.leftAlgHom dw*S.rightAlgHom eR b+S.leftAlgHom eg*S.rightAlgHom eR b
     rw[map_add,add_mul]
    map_smul':=fun c a=>cg fun b=>by
     change S.leftAlgHom (c•a)*S.rightAlgHom eR b =c•(S.leftAlgHom a*S.rightAlgHom eR b)
     rw[map_smul,smul_mul_assoc]})
  (fun dw eg f8 gl=>cg fun x=>ac bA.mk (by
   have hm:eR (f8*gl)=eR f8*eR gl:=eR.map_mul f8 gl
   exact((ac (fun r=>@SMul.smul _ _ S.mL.toSMul (dw*eg)
     (@SMul.smul _ _ S.mR.toSMul r x.val)) hm).trans
    ((ac (@SMul.smul _ _ S.mL.toSMul (dw*eg)) (S.mR.mul_smul (eR f8) (eR gl) x.val)).trans
     ((S.mL.mul_smul dw eg _).trans (ac (@SMul.smul _ _ S.mL.toSMul dw)
       (S.smul_comm eg (eR f8) _)))))))
  (cg fun x=>ac bA.mk ((ac (fun r=>@SMul.smul _ _ S.mL.toSMul (1:A)
     (@SMul.smul _ _ S.mR.toSMul r x.val)) eR.map_one).trans
    ((ac (@SMul.smul _ _ S.mL.toSMul (1:A)) (S.mR.one_smul x.val)).trans (S.mL.one_smul x.val))))
private theorem b5.toAlgHom_tmul {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) (a : A) (b : Aᵐᵒᵖ) (x : bA S) :
 ((S.ah eR) (a⊗ₜ[k]b) x).val =
 @SMul.smul _ _ S.mL.toSMul a (@SMul.smul _ _ S.mR.toSMul (eR b) x.val) :=
 rfl
private structure cj {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) where
 ol:bA S
private instance {k A B : Type u} [aY k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
 (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) : aD (cj S eR) where
 add x y:=⟨x.ol+y.ol⟩
 zero:=⟨0⟩
 neg x:=⟨-x.ol⟩
 sub x y:=⟨x.ol-y.ol⟩
 nsmul n x:=⟨n•x.ol⟩
 zsmul n x:=⟨n•x.ol⟩
 add_assoc x y z:=ac cj.mk (add_assoc x.ol y.ol z.ol)
 zero_add x:=ac cj.mk (bI x.ol)
 add_zero x:=ac cj.mk (a3 x.ol)
 add_comm x y:=ac cj.mk (add_comm x.ol y.ol)
 sub_eq_add_neg x y:=ac cj.mk (sub_eq_add_neg x.ol y.ol)
 nsmul_zero x:=ac cj.mk (zero_nsmul x.ol)
 nsmul_succ n x:=ac cj.mk (succ_nsmul x.ol n)
 zsmul_zero' x:=ac cj.mk (zero_zsmul x.ol)
 zsmul_succ' n x:=ac cj.mk (SubNegMonoid.zsmul_succ' n x.ol)
 zsmul_neg' n x:=ac cj.mk (SubNegMonoid.zsmul_neg' n x.ol)
 neg_add_cancel x:=ac cj.mk (neg_add_cancel x.ol)
private noncomputable instance {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) : Module (av k A (b6 A)) (cj S eR) where
 smul t x:=⟨(S.ah eR t) x.ol⟩
 one_smul x:=ac cj.mk (by rw[map_one];rfl)
 mul_smul cV c6 x:=ac cj.mk (by rw[map_mul];rfl)
 smul_zero t:=ac cj.mk (bk _)
 smul_add t x y:=ac cj.mk (bS _ x.ol y.ol)
 add_smul cV c6 x:=ac cj.mk (by rw[map_add];rfl)
 zero_smul x:=ac cj.mk (by rw[map_zero];rfl)
private noncomputable def b5.m {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) : ModuleCat.{u} (av k A (b6 A)) :=
 ap (av k A (b6 A)) (cj S eR)
private noncomputable def b5.li {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) : bo k A (S.m eR)≅ap A (bA S) where
 hom:=ofHom (X:=bo k A (S.m eR)) (Y:=ap A (bA S))
  {toFun:=fun x=>x.ol,map_add':=fun _ _=>rfl
   map_smul':=fun a x=>ac bA.mk ((ac (fun r=>@SMul.smul _ _ S.mL.toSMul a
      (@SMul.smul _ _ S.mR.toSMul r x.ol.val)) eR.map_one).trans
     (ac (@SMul.smul _ _ S.mL.toSMul a) (S.mR.one_smul x.ol.val)))}
 inv:=ofHom (X:=ap A (bA S)) (Y:=bo k A (S.m eR))
  {toFun:=fun x=>⟨x⟩,map_add':=fun _ _=>rfl
   map_smul':=fun a x=>ac cj.mk (ac bA.mk ((ac (fun r=>@SMul.smul _ _ S.mL.toSMul a
      (@SMul.smul _ _ S.mR.toSMul r x.val)) eR.map_one).trans
     (ac (@SMul.smul _ _ S.mL.toSMul a) (S.mR.one_smul x.val))).symm)}
 hom_inv_id:=rfl
 inv_hom_id:=rfl
private noncomputable def b5.leftIsoOf {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B)
 {M : Type u} [aD M] [Module A M] (h : S.carrier = M)
 (gB : ∀ x y : S.carrier, cast h (@Add.add _ S.ag.toAdd x y) = cast h x + cast h y)
 (j3 : ∀ (a : A) (x : S.carrier), cast h (@SMul.smul _ _ S.mL.toSMul a x) = a • cast h x) :
 leftRestrict k A (S.m eR)≅ap A M :=
 (S.li eR).trans (LinearEquiv.toModuleIso
   {toFun:=fun x=>cast h x.val,invFun:=fun m=>⟨cast h.symm m⟩,map_add':=fun x y=>gB x.val y.val
    map_smul':=fun a x=>j3 a x.val
    left_inv:=fun x=>ac bA.mk (by subst h;rfl)
    right_inv:=fun m=>by subst h;rfl})
private noncomputable def b5.ri {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) : bc k A (S.m eR) ≅
 (aZ eR.toRingHom).obj (ap B (ck S)) where
 hom:=ofHom (X:=bc k A (S.m eR)) (Y:=(aZ eR.toRingHom).obj (ap B (ck S)))
  {toFun:=fun x=>⟨x.ol.val⟩,map_add':=fun _ _=>rfl
   map_smul':=fun b x=>ac ck.mk (S.mL.one_smul (@SMul.smul _ _ S.mR.toSMul (eR b) x.ol.val))}
 inv:=ofHom (X:=(aZ eR.toRingHom).obj (ap B (ck S))) (Y:=bc k A (S.m eR))
  {toFun:=fun x=>⟨⟨x.val⟩⟩,map_add':=fun _ _=>rfl
   map_smul':=fun b x=>ac cj.mk (ac bA.mk
    (S.mL.one_smul (@SMul.smul _ _ S.mR.toSMul (eR b) x.val)).symm)}
 hom_inv_id:=rfl
 inv_hom_id:=rfl
private noncomputable def b5.rightModIsoOf {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) {N : Type u} [aD N] [Module B N] (h : S.carrier = N)
 (gB : ∀ x y : S.carrier, cast h (@Add.add _ S.ag.toAdd x y) = cast h x + cast h y)
 (j3 : ∀ (b : B) (x : S.carrier), cast h (@SMul.smul _ _ S.mR.toSMul b x) = b • cast h x) :
 ModuleCat.of B (ck S)≅ap B N :=
 LinearEquiv.toModuleIso
  {toFun:=fun x=>cast h x.val,invFun:=fun n=>⟨cast h.symm n⟩,map_add':=fun x y=>gB x.val y.val
   map_smul':=fun b x=>j3 b x.val
   left_inv:=fun x=>ac ck.mk (by subst h;rfl)
   right_inv:=fun n=>by subst h;rfl}
private theorem b5.isIndecomposable_of_end {k A B : Type u} [aY k] [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (S : b5 k A B) (eR : Aᵐᵒᵖ ≃ₐ[k] B) (j6 : ci S.carrier)
 (jg : ∀ f : S.carrier → S.carrier, (∀ x y, @Add.add S.carrier S.ag.toAdd (f x) (f y) =
 f (@Add.add S.carrier S.ag.toAdd x y)) →
 (∀ (a : A) (x : S.carrier), f (@SMul.smul A S.carrier S.mL.toSMul a x) =
 @SMul.smul A S.carrier S.mL.toSMul a (f x)) →
 (∀ (b : B) (x : S.carrier), f (@SMul.smul B S.carrier S.mR.toSMul b x) =
 @SMul.smul B S.carrier S.mR.toSMul b (f x)) → (∀ x, f (f x) = f x) →
 (∀ x, f x = @Zero.zero S.carrier S.ag.toZero) ∨ (∀ x, f x = x)) : IsIndecomposable (S.m eR):=by
 have qU:ci (cj S eR):=
  let⟨x,y,hxy⟩:=j6
  ⟨⟨⟨x⟩⟩,⟨⟨y⟩⟩,fun h=>hxy (ac (fun z:cj S eR=>z.ol.val) h)⟩
 refine @cG _ _ (cj S eR) _ _ qU (fun φ hφ=>?_)
 let f:S.carrier→S.carrier:=fun x=>(φ ⟨⟨x⟩⟩).ol.val
 have hL:∀(a:A) (x:S.carrier),f (@SMul.smul A S.carrier S.mL.toSMul a x) =
    @SMul.smul A S.carrier S.mL.toSMul a (f x):=by
  intro a x;have h1:=ac (fun z:cj S eR=>z.ol.val) (φ.map_smul (ax a) ⟨⟨x⟩⟩)
  have iE:∀ y:S.carrier,(((ax a:av k A Aᵐᵒᵖ) •(⟨⟨y⟩⟩:cj S eR)).ol.val) =
     @SMul.smul A S.carrier S.mL.toSMul a y:=fun y=>by
   exact(ac (fun r=>@SMul.smul _ _ S.mL.toSMul a
    (@SMul.smul _ _ S.mR.toSMul r y)) eR.map_one).trans
    (ac (@SMul.smul _ _ S.mL.toSMul a) (S.mR.one_smul y))
  exact(ac f (iE x)).symm.trans (h1.trans (iE (f x)))
 have hR:∀(b:B) (x:S.carrier),f (@SMul.smul B S.carrier S.mR.toSMul b x) =
    @SMul.smul B S.carrier S.mR.toSMul b (f x):=by
  intro b x;have h1:=ac (fun z:cj S eR=>z.ol.val) (φ.map_smul (bw (eR.symm b)) ⟨⟨x⟩⟩)
  have iE:∀ y:S.carrier,(((bw (eR.symm b):av k A Aᵐᵒᵖ) •(⟨⟨y⟩⟩:cj S eR)).ol.val) =
     @SMul.smul B S.carrier S.mR.toSMul b y:=fun y=>by
   exact(S.mL.one_smul (@SMul.smul _ _ S.mR.toSMul (eR (eR.symm b)) y)).trans
    (ac (fun r=>@SMul.smul _ _ S.mR.toSMul r y) (eR.apply_symm_apply b))
  exact(ac f (iE x)).symm.trans (h1.trans (iE (f x)))
 have gB:∀ x y,@Add.add S.carrier S.ag.toAdd (f x) (f y) =
   f (@Add.add S.carrier S.ag.toAdd x y):=fun x y=>
  (ac (fun z:cj S eR=>z.ol.val) (φ.map_add ⟨⟨x⟩⟩ ⟨⟨y⟩⟩)).symm
 have lf:∀ x,f (f x)=f x:=fun x=>ac (fun ψ : cj S eR→ₗ[av k A Aᵐᵒᵖ]cj S eR=>(ψ ⟨⟨x⟩⟩).ol.val) hφ
 rcases jg f gB hL hR lf with h0|h1
 · left;ext⟨⟨x⟩⟩;exact ac (fun v=>(⟨⟨v⟩⟩:cj S eR)) (h0 x)
 · right;ext⟨⟨x⟩⟩;exact ac (fun v=>(⟨⟨v⟩⟩:cj S eR)) (h1 x)
private theorem cz {k A : Type u} [aY k] [Ring A] [Algebra k A]
 (W : ModuleCat.{u} (av k A (b6 A))) (a : A) (b : Aᵐᵒᵖ) (w : W) : (ax a:av k A Aᵐᵒᵖ) •
 ((bw b:av k A Aᵐᵒᵖ)•w) =(bw b:av k A Aᵐᵒᵖ) •((ax a:av k A Aᵐᵒᵖ)•w):=by
 rw[← mul_smul,← mul_smul];have ib:(ax a:av k A Aᵐᵒᵖ)*bw b =includeRight b*ax a:=by
  change(a⊗ₜ[k](1:Aᵐᵒᵖ))*((1:A)⊗ₜ[k]b) =((1:A)⊗ₜ[k]b)*(a⊗ₜ[k](1:Aᵐᵒᵖ))
  simp [Algebra.TensorProduct.tmul_mul_tmul]
 rw[ib]
private theorem gw {k A : Type u} [aY k] [Ring A] [Algebra k A] (W : ModuleCat.{u} (av k A (b6 A)))
 (hW : IsIndecomposable W) (e : A) (he : e * e = e) (nl : ∀ (a : A) (w : W),
 (ax e : av k A Aᵐᵒᵖ) • w = w → (ax e : av k A Aᵐᵒᵖ) • ((ax a : av k A Aᵐᵒᵖ) • w) =
 (ax a : av k A Aᵐᵒᵖ) • w) (nj : ∀ (a : A) (w : W), (ax e : av k A Aᵐᵒᵖ) • w = 0 →
 (ax e : av k A Aᵐᵒᵖ) • ((ax a : av k A Aᵐᵒᵖ) • w) = 0)
 (hne : ∃ w : W, (ax e : av k A Aᵐᵒᵖ) • w ≠ 0) : ∀ w:W,(ax e:av k A Aᵐᵒᵖ)•w=w:=by
 let E:av k A Aᵐᵒᵖ:=ax e;have ox:∀ w:W,E•(E•w)=E•w:=fun w=>by rw[← mul_smul,← map_mul,he]
 have j3:∀(t:av k A Aᵐᵒᵖ) (w:W),E•(t•w)=t•(E•w):=by
  intro t;refine TensorProduct.induction_on (motive:=fun t=>∀ w:W,E•(t•w)=t•(E•w)) t ?_ ?_ ?_
  · intro w;have z:=zero_smul (av k A Aᵐᵒᵖ) (A:=W);rw[z,smul_zero,z]
  · intro a b w;have pk:a⊗ₜ[k]b=(ax a:av k A Aᵐᵒᵖ)*bw b:=by
     change a⊗ₜ[k]b=(a⊗ₜ[k](1:Aᵐᵒᵖ))*((1:A)⊗ₜ[k]b);simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw[pk,mul_smul,mul_smul];let u:W:=(bw b:av k A Aᵐᵒᵖ)•w;have hu:u=E•u+(u-E•u):=by abel
    have h1:E•((ax a:av k A Aᵐᵒᵖ)•(E•u)) =(ax a:av k A Aᵐᵒᵖ)•(E•u):=nl a (E•u) (ox u)
    have h2:E•((ax a:av k A Aᵐᵒᵖ)•(u-E•u))=0:=nj a (u-E•u) (by rw[smul_sub,ox u,sub_self])
    have h3:E•((ax a:av k A Aᵐᵒᵖ)•u) =(ax a:av k A Aᵐᵒᵖ)•(E•u):=by
     conv_lhs=>rw[hu,smul_add,smul_add,h1,h2,add_zero]
    rw[h3];exact ac ((ax a:av k A Aᵐᵒᵖ) • ·) (cz W e b w)
  · intro x y hx hy w;simp [add_smul,smul_add,hx,hy]
 let p:W→ₗ[av k A Aᵐᵒᵖ]W:=
  {toFun:=fun w=>E•w,map_add':=fun x y=>b1 E x y,map_smul':=fun t w=>j3 t w}
 let U:cc (av k A Aᵐᵒᵖ) W:=LinearMap.range p;let V:cc (av k A Aᵐᵒᵖ) W:=bD p
 let re:U×V→ₗ[av k A Aᵐᵒᵖ]W:=U.subtype.coprod V.subtype;have jI:Function.Bijective re:=by
  refine⟨?_,?_⟩
  · rintro⟨⟨nu,im,rfl⟩,⟨dM,h6⟩⟩ ⟨⟨lo,il,rfl⟩,⟨dU,h8⟩⟩ h;have q8:p im=p il:=by
     have:=ac p h
     change p (p im+dM)=p (p il+dU) at this;rw[map_add,map_add,h6,h8,add_zero,add_zero]at this
     simpa [p,ox] using this
    have hv:dM=dU:=by
     change p im+dM=p il+dU at h;rw[q8]at h
     exact add_left_cancel h
    exact co (aK q8) (aK hv)
  · intro w;have hm:w-p w∈V:=by change E•(w-E•w)=0;rw[smul_sub,ox,sub_self]
    refine⟨(⟨p w,w,rfl⟩,⟨w-p w,hm⟩),?_⟩
    change p w+(w-p w)=w
    abel
 rcases((bY W).mp hW).2 U V ⟨(LinearEquiv.ofBijective re jI).symm⟩ with hU|hV
 · rcases hne with⟨kL,oh⟩
   exact False.elim (oh (ac Subtype.val (hU.elim ⟨p kL,kL,rfl⟩ 0)))
 · intro w;have gY:w-p w∈V:=by change E•(w-E•w)=0;rw[smul_sub,ox,sub_self]
   have hw:(⟨w-p w,gY⟩:V)=0:=hV.elim _ _;have hw:w-E•w=0:=ac Subtype.val hw
   exact(sub_eq_zero.mp hw).symm
private structure ba {A : Type u} [Ring A] (e : A) where
 val:A
 prop:val*e=val
private theorem ba.ext {A : Type u} [Ring A] {e : A} {x y : ba e} (h : x.val = y.val) : x = y := by
 cases x;cases y;cases h;rfl
private instance gC {A : Type u} [Ring A] (e : A)
 [h : Fact (e * e = e ∧ ∀ x : A, x * e = e * x)] : Ring (ba e) where
 add x y:=⟨x.val+y.val,by rw[add_mul,x.prop,y.prop]⟩
 add_assoc x y z:=ba.ext (add_assoc x.val y.val z.val)
 zero:=⟨0,cJ e⟩
 zero_add x:=ba.ext (bI x.val)
 add_zero x:=ba.ext (a3 x.val)
 nsmul n x:=⟨n•x.val,by rw[nsmul_eq_mul,mul_assoc,x.prop,← nsmul_eq_mul]⟩
 nsmul_zero x:=ba.ext (zero_nsmul x.val)
 nsmul_succ n x:=ba.ext (succ_nsmul x.val n)
 add_comm x y:=ba.ext (add_comm x.val y.val)
 neg x:=⟨-x.val,by rw[neg_mul,x.prop]⟩
 sub x y:=⟨x.val-y.val,by rw[sub_mul,x.prop,y.prop]⟩
 sub_eq_add_neg x y:=ba.ext (sub_eq_add_neg x.val y.val)
 zsmul n x:=⟨n•x.val,by rw[zsmul_eq_mul,mul_assoc,x.prop,← zsmul_eq_mul]⟩
 zsmul_zero' x:=ba.ext (zero_zsmul x.val)
 zsmul_succ' n x:=ba.ext (SubNegMonoid.zsmul_succ' n x.val)
 zsmul_neg' n x:=ba.ext (SubNegMonoid.zsmul_neg' n x.val)
 neg_add_cancel x:=ba.ext (neg_add_cancel x.val)
 mul x y:=⟨x.val*y.val,by rw[mul_assoc,y.prop]⟩
 mul_assoc x y z:=ba.ext (mul_assoc x.val y.val z.val)
 one:=⟨e,h.out.1⟩
 one_mul x:=ba.ext ((h.out.2 x.val).symm.trans x.prop)
 mul_one x:=ba.ext x.prop
 zero_mul x:=ba.ext (cJ x.val)
 mul_zero x:=ba.ext (a2 x.val)
 left_distrib x y z:=ba.ext (mul_add x.val y.val z.val)
 right_distrib x y z:=ba.ext (add_mul x.val y.val z.val)
private def gN {A : Type u} [Ring A] (e : A) [he : Fact (e * e = e ∧ ∀ x : A, x * e = e * x)]
 [h1e : Fact ((1 - e) * (1 - e) = 1 - e ∧ ∀ x : A, x * (1 - e) = (1 - e) * x)] :
 A≃+* ba e×ba (1-e) where
 toFun x:=(⟨x*e,by rw[mul_assoc,he.out.1]⟩,⟨x*(1-e),by rw[mul_assoc,h1e.out.1]⟩)
 invFun p:=p.1.val+p.2.val
 left_inv x:=by change x*e+x*(1-e)=x;rw[← mul_add,add_sub_cancel,mul_one]
 right_inv p:=co (ba.ext (by
   have rF:(1-e)*e=0:=by rw[sub_mul,one_mul,he.out.1,sub_self]
   change(p.1.val+p.2.val)*e=p.1.val
   rw[add_mul,p.1.prop,← p.2.prop,mul_assoc,rF,mul_zero,add_zero]))
  (ba.ext (by
   have kT:e*(1-e)=0:=by rw[mul_sub,mul_one,he.out.1,sub_self]
   change(p.1.val+p.2.val)*(1-e)=p.2.val
   rw[add_mul,p.2.prop,← p.1.prop,mul_assoc,kT,mul_zero,zero_add]))
 map_mul' x y:=co (ba.ext (by
   change x*y * e=x*e * (y*e)
   rw[← mul_assoc (x*e),mul_assoc x e y,← he.out.2 y,← mul_assoc x y e,
    mul_assoc (x*y) e e,he.out.1]))
  (ba.ext (by
   change x*y * (1-e)=x*(1-e)*(y*(1-e))
   rw[← mul_assoc (x*(1-e)),mul_assoc x (1-e) y,← h1e.out.2 y,
    ← mul_assoc x y (1-e),mul_assoc (x*y) (1-e) (1-e),h1e.out.1]))
 map_add' x y:=co (ba.ext (add_mul x y e)) (ba.ext (add_mul x y (1-e)))
private theorem fI {A : Type u} [Ring A] (hconn : IsConnectedRing A)
 (e : A) (he : e * e = e) (hc : ∀ x : A, x * e = e * x) : e = 0 ∨ e = 1 := by
 have h1e:(1-e)*(1-e)=1-e:=by
  rw[mul_sub,sub_mul,sub_mul,mul_one,one_mul,mul_one,he,sub_self,sub_zero]
 have rD:∀ x:A,x*(1-e)=(1-e)*x:=fun x=>by rw[mul_sub,sub_mul,mul_one,one_mul,hc x]
 let f1:Fact (e*e=e∧∀ x:A,x*e=e*x):=⟨⟨he,hc⟩⟩
 let f2:Fact ((1-e)*(1-e)=1-e∧∀ x:A,x*(1-e)=(1-e)*x):=⟨⟨h1e,rD⟩⟩
 rcases @hconn (ba e) (ba (1-e)) (@gC A _ e f1) (@gC A _ (1-e) f2) ⟨@gN A _ e f1 f2⟩ with hB|hC
 · exact Or.inl (ac ba.val (@Subsingleton.elim _ hB ⟨e,he⟩ ⟨0,cJ e⟩))
 · have h0:(1:A)-e=0:=ac ba.val (@Subsingleton.elim _ hC ⟨1-e,h1e⟩ ⟨0,cJ _⟩)
   exact Or.inr (sub_eq_zero.mp h0).symm

/-- Positive boundary at finitistic dimension `(0, 0)`: for every connected
`k`-algebra `A` that is basic on both the left and the right and has
`finitisticDimension A = 0` and `finitisticDimension Aᵐᵒᵖ = 0` (including every local and every
self-injective basic finite-dimensional algebra), the regular bimodule `A` is both a direct-paired
and a cross-paired two-sided-basic finitistic-dimension realiser. -/
theorem regularBimodule_realises_zero (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (hconn : IsConnectedRing A)
    (hbasL : IsBasicModule (ModuleCat.of A A))
    (hbasR : IsBasicModule (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ))
    (hfdL : finitisticDimension A = (0 : ℕ))
    (hfdR : finitisticDimension Aᵐᵒᵖ = (0 : ℕ)) :
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      IsDirectRealisingBimodule k A W ∧ IsCrossRealisingBimodule k A W := by
 have j6:ci A:=by
  rcases hbasL with⟨n,S,hind,_,⟨iso⟩⟩
  rcases n with _|n
  · have hz:IsZero (ap A A):=IsZero.of_iso ((bi _).mpr inferInstance) (iso.trans (d0 S))
    have:ds A:=(bi _).mp hz
    have lR:finitisticDimension A=⊥:=by
     refine le_antisymm (sSup_le ?_) bot_le
     rintro _ ⟨M,_,_,rfl⟩;have hMs:ds M:=⟨fun x y=>by
       rw[← one_smul A x,← one_smul A y,Subsingleton.elim (1:A) 0,zero_smul,zero_smul]⟩
     rw[(projectiveDimension_eq_bot_iff M).mpr ((bi M).mpr hMs)]
    rw[hfdL]at lR
    exact False.elim (WithBot.coe_ne_bot lR)
  · have hS0:ci (S 0):=not_subsingleton_iff_nontrivial.mp fun hs=>(hind 0).1 ((bi _).mpr hs)
    have pY:ci (∀ i:Fin (n+1),S i):=by
     rcases hS0 with⟨x,y,hxy⟩
     exact⟨fun i=>if h:i=0 then h ▸ x else 0,fun i=>if h:i=0 then h ▸ y else 0,
      fun he=>hxy (by simpa using aS he 0)⟩
    have ePi:=(iso.trans (d0 S)).toLinearEquiv
    exact let⟨x,y,hxy⟩:=pY;⟨ePi.symm x,ePi.symm y,ePi.symm.injective.ne hxy⟩
 let regR:Module Aᵐᵒᵖ A:=
  {smul:=fun b x=>x*b.unop
   one_smul:=fun x=>bQ x
   mul_smul:=fun f8 gl x=>by
    change x*(gl.unop*f8.unop)=x*gl.unop*f8.unop;rw[mul_assoc]
   smul_zero:=fun b=>cJ b.unop
   smul_add:=fun b x y=>add_mul x y b.unop
   add_smul:=fun f8 gl x=>mul_add x f8.unop gl.unop
   zero_smul:=fun x=>a2 x}
 let regTower:@IsScalarTower k Aᵐᵒᵖ A _ regR.toSMul _:=
  @IsScalarTower.mk k Aᵐᵒᵖ A _ regR.toSMul _ fun c b x=>by
   change x*(c•b).unop=c•(x*b.unop);have qx:(c•b).unop=aF k A c*b.unop:=by
    rw[Algebra.smul_def,MulOpposite.unop_mul];exact(Algebra.commutes c b.unop).symm
   rw[qx,← mul_assoc,← Algebra.commutes c x,mul_assoc,Algebra.smul_def]
 let S:b5 k A Aᵐᵒᵖ:=@b5.mk k A Aᵐᵒᵖ _ _ _ _ _ A _ _ _ _ regR regTower
   (fun a b x=>(mul_assoc a x b.unop).symm)
 let W:=S.m (AlgEquiv.refl:Aᵐᵒᵖ ≃ₐ[k]Aᵐᵒᵖ);have hind:IsIndecomposable W:=by
  refine S.isIndecomposable_of_end AlgEquiv.refl j6 fun f _ hL hR lf=>?_
  let e:A:=f 1
  have hfl:∀ x:A,f x=x*e:=fun x=>by have h:=hL x 1;change f (x*1)=x*e at h;rwa[mul_one]at h
  have hfr:∀ x:A,f x=e*x:=fun x=>by have h:=hR (cQ x) 1;change f (1*x)=e*x at h;rwa[one_mul]at h
  have ib:∀ x:A,x*e=e*x:=fun x=>(hfl x).symm.trans (hfr x)
  have he2:e*e=e:=by have h:f e=e:=lf 1;rwa[hfl e]at h
  rcases fI hconn e he2 ib with hez|he1
  · exact Or.inl fun x=>by change f x=(0:A);rw[hfl x,hez,mul_zero]
  · exact Or.inr fun x=>by rw[hfl x,he1,mul_one]
 have isoL:bo k A W≅ap A A:=S.leftIsoOf AlgEquiv.refl rfl (fun _ _=>rfl) (fun _ _=>rfl)
 have isoR:bc k A W≅ap Aᵐᵒᵖ Aᵐᵒᵖ:=(S.ri AlgEquiv.refl).trans
   {hom:=ofHom
     {toFun:=fun x=>cQ x.val,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
    inv:=ofHom
     {toFun:=fun x=>⟨MulOpposite.unop x⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
    hom_inv_id:=rfl
    inv_hom_id:=rfl}
 have hWL:IsBasicModule (bo k A W):=bV isoL.symm hbasL
 have hWR:IsBasicModule (bc k A W):=bV isoR.symm hbasR
 have hpdL:projectiveDimension (bo k A W)=(0 : ℕ):=by
  rw[projectiveDimension_eq_of_iso isoL,Nat.cast_zero,projectiveDimension_eq_zero_iff]
  exact⟨inferInstance,fun hz=>not_subsingleton_iff_nontrivial.mpr j6 ((bi _).mp hz)⟩
 have hpdR:projectiveDimension (bc k A W)=(0 : ℕ):=by
  rw[projectiveDimension_eq_of_iso isoR,Nat.cast_zero,projectiveDimension_eq_zero_iff]
  have hntOp:ci Aᵐᵒᵖ:=@MulOpposite.instNontrivial A j6
  exact⟨inferInstance,fun hz=>not_subsingleton_iff_nontrivial.mpr hntOp ((bi _).mp hz)⟩
 exact⟨W,⟨hind,hWL,hWR,hpdL.trans hfdL.symm,hpdR.trans hfdR.symm⟩,
  ⟨hind,hWL,hWR,hpdR.trans hfdL.symm,hpdL.trans hfdR.symm⟩⟩

/-! ### Arbitrary-Cardinality One- and Two-Subspace Splitting over a Field -/

private theorem fZ (k : Type u) [aY k] (V : Type u) [aD V] [Module k V] (H : cc k V) :
 ∃(α β : Type u) (e:((α →₀k)×(β →₀k))≃ₗ[k]V), ∀ p:(α →₀k)×(β →₀k),e p∈H↔p.2=0:=by
 obtain⟨C,hC⟩:=Submodule.exists_isCompl H;let bH:=ch k H;let bC:=ch k C;let α : Type u:=c0 k H
 let β : Type u:=c0 k C;let rQ:(H×C)≃ₗ[k]V:=Submodule.prodEquivOfIsCompl H C hC
 let e:((α →₀k)×(β →₀k))≃ₗ[k]V:=(bH.repr.symm.prodCongr bC.repr.symm).trans rQ
 refine⟨α,β,e,fun p=>?_⟩
 change(bH.repr.symm p.1:V)+(bC.repr.symm p.2:V)∈H↔p.2=0
 rw[H.add_mem_iff_right (bH.repr.symm p.1).2]
 constructor
 · intro hm;have h0:(bC.repr.symm p.2:V)∈H ⊓ C:=⟨hm,(bC.repr.symm p.2).2⟩
   rw[hC.inf_eq_bot,Submodule.mem_bot]at h0
   have hsub:bC.repr.symm p.2=0:=aK h0;exact bC.repr.symm.injective (hsub.trans (bk _).symm)
 · intro hp;simp [hp]
private theorem ij (k : Type u) [aY k] (V₁ V₂ : Type u) [aD V₁] [Module k V₁] [aD V₂] [Module k V₂]
 (H : cc k (V₁ × V₂)) : ∃(td s5 tf sX γ : Type u) (nd:((td→₀k)×(γ →₀k)×(s5→₀k))≃ₗ[k]V₁)
 (nm:((tf→₀k)×(γ →₀k)×(sX→₀k))≃ₗ[k]V₂), ∀(eb:(td→₀k)×(γ →₀k)×(s5→₀k)) (d5:(tf→₀k)×(γ →₀k)×(sX→₀k)),
 (nd eb,nm d5)∈H↔eb.2.2=0∧d5.2.2=0∧eb.2.1=d5.2.1:=by
 let H₁:cc k V₁:=H.comap (LinearMap.inl k V₁ V₂);let H₂:cc k V₂:=H.comap (LinearMap.inr k V₁ V₂)
 let i7:cc k (V₁×V₂):=H₁.prod H₂;have jV:i7≤H:=by
  rintro⟨dM,dU⟩ ⟨h6,h8⟩;have h:(dM,dU)=(dM,(0:V₂))+((0:V₁),dU):=by simp
  rw[h];exact H.add_mem h6 h8
 let H₀':cc k H:=i7.comap H.subtype;obtain⟨G',hG'⟩:=Submodule.exists_isCompl H₀'
 let G:cc k (V₁×V₂):=G'.map H.subtype;have kD:G≤H:=by
  rintro _ ⟨x,_,rfl⟩;exact x.2
 have jW:Disjoint i7 G:=by
  rw[Submodule.disjoint_def];rintro x j7 ⟨y,hyG,rfl⟩;have hy:y∈H₀' ⊓ G':=⟨j7,hyG⟩
  rw[hG'.inf_eq_bot,Submodule.mem_bot]at hy
  simp [hy]
 have mg:i7⊔G=H:=by
  refine le_antisymm (sup_le jV kD) (fun x hx=>?_)
  have gY:(⟨x,hx⟩:H)∈H₀'⊔G':=hG'.sup_eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp gY with⟨u,hu,v,hv,huv⟩
  exact Submodule.mem_sup.mpr ⟨u.1,hu,v.1,⟨v,hv,rfl⟩,ac Subtype.val huv⟩
 let eT:G→ₗ[k]V₁:=(bZ k V₁ V₂).comp G.subtype;let el:G→ₗ[k]V₂:=(bF k V₁ V₂).comp G.subtype
 have iD:∀ g:G,eT g∈H₁→g=0:=by
  intro g hg;have hg1:(g.1.1,(0:V₂))∈H:=hg;have pp:((0:V₁),g.1.2)∈H:=by
   have heq:((0:V₁),g.1.2)=g.1-(g.1.1,(0:V₂)):=by ext<;>simp
   rw[heq];exact H.sub_mem (kD g.2) hg1
  have h0:g.1∈i7:=⟨hg,pp⟩;exact aK (Submodule.disjoint_def.mp jW g.1 h0 g.2)
 have iG:∀ g:G,el g∈H₂→g=0:=by
  intro g hg;have pp:((0:V₁),g.1.2)∈H:=hg;have hg1:(g.1.1,(0:V₂))∈H:=by
   have heq:(g.1.1,(0:V₂))=g.1-((0:V₁),g.1.2):=by ext<;>simp
   rw[heq];exact H.sub_mem (kD g.2) pp
  exact aK (Submodule.disjoint_def.mp jW g.1 ⟨hg1,hg⟩ g.2)
 let G₁:cc k V₁:=LinearMap.range eT;let G₂:cc k V₂:=LinearMap.range el;have sF:Disjoint H₁ G₁:=by
  rw[Submodule.disjoint_def];rintro _ hx ⟨g,rfl⟩;rw[iD g hx,map_zero]
 have sM:Disjoint H₂ G₂:=by
  rw[Submodule.disjoint_def];rintro _ hx ⟨g,rfl⟩;rw[iG g hx,map_zero]
 have nM:cl eT:=fun dn dx h=>
  sub_eq_zero.mp (iD (dn-dx) (by rw[map_sub,h,sub_self];exact H₁.zero_mem))
 have oc:cl el:=fun dn dx h=>
  sub_eq_zero.mp (iG (dn-dx) (by rw[map_sub,h,sub_self];exact H₂.zero_mem))
 obtain⟨D₁,lu⟩:=Submodule.exists_isCompl (H₁⊔G₁);obtain⟨D₂,ls⟩:=Submodule.exists_isCompl (H₂⊔G₂)
 let f8:=ch k H₁;let gl:=ch k H₂;let bG:=ch k G;let fS:=ch k D₁;let fQ:=ch k D₂
 let mQ:(H₁×G×D₁)≃ₗ[k]V₁:=LinearEquiv.ofBijective
   {toFun:=fun t=>(t.1:V₁)+eT t.2.1+(t.2.2:V₁)
    map_add':=fun s t=>by
     change((s.1:V₁)+t.1)+eT (s.2.1+t.2.1)+((s.2.2:V₁)+t.2.2) =
      ((s.1:V₁)+eT s.2.1+s.2.2)+((t.1:V₁)+eT t.2.1+t.2.2)
     rw[map_add];abel
    map_smul':=fun r t=>by
     change r•(t.1:V₁)+eT (r•t.2.1)+r•(t.2.2:V₁) =r•((t.1:V₁)+eT t.2.1+t.2.2)
     rw[map_smul,smul_add,smul_add]}
   ⟨by
    rintro⟨eo,dn,aa⟩ ⟨eZ,dx,ad⟩ heq;change(eo:V₁)+eT dn+aa=(eZ:V₁)+eT dx+ad at heq
    have hd:(aa-ad:D₁).1∈(H₁⊔G₁) ⊓ D₁:=by
     refine⟨?_,(aa-ad).2⟩
     have hsub:(aa:V₁)-ad=((eZ:V₁)-eo)+eT (dx-dn):=by
      rw[map_sub]
      calc(aa:V₁)-ad=((eo:V₁)+eT dn+aa)-((eo:V₁)+eT dn+ad):=by abel
       _=((eZ:V₁)+eT dx+ad)-((eo:V₁)+eT dn+ad):=by rw[heq]
       _=((eZ:V₁)-eo)+(eT dx-eT dn):=by abel
     change(aa:V₁)-ad∈H₁⊔G₁;rw[hsub]
     exact Submodule.add_mem _ (Submodule.mem_sup_left (H₁.sub_mem eZ.2 eo.2))
      (Submodule.mem_sup_right ⟨dx-dn,rfl⟩)
    rw[lu.inf_eq_bot,Submodule.mem_bot]at hd
    have m3:aa=ad:=sub_eq_zero.mp (aK hd);subst m3
    have oV:(eo:V₁)+eT dn=(eZ:V₁)+eT dx:=add_right_cancel heq
    have j8:dn=dx:=sub_eq_zero.mp (iD (dn-dx) (by
     have iT:eT (dn-dx)=(eZ:V₁)-eo:=by
      rw[map_sub]
      calc eT dn-eT dx=((eo:V₁)+eT dn)-eo-eT dx:=by abel
       _=((eZ:V₁)+eT dx)-eo-eT dx:=by rw[oV]
       _=(eZ:V₁)-eo:=by abel
     rw[iT];exact H₁.sub_mem eZ.2 eo.2))
    subst j8;exact co (aK (add_right_cancel oV)) rfl,
   fun v=>by
    have hv:v∈(H₁⊔G₁)⊔D₁:=lu.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with⟨w,hw,d,hd,rfl⟩
    rcases Submodule.mem_sup.mp hw with⟨h,hh,_,⟨g,rfl⟩,rfl⟩
    exact⟨(⟨h,hh⟩,g,⟨d,hd⟩),rfl⟩⟩
 let nd:=(f8.repr.symm.prodCongr (bG.repr.symm.prodCongr fS.repr.symm)).trans mQ
 let nz:(H₂×G×D₂)≃ₗ[k]V₂:=LinearEquiv.ofBijective
   {toFun:=fun t=>(t.1:V₂)+el t.2.1+(t.2.2:V₂)
    map_add':=fun s t=>by
     change((s.1:V₂)+t.1)+el (s.2.1+t.2.1)+((s.2.2:V₂)+t.2.2) =
      ((s.1:V₂)+el s.2.1+s.2.2)+((t.1:V₂)+el t.2.1+t.2.2)
     rw[map_add];abel
    map_smul':=fun r t=>by
     change r•(t.1:V₂)+el (r•t.2.1)+r•(t.2.2:V₂) =r•((t.1:V₂)+el t.2.1+t.2.2)
     rw[map_smul,smul_add,smul_add]}
   ⟨by
    rintro⟨eo,dn,aa⟩ ⟨eZ,dx,ad⟩ heq;change(eo:V₂)+el dn+aa=(eZ:V₂)+el dx+ad at heq
    have hd:(aa-ad:D₂).1∈(H₂⊔G₂) ⊓ D₂:=by
     refine⟨?_,(aa-ad).2⟩
     have hsub:(aa:V₂)-ad=((eZ:V₂)-eo)+el (dx-dn):=by
      rw[map_sub]
      calc(aa:V₂)-ad=((eo:V₂)+el dn+aa)-((eo:V₂)+el dn+ad):=by abel
       _=((eZ:V₂)+el dx+ad)-((eo:V₂)+el dn+ad):=by rw[heq]
       _=((eZ:V₂)-eo)+(el dx-el dn):=by abel
     change(aa:V₂)-ad∈H₂⊔G₂;rw[hsub]
     exact Submodule.add_mem _ (Submodule.mem_sup_left (H₂.sub_mem eZ.2 eo.2))
      (Submodule.mem_sup_right ⟨dx-dn,rfl⟩)
    rw[ls.inf_eq_bot,Submodule.mem_bot]at hd
    have m3:aa=ad:=sub_eq_zero.mp (aK hd);subst m3
    have oV:(eo:V₂)+el dn=(eZ:V₂)+el dx:=add_right_cancel heq
    have j8:dn=dx:=sub_eq_zero.mp (iG (dn-dx) (by
     have rI:el (dn-dx)=(eZ:V₂)-eo:=by
      rw[map_sub]
      calc el dn-el dx=((eo:V₂)+el dn)-eo-el dx:=by abel
       _=((eZ:V₂)+el dx)-eo-el dx:=by rw[oV]
       _=(eZ:V₂)-eo:=by abel
     rw[rI];exact H₂.sub_mem eZ.2 eo.2))
    subst j8;exact co (aK (add_right_cancel oV)) rfl,
   fun v=>by
    have hv:v∈(H₂⊔G₂)⊔D₂:=ls.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with⟨w,hw,d,hd,rfl⟩
    rcases Submodule.mem_sup.mp hw with⟨h,hh,u,⟨g,rfl⟩,rfl⟩
    exact⟨(⟨h,hh⟩,g,⟨d,hd⟩),rfl⟩⟩
 let nm:=(gl.repr.symm.prodCongr (bG.repr.symm.prodCongr fQ.repr.symm)).trans nz
 refine⟨_,_,_,_,_,nd,nm,fun eb d5=>?_⟩
 let eo:H₁:=f8.repr.symm eb.1;let dn:G:=bG.repr.symm eb.2.1;let aa:D₁:=fS.repr.symm eb.2.2
 let eZ:H₂:=gl.repr.symm d5.1;let dx:G:=bG.repr.symm d5.2.1;let ad:D₂:=fQ.repr.symm d5.2.2
 change((eo:V₁)+eT dn+aa,(eZ:V₂)+el dx+ad)∈H ↔eb.2.2=0∧d5.2.2=0∧eb.2.1=d5.2.1
 have hsplit:((eo:V₁)+eT dn+aa,(eZ:V₂)+el dx+ad) =
   (((eo:V₁),(eZ:V₂))+dn.1)+((aa:V₁),el (dx-dn)+ad):=by
  refine co (by change _=(eo:V₁)+dn.1.1+aa;rfl) ?_
  change(eZ:V₂)+dx.1.2+ad=((eZ:V₂)+dn.1.2)+((dx.1.2-dn.1.2)+ad)
  abel
 rw[hsplit,H.add_mem_iff_right (H.add_mem (jV ⟨eo.2,eZ.2⟩) (kD dn.2))]
 constructor
 · intro gY;rw[← mg]at gY
   rcases Submodule.mem_sup.mp gY with⟨⟨nu,lo⟩,⟨mE,mz⟩,w,hwG,heq⟩
   have heq1:(nu:V₁)+eT ⟨w,hwG⟩=aa:=ac dt heq
   have lk:(aa:V₁)∈(H₁⊔G₁) ⊓ D₁:=⟨heq1 ▸ Submodule.add_mem _ (Submodule.mem_sup_left mE)
     (Submodule.mem_sup_right ⟨⟨w,hwG⟩,rfl⟩),aa.2⟩
   rw[lu.inf_eq_bot,Submodule.mem_bot]at lk
   have kV:eb.2.2=0:=fS.repr.symm.injective ((aK lk:aa=0).trans (bk _).symm)
   have mX:(lo:V₂)+el ⟨w,hwG⟩=el (dx-dn)+ad:=ac eH heq;have lv:(ad:V₂)∈(H₂⊔G₂) ⊓ D₂:=by
    refine⟨?_,ad.2⟩
    have:(ad:V₂)=lo+el (⟨w,hwG⟩-(dx-dn)):=by
     rw[map_sub]
     calc(ad:V₂)=(el (dx-dn)+ad)-el (dx-dn):=by abel
      _=((lo:V₂)+el ⟨w,hwG⟩)-el (dx-dn):=by rw[mX]
      _=lo+(el ⟨w,hwG⟩-el (dx-dn)):=by abel
    rw[this];exact Submodule.add_mem _ (Submodule.mem_sup_left mz) (Submodule.mem_sup_right ⟨_,rfl⟩)
   rw[ls.inf_eq_bot,Submodule.mem_bot]at lv
   have nI:d5.2.2=0:=fQ.repr.symm.injective ((aK lv:ad=0).trans (bk _).symm)
   have hw0:(⟨w,hwG⟩:G)=0:=iD ⟨w,hwG⟩ (by
    have:eT ⟨w,hwG⟩=-nu:=eq_neg_of_add_eq_zero_right (heq1.trans lk)
    rw[this];exact H₁.neg_mem mE)
   have qG:dx-dn=0:=iG (dx-dn) (by
    rw[hw0,map_zero,add_zero,lv,add_zero]at mX
    rw[← mX];exact mz)
   exact⟨kV,nI,bG.repr.symm.injective (sub_eq_zero.mp qG).symm⟩
 · rintro⟨kV,nI,hpg⟩;have lk:(aa:V₁)=0:=by change(fS.repr.symm eb.2.2:V₁)=0;simp [kV]
   have lv:(ad:V₂)=0:=by change(fQ.repr.symm d5.2.2:V₂)=0;simp [nI]
   have rv:dx=dn:=by change bG.repr.symm d5.2.1=bG.repr.symm eb.2.1;rw[hpg]
   rw[lk,lv,rv,sub_self,map_zero,add_zero];exact H.zero_mem

/-! ## Section 3: General Radical-Square-Zero Bound Quiver Algebras -/

/-- A quiver specification on vertex type `V` and arrow type `E`. -/
structure QuiverSpec (V E : Type u) where
  /-- Source (tail) vertex of each arrow. -/
  src : E → V
  /-- Target (head) vertex of each arrow. -/
  tgt : E → V

/-- Opposite quiver obtained by reversing every arrow. -/
def QuiverSpec.opp {V E : Type u} (Q : QuiverSpec V E) : QuiverSpec V E where
  src := Q.tgt
  tgt := Q.src

/-- Unoriented connectedness of a quiver specification `Q`. -/
def QuiverSpec.IsConnected {V E : Type u} (Q : QuiverSpec V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen
    (fun x y => ∃ a : E, (Q.src a = x ∧ Q.tgt a = y) ∨ (Q.src a = y ∧ Q.tgt a = x)) u v

/-- The radical-square-zero bound quiver `k`-algebra `kQ / J^2`, represented on its canonical
`k`-basis of orthogonal vertex idempotents `V` and radical-generating arrows `E` (with left-module
path composition `e_{tgt a} * a = a = a * e_{src a}` and `a * b = 0` for all `a, b : E`). -/
structure RadSqZeroAlg (k : Type u) {V E : Type u} (Q : QuiverSpec V E) where
  /-- Coordinates on the vertex idempotents `e_v`. -/
  vert : V → k
  /-- Coordinates on the arrows `a : E`. -/
  arr : E → k

private theorem RadSqZeroAlg.ext {k V E : Type u} {Q : QuiverSpec V E}
 {x y : RadSqZeroAlg k Q} (hv : x.vert = y.vert) (ha : x.arr = y.arr) : x = y := by
 cases x;cases y;cases hv;cases ha;rfl

/-- Ring structure on `RadSqZeroAlg k Q` with orthogonal vertex idempotents and `J^2 = 0`. -/
instance instRingRadSqZeroAlg (k : Type u) [Field k] {V E : Type u} (Q : QuiverSpec V E) :
    Ring (RadSqZeroAlg k Q) where
  zero := ⟨0, 0⟩
  one := ⟨fun _ => 1, 0⟩
  add x y := ⟨x.vert + y.vert, x.arr + y.arr⟩
  neg x := ⟨-x.vert, -x.arr⟩
  sub x y := ⟨x.vert - y.vert, x.arr - y.arr⟩
  nsmul n x := ⟨n • x.vert, n • x.arr⟩
  zsmul n x := ⟨n • x.vert, n • x.arr⟩
  mul x y := ⟨fun v => x.vert v * y.vert v,
    fun a => x.vert (Q.tgt a) * y.arr a + x.arr a * y.vert (Q.src a)⟩
  add_assoc a b c := congrArg₂ RadSqZeroAlg.mk (add_assoc a.vert b.vert c.vert)
    (add_assoc a.arr b.arr c.arr)
  zero_add a := congrArg₂ RadSqZeroAlg.mk (zero_add a.vert) (zero_add a.arr)
  add_zero a := congrArg₂ RadSqZeroAlg.mk (add_zero a.vert) (add_zero a.arr)
  nsmul_zero a := congrArg₂ RadSqZeroAlg.mk (zero_nsmul a.vert) (zero_nsmul a.arr)
  nsmul_succ n a := congrArg₂ RadSqZeroAlg.mk (succ_nsmul a.vert n) (succ_nsmul a.arr n)
  zsmul_zero' a := congrArg₂ RadSqZeroAlg.mk (zero_zsmul a.vert) (zero_zsmul a.arr)
  zsmul_succ' n a := congrArg₂ RadSqZeroAlg.mk (SubNegMonoid.zsmul_succ' n a.vert)
    (SubNegMonoid.zsmul_succ' n a.arr)
  zsmul_neg' n a := congrArg₂ RadSqZeroAlg.mk (SubNegMonoid.zsmul_neg' n a.vert)
    (SubNegMonoid.zsmul_neg' n a.arr)
  sub_eq_add_neg a b := congrArg₂ RadSqZeroAlg.mk (sub_eq_add_neg a.vert b.vert)
    (sub_eq_add_neg a.arr b.arr)
  neg_add_cancel a := congrArg₂ RadSqZeroAlg.mk (neg_add_cancel a.vert) (neg_add_cancel a.arr)
  add_comm a b := congrArg₂ RadSqZeroAlg.mk (add_comm a.vert b.vert) (add_comm a.arr b.arr)
  mul_assoc a b c := congrArg₂ RadSqZeroAlg.mk
    (funext fun v => mul_assoc (a.vert v) (b.vert v) (c.vert v))
    (funext fun e =>
      ((congrArg (· + _) (mul_assoc (a.vert (Q.tgt e)) (b.vert (Q.tgt e)) (c.arr e))).trans
        ((congrArg (_ + ·) ((add_mul _ _ (c.vert (Q.src e))).trans
          (congrArg₂ (· + ·) (mul_assoc (a.vert (Q.tgt e)) (b.arr e) (c.vert (Q.src e)))
            (mul_assoc (a.arr e) (b.vert (Q.src e)) (c.vert (Q.src e)))))).trans
          ((add_assoc _ _ _).symm.trans
            (congrArg (· + _) (mul_add (a.vert (Q.tgt e)) _ _).symm)))))
  one_mul a := congrArg₂ RadSqZeroAlg.mk (funext fun _ => one_mul _)
    (funext fun _ => (add_eq_left.mpr (zero_mul _)).trans (one_mul _))
  mul_one a := congrArg₂ RadSqZeroAlg.mk (funext fun _ => mul_one _)
    (funext fun _ => (add_eq_right.mpr (mul_zero _)).trans (mul_one _))
  left_distrib a b c := congrArg₂ RadSqZeroAlg.mk (funext fun _ => mul_add _ _ _)
    (funext fun e =>
      (congrArg₂ (· + ·) (mul_add (a.vert (Q.tgt e)) (b.arr e) (c.arr e))
        (mul_add (a.arr e) (b.vert (Q.src e)) (c.vert (Q.src e)))).trans
        (add_add_add_comm _ _ _ _))
  right_distrib a b c := congrArg₂ RadSqZeroAlg.mk (funext fun _ => add_mul _ _ _)
    (funext fun e =>
      (congrArg₂ (· + ·) (add_mul (a.vert (Q.tgt e)) (b.vert (Q.tgt e)) (c.arr e))
        (add_mul (a.arr e) (b.arr e) (c.vert (Q.src e)))).trans
        (add_add_add_comm _ _ _ _))
  zero_mul a := congrArg₂ RadSqZeroAlg.mk (funext fun _ => zero_mul _)
    (funext fun _ => (congrArg₂ (· + ·) (zero_mul _) (zero_mul _)).trans (zero_add _))
  mul_zero a := congrArg₂ RadSqZeroAlg.mk (funext fun _ => mul_zero _)
    (funext fun _ => (congrArg₂ (· + ·) (mul_zero _) (mul_zero _)).trans (zero_add _))

/-- `k`-algebra structure on `RadSqZeroAlg k Q`. -/
instance instAlgebraRadSqZeroAlg (k : Type u) [Field k] {V E : Type u} (Q : QuiverSpec V E) :
    Algebra k (RadSqZeroAlg k Q) where
  smul c x := ⟨c • x.vert, c • x.arr⟩
  algebraMap :=
    { toFun := fun c => ⟨fun _ => c, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ => congrArg₂ RadSqZeroAlg.mk rfl
        (funext fun _ => ((add_eq_left.mpr (zero_mul _)).trans (mul_zero _)).symm)
      map_zero' := rfl
      map_add' := fun _ _ => congrArg₂ RadSqZeroAlg.mk rfl (add_zero 0).symm }
  commutes' c x := congrArg₂ RadSqZeroAlg.mk
    (funext fun v => mul_comm c (x.vert v))
    (funext fun a =>
      ((add_eq_left.mpr (zero_mul _)).trans (mul_comm c (x.arr a))).trans
        (add_eq_right.mpr (mul_zero _)).symm)
  smul_def' _ _ := congrArg₂ RadSqZeroAlg.mk rfl
    (funext fun _ => (add_eq_left.mpr (zero_mul _)).symm)

private def gP (k : Type u) [aY k] {V E : Type u} (Q : QuiverSpec V E) :
 RadSqZeroAlg k Q≃ₗ[k](V⊕E→k) where
 toFun x:=Sum.elim x.vert x.arr
 invFun f:=⟨f∘ai,f∘aj⟩
 map_add' _ _:=ay fun s=>Sum.casesOn s (fun _=>rfl) (fun _=>rfl)
 map_smul' _ _:=ay fun s=>Sum.casesOn s (fun _=>rfl) (fun _=>rfl)
 left_inv _:=rfl
 right_inv _:=ay fun s=>Sum.casesOn s (fun _=>rfl) (fun _=>rfl)

/-- Finite-dimensionality of `RadSqZeroAlg k Q` over `k` when `V` and `E` are finite. -/
instance instModuleFiniteRadSqZeroAlg (k : Type u) [Field k] {V E : Type u}
    [Finite V] [Finite E] (Q : QuiverSpec V E) :
    Module.Finite k (RadSqZeroAlg k Q) :=
  Module.Finite.equiv
    { toFun := fun f : V ⊕ E → k => ⟨f ∘ Sum.inl, f ∘ Sum.inr⟩
      invFun := fun x => Sum.elim x.vert x.arr
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl)
      right_inv := fun _ => rfl }

/-- Canonical `k`-algebra isomorphism `(RadSqZeroAlg k Q)ᵐᵒᵖ ≃ₐ[k] RadSqZeroAlg k Q.opp`
identifying the opposite of a radical-square-zero quiver algebra with the algebra of the opposite
quiver. -/
def oppAlgEquiv (k : Type u) [Field k] {V E : Type u} (Q : QuiverSpec V E) :
    (RadSqZeroAlg k Q)ᵐᵒᵖ ≃ₐ[k] RadSqZeroAlg k Q.opp where
  toFun x := ⟨x.unop.vert, x.unop.arr⟩
  invFun y := MulOpposite.op ⟨y.vert, y.arr⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := congrArg₂ RadSqZeroAlg.mk
    (funext fun v => mul_comm (y.unop.vert v) (x.unop.vert v))
    (funext fun a => (add_comm _ _).trans
      (congrArg₂ (· + ·) (mul_comm (y.unop.arr a) (x.unop.vert (Q.src a)))
        (mul_comm (y.unop.vert (Q.tgt a)) (x.unop.arr a))))
  map_add' _ _ := rfl
  commutes' _ := rfl

private abbrev ae := RadSqZeroAlg
private abbrev aA := QuiverSpec
private abbrev b9 {k V E} {Q : aA V E} {x y : RadSqZeroAlg k Q} := @RadSqZeroAlg.ext k V E Q x y
private abbrev bR {k V E} := @RadSqZeroAlg.mk k V E

/-- Exact `k`-vector space dimension of `RadSqZeroAlg k Q`: `|V| + |E|`. -/
theorem radSqZeroAlg_finrank (k : Type u) [Field k] {V E : Type u} [Fintype V] [Fintype E]
    (Q : QuiverSpec V E) :
    Module.finrank k (RadSqZeroAlg k Q) = Fintype.card V + Fintype.card E := by
 rw[LinearEquiv.finrank_eq (gP k Q),Module.finrank_pi,Fintype.card_sum]
private def aE (k : Type u) [aY k] {V E : Type u} [aH V] (Q : aA V E) (v : V) : ae k Q :=
 ⟨fun w=>if w=v then 1 else 0,0⟩
private def aW (k : Type u) [aY k] {V E : Type u} [aH E] (Q : aA V E) (a : E) : ae k Q :=
 ⟨0,fun b=>if b=a then 1 else 0⟩
private theorem ff (k : Type u) [aY k] {V E : Type u} {ι : Type*}
 (Q : aA V E) (s : fo ι) (f : ι → ae k Q) (w : V) : (∑ i∈s,f i).vert w = ∑ i∈s,(f i).vert w:=by
 classical
 refine Finset.induction_on s rfl fun u s hu ih=>?_
 rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac ((f u).vert w + ·) ih
private theorem gh (k : Type u) [aY k] {V E : Type u} {ι : Type*}
 (Q : aA V E) (s : fo ι) (f : ι → ae k Q) (b : E) : (∑ i∈s,f i).arr b = ∑ i∈s,(f i).arr b:=by
 classical
 refine Finset.induction_on s rfl fun u s hu ih=>?_
 rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac ((f u).arr b + ·) ih
private theorem dD (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (x : ae k Q) : x=(∑ v:V,x.vert v•aE k Q v)+∑ a:E,x.arr a•aW k Q a:=by
 refine b9 (ay fun w=>?_) (ay fun b=>?_)
 · change x.vert w=(∑ v:V,x.vert v•aE k Q v).vert w +(∑ a:E,x.arr a•aW k Q a).vert w;rw[ff,ff]
   have h1:(∑ v:V,(x.vert v•aE k Q v).vert w)=x.vert w:=by
    change(∑ v:V,x.vert v*if w=v then 1 else 0)=x.vert w;simp
   have h2:(∑ a:E,(x.arr a•aW k Q a).vert w)=0:=aq fun _ _=>a2 _;rw[h1,h2,add_zero]
 · change x.arr b=(∑ v:V,x.vert v•aE k Q v).arr b +(∑ a:E,x.arr a•aW k Q a).arr b;rw[gh,gh]
   have h1:(∑ v:V,(x.vert v•aE k Q v).arr b)=0:=aq fun _ _=>a2 _
   have h2:(∑ a:E,(x.arr a•aW k Q a).arr b)=x.arr b:=by
    change(∑ a:E,x.arr a*if b=a then 1 else 0)=x.arr b;simp
   rw[h1,h2,zero_add]
private theorem a9 (k : Type u) [aY k] {V E : Type u} [aH V] (Q : aA V E) (u v : V) :
 aE k Q u*aE k Q v=if u=v then aE k Q u else 0:=by
 refine b9 (ay fun w=>?_) (ay fun a=>?_)
 · by_cases huv:u=v
   · subst huv;rw[if_pos rfl]
     change(if w=u then(1:k) else 0)*(if w=u then 1 else 0)=if w=u then 1 else 0
     by_cases o6:w=u<;>simp [o6]
   · rw[if_neg huv];change(if w=u then(1:k) else 0)*(if w=v then 1 else 0)=0;by_cases o6:w=u
     · subst o6;simp [huv]
     · simp [o6]
 · by_cases huv:u=v
   · rw[if_pos huv];change _*(0:k)+(0:k)*_=0;simp
   · rw[if_neg huv];change _*(0:k)+(0:k)*_=0;simp
private theorem cb (k : Type u) [aY k] {V E : Type u} [aH V] [aH E] (Q : aA V E) (v : V) (a : E) :
 aE k Q v*aW k Q a=if Q.tgt a=v then aW k Q a else 0:=by
 refine b9 (ay fun w=>?_) (ay fun b=>?_)
 · by_cases h:Q.tgt a=v<;>(simp only[h,↓reduceIte];change _*(0:k)=0;simp)
 · change(if Q.tgt b=v then(1:k) else 0)*(if b=a then 1 else 0)+0*0 =
    (if Q.tgt a=v then aW k Q a else 0).arr b
   by_cases jN:b=a
   · subst jN;by_cases h:Q.tgt b=v
     · rw[if_pos h,if_pos h,if_pos rfl];simp [aW]
     · rw[if_neg h,if_neg h];change(0:k)*_+0*0=0;ring
   · rw[if_neg jN,mul_zero,mul_zero,add_zero];by_cases h:Q.tgt a=v
     · rw[if_pos h];change(0:k)=if b=a then 1 else 0;rw[if_neg jN]
     · rw[if_neg h];rfl
private theorem bU (k : Type u) [aY k] {V E : Type u} [aH V] [aH E] (Q : aA V E) (a : E) (v : V) :
 aW k Q a*aE k Q v=if Q.src a=v then aW k Q a else 0:=by
 refine b9 (ay fun w=>?_) (ay fun b=>?_)
 · by_cases h:Q.src a=v<;>(simp only[h,↓reduceIte];change(0:k)*_=0;simp)
 · change 0*0+(if b=a then(1:k) else 0)*(if Q.src b=v then 1 else 0) =
    (if Q.src a=v then aW k Q a else 0).arr b
   by_cases jN:b=a
   · subst jN;by_cases h:Q.src b=v
     · rw[if_pos h,if_pos rfl,if_pos h];simp [aW]
     · simp [h];rfl
   · rw[if_neg jN];simp only[zero_mul,add_zero];by_cases h:Q.src a=v
     · rw[if_pos h];change(0:k)=if b=a then 1 else 0;rw[if_neg jN]
     · rw[if_neg h];rfl
private theorem eE (k : Type u) [aY k] {V E : Type u} [aH E] (Q : aA V E) (a b : E) :
 aW k Q a*aW k Q b=0 :=
 b9 (ay fun _=>cJ 0) (ay fun _=>by change(0:k)*_+_*0=0;simp)
private theorem gt (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] (Q : aA V E) :
 (∑ v:V,aE k Q v)=(1:ae k Q):=by
 refine b9 (ay fun w=>?_) (ay fun a=>?_)
 · rw[ff];simp [aE];rfl
 · rw[gh];simp [aE];rfl

/-- Connectedness of `RadSqZeroAlg k Q` in every characteristic whenever `Q` is connected. -/
theorem radSqZeroAlg_isConnectedRing (k : Type u) [Field k] {V E : Type u}
    (Q : QuiverSpec V E) (hQ : Q.IsConnected) :
    IsConnectedRing (RadSqZeroAlg k Q) := by
 classical
 rcases hQ with⟨⟨cs⟩,hpath⟩
 intro B C _ _ ⟨φ⟩;let z:ae k Q:=φ.symm (1,0);have hz2:z*z=z:=φ.injective (by
  rw[map_mul,φ.apply_symm_apply];exact co (ed 1) (cJ 0))
 have ib:∀ x:ae k Q,z*x=x*z:=fun x=>φ.injective (by
  rw[map_mul,map_mul,φ.apply_symm_apply]
  exact co ((ed _).trans (bQ _).symm) ((cJ _).trans (a2 _).symm))
 have hvidem:∀ v:V,z.vert v=0∨z.vert v=1:=fun v=>by
  have h:z.vert v*z.vert v=z.vert v:=aS (ac RadSqZeroAlg.vert hz2) v
  have h0:z.vert v*(z.vert v-1)=0:=by rw[mul_sub,mul_one,h,sub_self]
  exact(mul_eq_zero.mp h0).imp id sub_eq_zero.mp
 have hedge:∀ a:E,z.vert (Q.src a)=z.vert (Q.tgt a):=fun a=>by
  have h:=aS (ac RadSqZeroAlg.arr (ib (aW k Q a))) a
  change z.vert (Q.tgt a)*(if a=a then 1 else 0)+z.arr a*0 =
   0*z.arr a+(if a=a then 1 else 0)*z.vert (Q.src a) at h
  simpa using h.symm
 have hconst:∀ v:V,z.vert v=z.vert cs:=fun v=>by
  refine Relation.ReflTransGen.head_induction_on (hpath cs v) rfl ?_
  rintro x y ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ _ ih
  · exact ih.trans (hedge a).symm
  · exact ih.trans (hedge a)
 rcases hvidem cs with h0|h1
 · have mN:z=0:=by
    refine b9 (ay fun v=>(hconst v).trans h0) (ay fun a=>?_)
    have h:=aS (ac RadSqZeroAlg.arr hz2) a
    change z.vert (Q.tgt a)*z.arr a+z.arr a*z.vert (Q.src a)=z.arr a at h
    rw[(hconst (Q.tgt a)).trans h0,(hconst (Q.src a)).trans h0,cJ,a2,a3]at h
    exact h.symm
   left
   have hB:(1:B)=0:=by
    have:=ac (fun x=>(φ x).1) mN
    simpa [z] using this
   exact subsingleton_of_zero_eq_one hB.symm
 · have hz1:z=1:=by
    refine b9 (ay fun v=>(hconst v).trans h1) (ay fun a=>?_)
    have h:=aS (ac RadSqZeroAlg.arr hz2) a
    change z.vert (Q.tgt a)*z.arr a+z.arr a*z.vert (Q.src a)=z.arr a at h
    rw[(hconst (Q.tgt a)).trans h1,(hconst (Q.src a)).trans h1,one_mul,mul_one]at h
    exact(add_left_cancel (h.trans (a3 (z.arr a)).symm):z.arr a=(0:k))
   right
   have hC:(0:C)=1:=by
    have:=ac (fun x=>(φ x).2) hz1
    simpa [z] using this
   exact subsingleton_of_zero_eq_one hC

/-! ### Combinatorial Modules, Projectives, Simples, and Universal Projective Cover -/

private structure bf {V E : Type u} (Q : aA V E) where
 ix:Type u
 [fin:a5 ix]
 [dec:aH ix]
 dg:ix→V
 sp:E→ix→Option ix
 ss:∀{a x y},sp a x=some y→Q.src a=dg x
 st:∀{a x y},sp a x=some y→Q.tgt a=dg y
 sq:∀{a x y} (b:E),sp a x=some y→sp b y=none
private instance {V E : Type u} {Q : aA V E} (C : bf Q) : a5 C.ix := C.fin
private instance {V E : Type u} {Q : aA V E} (C : bf Q) : aH C.ix := C.dec
private def bf.smulFun (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) (r : ae k Q) (m : C.ix → k) : C.ix → k :=
 fun y=>r.vert (C.dg y)*m y +∑ a:E,∑ x:C.ix,if C.sp a x=some y then r.arr a*m x else 0
private instance bf.toModule (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) : Module (ae k Q) (C.ix → k) :=
  {smul:=C.smulFun k
   one_smul:=fun m=>ay fun y=>by
    change(1:k)*m y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then(0:k)*m x else 0)=m y;simp
   mul_smul:=fun r s m=>ay fun y=>by
    change(r.vert (C.dg y)*s.vert (C.dg y))*m y +∑ a:E,∑ x:C.ix,(if C.sp a x=some y then
       (r.vert (Q.tgt a)*s.arr a+r.arr a*s.vert (Q.src a))*m x else 0) =
     r.vert (C.dg y)*(s.vert (C.dg y)*m y +
      ∑ a:E,∑ x:C.ix,(if C.sp a x=some y then s.arr a*m x else 0)) +
     ∑ a:E,∑ x:C.ix,(if C.sp a x=some y then r.arr a*(s.vert (C.dg x)*m x +
        ∑ b:E,∑ z:C.ix,(if C.sp b z=some x then s.arr b*m z else 0))
      else 0)
    have kx:∀(a:E) (x:C.ix),C.sp a x=some y →
      (∑ b:E,∑ z:C.ix,if C.sp b z=some x then s.arr b*m z else 0)=0:=by
     intro a x oJ;refine aq fun b _=>aq fun z _=>?_
     rw[if_neg];intro sm;exact absurd (C.sq a sm) (by simp [oJ])
    have qH:∀(a:E) (x:C.ix),(if C.sp a x=some y then r.arr a*(s.vert (C.dg x)*m x +
        ∑ b:E,∑ z:C.ix,if C.sp b z=some x then s.arr b*m z else 0)
      else 0) =
      (if C.sp a x=some y then r.arr a*s.vert (Q.src a)*m x else 0):=by
     intro a x;by_cases h:C.sp a x=some y
     · rw[if_pos h,if_pos h,kx a x h,add_zero,C.ss h,mul_assoc]
     · rw[if_neg h,if_neg h]
    have qF:∀(a:E) (x:C.ix),(if C.sp a x=some y then
       (r.vert (Q.tgt a)*s.arr a+r.arr a*s.vert (Q.src a))*m x else 0) =
      (if C.sp a x=some y then r.vert (C.dg y)*(s.arr a*m x) else 0) +
      (if C.sp a x=some y then r.arr a*s.vert (Q.src a)*m x else 0):=by
     intro a x;by_cases h:C.sp a x=some y
     · rw[if_pos h,if_pos h,if_pos h,C.st h,add_mul,mul_assoc]
     · simp [h]
    simp_rw[qH,qF,bu,mul_add,Finset.mul_sum,mul_ite,a2,mul_assoc,add_assoc]
   smul_zero:=fun r=>ay fun y=>by
    change r.vert (C.dg y)*0+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then r.arr a*0 else 0)=0;simp
   smul_add:=fun r fM fJ=>ay fun y=>by
    change r.vert (C.dg y)*(fM y+fJ y)+∑ a:E,∑ x:C.ix,
      (if C.sp a x=some y then r.arr a*(fM x+fJ x) else 0) =
     (r.vert (C.dg y)*fM y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then r.arr a*fM x else 0)) +
     (r.vert (C.dg y)*fJ y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then r.arr a*fJ x else 0))
    simp_rw[mul_add,ite_add_zero,Finset.sum_add_distrib]
    abel
   add_smul:=fun ki kq m=>ay fun y=>by
    change(ki.vert (C.dg y)+kq.vert (C.dg y))*m y+∑ a:E,∑ x:C.ix,
      (if C.sp a x=some y then(ki.arr a+kq.arr a)*m x else 0) =
     (ki.vert (C.dg y)*m y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then ki.arr a*m x else 0)) +
     (kq.vert (C.dg y)*m y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then kq.arr a*m x else 0))
    simp_rw[add_mul,ite_add_zero,Finset.sum_add_distrib]
    abel
   zero_smul:=fun m=>ay fun y=>by
    change(0:k)*m y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then(0:k)*m x else 0)=0;simp}
private instance bf.isScalarTower (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) : IsScalarTower k (ae k Q) (C.ix→k) :=
 ⟨fun c r m=>ay fun y=>by
  change(c*r.vert (C.dg y))*m y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then(c*r.arr a)*m x else 0) =
   c*(r.vert (C.dg y)*m y+∑ a:E,∑ x:C.ix,(if C.sp a x=some y then r.arr a*m x else 0))
  simp_rw[mul_add,Finset.mul_sum,mul_ite,mul_zero,mul_assoc]⟩
private abbrev bf.m (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) : ModuleCat.{u} (ae k Q) :=
 ap (ae k Q) (C.ix→k)
private theorem bf.vs (k : Type u) [aY k] {V E : Type u}
 [aH V] [a5 E] {Q : aA V E} (C : bf Q) (v : V) (m : C.m k) (y : C.ix) :
 (aE k Q v•m) y=if C.dg y=v then m y else 0:=by
 let _:=C.fin;let _:=C.dec
 change(if C.dg y=v then(1:k) else 0)*m y +
  ∑ a:E,∑ x:C.ix,(if C.sp a x=some y then(0:k)*m x else 0) =
  if C.dg y=v then m y else 0
 by_cases h:C.dg y=v<;>simp [h]
private theorem bf.as (k : Type u) [aY k] {V E : Type u}
 [a5 E] [aH E] {Q : aA V E} (C : bf Q) (a : E) (m : C.m k) (y : C.ix) : (aW k Q a•m) y =
 @Finset.sum C.ix k _ (@Finset.univ C.ix C.fin) (fun x=>if C.sp a x=some y then m x else 0):=by
 let _:=C.fin;let _:=C.dec
 change(0:k)*m y +∑ b:E,∑ x:C.ix,(if C.sp b x=some y then(if b=a then 1 else 0)*m x else 0) =
  ∑ x:C.ix,if C.sp a x=some y then m x else 0
 rw[zero_mul,zero_add,Finset.sum_eq_single a]
 · refine aJ rfl fun x _=>?_
   simp
 · intro b _ jN;exact aq fun x _=>by simp [jN]
 · intro ha;exact absurd (aI a) ha
private theorem bf.mf (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) : Module.Finite (ae k Q) (C.m k) :=
 Module.Finite.of_restrictScalars_finite k (ae k Q) (C.ix→k)
private noncomputable def bf.mh (k : Type u) [aY k] {V E : Type u}
 [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E} (C : bf Q) {M : Type u} [aD M] [Module (ae k Q) M]
 (val : C.ix → M) (n9 : ∀ (v : V) (x : C.ix), aE k Q v • val x = if C.dg x = v then val x else 0)
 (qm : ∀ (a : E) (x : C.ix), aW k Q a • val x = match C.sp a x with | none => 0 | some y => val y) :
 (C.ix→k)→ₗ[ae k Q]M where
 toFun g:=∑ x:C.ix,aF k (ae k Q) (g x)•val x
 map_add' dn dx:=by simp only[Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
 map_smul' r m:=by
  let F:(C.ix→k)→M:=fun g=>∑ x:C.ix,aF k (ae k Q) (g x)•val x
  have mH:∀ dn dx,F (dn+dx)=F dn+F dx:=fun dn dx=>by
   simp only[F,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  have mV:∀(c:k) (g:C.ix→k),F (c•g)=aF k (ae k Q) c•F g:=fun c g=>by
   simp only[F,Pi.smul_apply,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]
  have kv:∀{ι : Type u} (s:fo ι) (h : ι→C.ix→k),F (∑ i∈s,h i)=∑ i∈s,F (h i):=by
   intro ι s h;classical
   exact Finset.induction_on s (by simp [F]) fun i s hi ih=>by
    rw[Finset.sum_insert hi,Finset.sum_insert hi,mH,ih]
  have kl:∀ x:C.ix,F (Pi.single x 1)=val x:=fun x=>by simp [F,Pi.single_apply]
  have hm:m=∑ x:C.ix,m x•Pi.single x (1:k):=ay fun y=>by simp [Finset.sum_apply,Pi.single_apply]
  have jj:∀ x:C.ix,F (r•(Pi.single x (1:k):C.ix→k))=r•val x:=by
   intro x
   conv_lhs=>rw[dD k Q r]
   conv_rhs=>rw[dD k Q r]
   rw[da,Finset.sum_smul,Finset.sum_smul,mH,kv,kv,da,Finset.sum_smul,Finset.sum_smul]
   have i8:∀(c:k) (s:ae k Q) (z:C.ix→k),F ((c•s)•z)=aF k (ae k Q) c•F (s•z):=fun c s z=>by
    rw[smul_assoc,mV]
   have oB:∀(c:k) (s:ae k Q) (z:M),(c•s)•z=aF k (ae k Q) c•(s•z):=fun c s z=>by
    rw[Algebra.smul_def,mul_smul]
   congr 1
   · refine aJ rfl fun v _=>?_
     rw[i8 (r.vert v) (aE k Q v) (Pi.single x (1:k)),oB,n9 v x]
     refine ac (aF k (ae k Q) (r.vert v) • ·) ?_
     have hv:(aE k Q v•(Pi.single x (1:k):C.ix→k)) =if C.dg x=v then Pi.single x (1:k) else 0:=by
      ext y;rw[C.vs k v (Pi.single x 1) y];by_cases mc:y=x
      · subst mc;by_cases h:C.dg y=v<;>simp [h]
      · by_cases h:C.dg x=v<;>by_cases h':C.dg y=v<;>
         simp [h,h',mc]
     rw[hv];split_ifs
     · exact kl x
     · simp [F]
   · refine aJ rfl fun a _=>?_
     rw[i8 (r.arr a) (aW k Q a) (Pi.single x (1:k)),oB,qm a x]
     refine ac (aF k (ae k Q) (r.arr a) • ·) ?_
     have ha:(aW k Q a•(Pi.single x (1:k):C.ix→k)) =
       match C.sp a x with|none=>0|some y=>Pi.single y (1:k):=by
      ext z;rw[C.as k a (Pi.single x 1) z,Finset.sum_eq_single x]
      · cases h:C.sp a x with
        | none=>simp
        | some y=>
         by_cases hzy:z=y
         · subst hzy;simp
         · simp [Ne.symm hzy,hzy]
      · intro x' _ hne;simp [hne]
      · intro hx;exact absurd (aI x) hx
     rw[ha]
     cases C.sp a x with
     | none=>simp [F]
     | some y=>exact kl y
  change F (r•m)=r•F m
  conv_lhs=>rw[hm]
  conv_rhs=>rw[hm]
  have pX:∀(c:k) (z:C.ix→k),r•(c•z)=c•(r•z):=fun c z=>by
   rw[← b4 (ae k Q) c z,← b4 (ae k Q) c (r•z), ← bq,← bq,Algebra.commutes]
  rw[Finset.smul_sum,kv,kv,Finset.smul_sum];refine aJ rfl fun x _=>?_
  rw[pX (m x) (Pi.single x (1:k)),mV,mV,jj x,kl x, ← bq,← bq,Algebra.commutes]

/-! ### Indecomposable Projectives `P_v` and Simples `S_v` -/

private def ao {V E : Type u} [a5 E] [aH V] [aH E] (Q : aA V E) (v : V) : bf Q where
 ix:=PUnit.{u+1}⊕{a:E//Q.src a=v}
 fin:=inferInstance
 dec:=inferInstance
 dg:=Sum.elim (fun _=>v) (fun a=>Q.tgt a.1)
 sp a x:=match x with
  | Sum.inl _=>if h:Q.src a=v then some (aj ⟨a,h⟩) else none
  | Sum.inr _=>none
 ss {a x y} h:=by
  cases x with
  | inl _=>dsimp at h;split_ifs at h with hs;exact hs
  | inr _=>cases h
 st {a x y} h:=by
  cases x with
  | inl _=>
   dsimp at h;split_ifs at h with hs
   cases bg h;rfl
  | inr _=>cases h
 sq {a x y} b h:=by
  cases x with
  | inl _=>
   dsimp at h;split_ifs at h with hs
   cases bg h;rfl
  | inr _=>cases h
private abbrev aC (k : Type u) [aY k] {V E : Type u} [aH V] [a5 E] [aH E] (Q : aA V E) (v : V) :
 ModuleCat.{u} (ae k Q) :=
 (ao Q v).m k
private def bN {V E : Type u} (Q : aA V E) (v : V) : bf Q where
 ix:=PUnit.{u+1}
 fin:=inferInstance
 dec:=inferInstance
 dg _:=v
 sp _ _:=none
 ss h:=by cases h
 st h:=by cases h
 sq _ h:=by cases h
private abbrev a4 (k : Type u) [aY k] {V E : Type u} [a5 E]
 (Q : aA V E) (v : V) : ModuleCat.{u} (ae k Q) :=
 (bN Q v).m k
private noncomputable def fg (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (v : V) {M : Type u} [aD M] [Module (ae k Q) M] (m : M) (hm : aE k Q v • m = m) :
 ((ao Q v).ix→k)→ₗ[ae k Q]M :=
 (ao Q v).mh k (Sum.elim (fun _=>m) (fun a=>aW k Q a.1•m)) (fun w x=>by
   cases x with
   | inl _=>
    change aE k Q w•m=if v=w then m else 0;by_cases h:v=w
    · subst h;rw[if_pos rfl,hm]
    · rw[if_neg h,← hm,← mul_smul,a9,if_neg (Ne.symm h),zero_smul]
   | inr a=>
    change aE k Q w•(aW k Q a.1•m) =if Q.tgt a.1=w then aW k Q a.1•m else 0;rw[← mul_smul,cb]
    by_cases h:Q.tgt a.1=w
    · rw[if_pos h,if_pos h]
    · rw[if_neg h,if_neg h,zero_smul])
  (fun a x=>by
   cases x with
   | inl _=>
    dsimp [ao];split_ifs with hs
    · rfl
    · rw[← hm,← mul_smul,bU,if_neg hs,zero_smul]
   | inr b=>
    dsimp [ao];rw[← mul_smul,eE,zero_smul])
private theorem dH (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (v : V) {M : Type u} [aD M] [Module (ae k Q) M] (m : M) (hm : aE k Q v • m = m)
 (g : (ao Q v).ix → k) : fg k Q v m hm g = aF k (ae k Q) (g (ai af))•m + ∑ a:{a:E // Q.src a=v},
 algebraMap k (ae k Q) (g (aj a))•(aW k Q a.1•m):=by
 change(∑ x:PUnit.{u+1}⊕{a:E//Q.src a=v},_)=_
 rw[Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton];rfl
private theorem jH (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (v : V) {M : Type u} [aD M] [Module (ae k Q) M] (m : M) (hm : aE k Q v • m = m) :
 fg k Q v m hm (Pi.single (ai af) 1)=m:=by
 let bx:(ao Q v).ix:=ai af;change fg k Q v m hm (Pi.single bx 1)=m;rw[dH]
 have h1:(Pi.single bx (1:k):(ao Q v).ix→k) (ai af)=1:=aG bx 1
 have h2:∀ a:{a:E//Q.src a=v},(Pi.single bx (1:k):(ao Q v).ix→k) (aj a)=0:=fun _=>
  Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) Sum.inl_ne_inr.symm 1
 simp [h1,h2]
private noncomputable def gT (k : Type u) [aY k] {V E : Type u}
 [a5 V] [aH V] [a5 E] [aH E] (Q : aA V E) : RadSqZeroAlg k Q≃ₗ[ae k Q]∀ v:V,aC k Q v:=by
 have jg:∀ v:V,aE k Q v•aE k Q v=aE k Q v:=fun v=>by
  change aE k Q v*aE k Q v=aE k Q v;rw[a9,if_pos rfl]
 let ir:(∀ v:V,aC k Q v)→ₗ[ae k Q]ae k Q:=∑ v:V,(fg k Q v (aE k Q v) (jg v)).comp (bE v)
 have jI:Function.Bijective ir:=by
  refine⟨?_,?_⟩
  · intro dn dx h;ext v x
    cases x with
    | inl u=>
     cases u
     have hv:=aS (ac RadSqZeroAlg.vert h) v
     have kc:∀ g:∀ w:V,aC k Q w,(ir g).vert v =g v (ai af):=by
      intro g;have hsum:∀(s:fo V) (F:V→ae k Q),(∑ w∈s,F w).vert v=∑ w∈s,(F w).vert v:=fun s F=>
       Finset.induction_on s rfl fun u s hu ih=>by
        rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac (_ + ·) ih
      have lJ:∀(w:V) (s:fo {a:E//Q.src a=w}) (F:{a:E//Q.src a=w}→ae k Q),
        (∑ a∈s,F a).vert v=∑ a∈s,(F a).vert v:=fun w s F=>
       Finset.induction_on s rfl fun u s hu ih=>by
        rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac (_ + ·) ih
      simp only[ir,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply];rw[hsum]
      have lH:∀ w:V,(fg k Q w (aE k Q w) (jg w) (g w)).vert v =if v=w then g w (ai af) else 0:=by
       intro w
       rw[dH];simp only[show ∀(c:k) (r:ae k Q),aF k (ae k Q) c•r=c•r from
        fun c r=>(Algebra.smul_def c r).symm]
       change(g w (ai af)•aE k Q w).vert v +(∑ a:{a:E//Q.src a=w},
         g w (aj a)•(aW k Q a.1*aE k Q w)).vert v=_
       rw[ff,aq fun a _=>by
        change(g w (aj a)•(aW k Q a.1*aE k Q w)).vert v=0;rw[bU,if_pos a.2];exact a2 _]
       rw[add_zero];change g w (ai af)*(if v=w then 1 else 0)=_;by_cases hvw:v=w<;>simp [hvw]
      simp [lH]
     rwa[kc dn,kc dx]at hv
    | inr a=>
     have ha:=aS (ac RadSqZeroAlg.arr h) a.1
     have kc:∀ g:∀ w:V,aC k Q w,(ir g).arr a.1=g v (aj a):=by
      intro g;have hsum:∀(s:fo V) (F:V→ae k Q),(∑ w∈s,F w).arr a.1=∑ w∈s,(F w).arr a.1:=fun s F=>
       Finset.induction_on s rfl fun u s hu ih=>by
        rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac (_ + ·) ih
      have lJ:∀(w:V) (s:fo {b:E//Q.src b=w}) (F:{b:E//Q.src b=w}→ae k Q),
        (∑ b∈s,F b).arr a.1=∑ b∈s,(F b).arr a.1:=fun w s F=>
       Finset.induction_on s rfl fun u s hu ih=>by
        rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac (_ + ·) ih
      simp only[ir,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
      rw[hsum,Finset.sum_eq_single v]
      · rw[dH];simp only[show ∀(c:k) (r:ae k Q),aF k (ae k Q) c•r=c•r from
         fun c r=>(Algebra.smul_def c r).symm]
        change(g v (ai af)•aE k Q v).arr a.1 +(∑ b:{b:E//Q.src b=v},
          g v (aj b)•(aW k Q b.1*aE k Q v)).arr a.1=_
        rw[lJ];have hv0:(g v (ai af)•aE k Q v).arr a.1=0:=a2 _
        rw[hv0,zero_add,Finset.sum_eq_single a]
        · rw[bU,if_pos a.2];change g v (aj a)*(if a.1=a.1 then 1 else 0)=_;simp
        · intro b _ jN;rw[bU,if_pos b.2];have hne:a.1≠b.1:=fun heq=>jN (aK heq.symm)
          change g v (aj b)*(if a.1=b.1 then 1 else 0)=0;simp [hne]
        · intro tl;exact absurd (aI a) tl
      · intro w _ hwv
        rw[dH];simp only[show ∀(c:k) (r:ae k Q),aF k (ae k Q) c•r=c•r from
         fun c r=>(Algebra.smul_def c r).symm]
        change(g w (ai af)•aE k Q w).arr a.1 +(∑ b:{b:E//Q.src b=w},
          g w (aj b)•(aW k Q b.1*aE k Q w)).arr a.1=0
        rw[lJ];have hv0:(g w (ai af)•aE k Q w).arr a.1=0:=a2 _;rw[hv0,zero_add]
        refine aq fun b _=>?_
        rw[bU,if_pos b.2];have hne:a.1≠b.1:=fun heq=>hwv (b.2.symm.trans (heq ▸ a.2))
        change g w (aj b)*(if a.1=b.1 then 1 else 0)=0;simp [hne]
      · intro tx;exact absurd (aI v) tx
     rwa[kc dn,kc dx]at ha
  · intro x;let g:∀ v:V,aC k Q v:=fun v y=>
     match y with
     | Sum.inl _=>x.vert v
     | Sum.inr a=>x.arr a.1
    refine⟨g,?_⟩
    conv_rhs=>rw[dD k Q x]
    simp only[ir,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    have lH:∀ v:V,fg k Q v (aE k Q v) (jg v) (g v) =x.vert v•aE k Q v +
       ∑ a:{a:E//Q.src a=v},x.arr a.1•aW k Q a.1:=by
     intro v;rw[dH]
     simp only[show ∀(c:k) (r:ae k Q),
      aF k (ae k Q) c•r=c•r from fun c r=>(Algebra.smul_def c r).symm]
     change x.vert v•aE k Q v +∑ a:{a:E//Q.src a=v},x.arr a.1•(aW k Q a.1*aE k Q v)=_;congr 1
     refine aJ rfl fun a _=>?_
     rw[bU,if_pos a.2]
    simp_rw[lH,Finset.sum_add_distrib];congr 1
    exact Fintype.sum_fiberwise (fun a:E=>Q.src a) (fun a:E=>x.arr a•aW k Q a)
 exact(LinearEquiv.ofBijective ir jI).symm
private theorem b7 (k : Type u) [aY k] {V E : Type u} [Finite V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (v : V) : Module.Projective (ae k Q) (aC k Q v):=by
 cases nonempty_fintype V
 let e:=gT k Q
 let i:aC k Q v→ₗ[ae k Q]ae k Q:=e.symm.toLinearMap.comp (cp (ae k Q) (fun w=>(ao Q w).ix →k) v)
 let r:ae k Q→ₗ[ae k Q]aC k Q v:=(bE v).comp e.toLinearMap
 exact Module.Projective.of_split i r (cg fun x=>by simp [i,r])
private theorem cT (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) (bx : C.ix)
 (jL : ∀ y : C.ix, y ≠ bx → ∃ a : E, C.sp a bx = some y ∧ ∀ z : C.ix, C.sp a z = some y → z = bx) :
 IsIndecomposable (C.m k):=by
 let _:=C.fin;let _:=C.dec
 classical
 have j6:ci (C.m k):=⟨(Pi.single bx (1:k):C.ix→k),(0:C.ix→k),fun h=>by
   have h1:(Pi.single bx (1:k):C.ix→k) bx=0:=aS h bx;rw[Pi.single_eq_same]at h1
   exact dl h1⟩
 refine @cG _ _ (C.ix→k) _ _ j6 fun φ hφ=>?_
 let dK:C.m k:=Pi.single bx 1;let c:k:=φ dK bx
 have na:∀ y:C.ix,y≠bx→φ (Pi.single y 1)=c•Pi.single y 1:=by
  intro y hy;rcases jL y hy with⟨a,ha,jZ⟩
  have sf:aW k Q a•dK=Pi.single y 1:=by
   ext z;rw[C.as k a dK z,Finset.sum_eq_single bx]
   · by_cases hzy:z=y
     · subst hzy;simp [ha,dK]
     · have:C.sp a bx≠some z:=fun hz=>hzy (bg (ha.symm.trans hz)).symm
       simp [this,hzy]
   · intro w _ nH;simp [dK,nH]
   · intro hx;exact absurd (aI bx) hx
  conv_lhs=>rw[← sf]
  rw[φ.map_smul];ext z;rw[C.as k a (φ dK) z];by_cases hzy:z=y
  · subst hzy;rw[Finset.sum_eq_single bx]
    · rw[if_pos ha];have hs:(Pi.single z (1:k):C.ix→k) z=1:=aG z 1
      exact(bQ c).symm.trans (ac (c * ·) hs.symm)
    · intro w _ nH;rw[if_neg (fun hw=>nH (jZ w hw))]
    · intro hx;exact absurd (aI bx) hx
  · have iy:∀ w:C.ix,C.sp a w≠some z:=by
     intro w hw;by_cases nH:w=bx
     · subst nH;exact hzy (bg (ha.symm.trans hw)).symm
     · rcases jL w nH with⟨b,hb,_⟩
       exact absurd (C.sq a hb) (by simp [hw])
    rw[Finset.sum_eq_zero fun w _=>if_neg (iy w)]
    have hs:(Pi.single y (1:k):C.ix→k) z=0:=Pi.single_eq_of_ne (M:=fun _:C.ix=>k) hzy 1
    exact((ac (c * ·) hs).trans (a2 c)).symm
 have g6:∀ m:C.m k,m=m bx•dK+∑ y∈Finset.univ.erase bx,m y•(Pi.single y 1:C.m k):=by
  intro m;ext z;by_cases qB:z=bx
  · subst qB;simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,dK,aG,bQ]
    rw[aq (fun y hy=>by simp [(Finset.mem_erase.mp hy).1.symm]),a3]
  · simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,dK,au qB,a2,bI]
    rw[Finset.sum_eq_single z]
    · simp
    · intro y _ hyz;simp [Ne.symm hyz]
    · intro hz;exact absurd (Finset.mem_erase.mpr ⟨qB,aI z⟩) hz
 have iP:∀(s:k) (m:C.m k),φ (s•m)=s•φ m:=by
  intro s m;have _:=C.isScalarTower k
  rw[← algebraMap_smul (RadSqZeroAlg k Q) s m,φ.map_smul,algebraMap_smul]
 have hφ2 : φ (φ dK)=φ dK:=ac (fun ψ=>ψ dK) hφ
 have hφe : φ (φ dK)=c•φ dK +∑ y∈Finset.univ.erase bx,(φ dK y*c)•(Pi.single y 1:C.m k):=by
  conv_lhs=>rw[g6 (φ dK)]
  rw[map_add,iP,map_sum];congr 1;refine aJ rfl fun y hy=>?_
  rw[iP,na y (Finset.mem_erase.mp hy).1,smul_smul]
 have nB:c*c=c:=by
  have:=aS (hφe.symm.trans hφ2) bx
  simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]at this
  have hz:(∑ y∈Finset.univ.erase bx,φ dK y*c * (Pi.single y (1:k):C.ix→k) bx)=0:=
   aq fun y hy=>by simp [(Finset.mem_erase.mp hy).1.symm]
  rw[hz,add_zero]at this
  exact this
 have rn:∀ y:C.ix,y≠bx→(2*c-1) * φ dK y=0:=by
  intro y hy
  have:=aS (hφe.symm.trans hφ2) y
  simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]at this
  rw[Finset.sum_eq_single y]at this
  · simp only[Pi.single_eq_same,mul_one]at this
    calc(2*c-1) * φ dK y=(c * φ dK y+φ dK y*c) - φ dK y:=by ring
     _=0:=sub_eq_zero.mpr this
  · intro w _ hwy;simp [Ne.symm hwy]
  · intro sW;exact absurd (Finset.mem_erase.mpr ⟨hy,aI y⟩) sW
 have ps:c=0∨c=1:=(mul_eq_zero.mp (show c*(c-1)=0 by rw[mul_sub,mul_one,nB,sub_self])).imp
   id sub_eq_zero.mp
 rcases ps with hc0|hc1
 · left
   have qW : φ dK=0:=by
    ext y;by_cases mc:y=bx
    · subst mc;exact hc0
    · have h0:=rn y mc;rw[hc0]at h0;exact(by simpa using h0 : φ dK y=(0:k))
   ext m y
   conv_lhs=>rw[g6 m]
   rw[map_add,iP,qW,smul_zero,zero_add,map_sum]
   have:(∑ w∈Finset.univ.erase bx,φ (m w•Pi.single w 1))=0:=aq fun w hw=>by
     rw[iP,na w (Finset.mem_erase.mp hw).1,hc0,zero_smul,smul_zero]
   rw[this];rfl
 · right
   have pl : φ dK=dK:=by
    ext y;by_cases mc:y=bx
    · subst mc;simpa [dK] using hc1
    · have:=rn y mc
      rw[hc1,mul_one,show(2:k)-1=1 by ring,one_mul]at this
      simpa [dK,Pi.single_apply,mc] using this
   ext m y
   conv_lhs=>rw[g6 m]
   rw[map_add,iP,pl,map_sum]
   have hsum:(∑ w∈Finset.univ.erase bx,φ (m w•Pi.single w 1)) =
     ∑ w∈Finset.univ.erase bx,m w•Pi.single w 1:=
    aJ rfl fun w hw=>by rw[iP,na w (Finset.mem_erase.mp hw).1,hc1,one_smul]
   rw[hsum,← g6 m];rfl
private theorem b8 (k : Type u) [aY k] {V E : Type u} [aH V] [a5 E] [aH E] (Q : aA V E) (v : V) :
 IsIndecomposable (aC k Q v):=by
 refine cT k (ao Q v) (ai af) ?_
 rintro(⟨⟨⟩⟩|a) hy
 · exact absurd rfl hy
 · refine⟨a.1,?_,?_⟩
   · change(if h:Q.src a.1=v then some (aj ⟨a.1,h⟩) else none)=some (aj a);rw[dif_pos a.2]
   · rintro(⟨⟨⟩⟩|b) hb
     · rfl
     · cases hb
private theorem eG (k : Type u) [aY k] {V E : Type u} [a5 E] (Q : aA V E) (v : V) :
 IsIndecomposable (a4 k Q v) :=
 cT k (bN Q v) af (fun y hy=>by cases y;exact absurd rfl hy)

/-! ### Radical Submodule, Top Dimension Invariants, and Basicness -/

private structure aU (k : Type u) [aY k] {V E : Type u} (Q : aA V E) (M : Type u) where val : M
private theorem aU.ext {k V E M : Type u} [aY k] {Q : aA V E} {x y : aU k Q M}
    (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl
private instance jQ {k V E M : Type u} [aY k] {Q : aA V E} [aD M] : aD (aU k Q M) where
 add x y:=⟨x.val+y.val⟩
 add_assoc x y z:=aU.ext (add_assoc x.val y.val z.val)
 zero:=⟨0⟩
 zero_add x:=aU.ext (bI x.val)
 add_zero x:=aU.ext (a3 x.val)
 neg x:=⟨-x.val⟩
 sub x y:=⟨x.val-y.val⟩
 sub_eq_add_neg x y:=aU.ext (sub_eq_add_neg x.val y.val)
 neg_add_cancel x:=aU.ext (neg_add_cancel x.val)
 add_comm x y:=aU.ext (add_comm x.val y.val)
 nsmul n x:=⟨n•x.val⟩
 nsmul_zero x:=aU.ext (zero_nsmul x.val)
 nsmul_succ n x:=aU.ext (succ_nsmul x.val n)
 zsmul n x:=⟨n•x.val⟩
 zsmul_zero' x:=aU.ext (zero_zsmul x.val)
 zsmul_succ' n x:=aU.ext (SubNegMonoid.zsmul_succ' n x.val)
 zsmul_neg' n x:=aU.ext (SubNegMonoid.zsmul_neg' n x.val)
private noncomputable instance kZ {k V E M : Type u} [aY k]
 {Q : aA V E} [aD M] [Module (ae k Q) M] : Module k (aU k Q M) where
 smul c x:=⟨aF k (ae k Q) c•x.val⟩
 one_smul x:=aU.ext (by
  change aF k (ae k Q) 1•x.val=x.val;rw[map_one,one_smul])
 mul_smul fS fQ x:=aU.ext (by
  change aF k (ae k Q) (fS*fQ)•x.val =aF k (ae k Q) fS•(aF k (ae k Q) fQ•x.val)
  rw[map_mul,mul_smul])
 smul_zero c:=aU.ext (cm _)
 smul_add c x y:=aU.ext (b1 _ x.val y.val)
 add_smul fS fQ x:=aU.ext (by
  change aF k (ae k Q) (fS+fQ)•x.val =aF k (ae k Q) fS•x.val+aF k (ae k Q) fQ•x.val
  rw[map_add,add_smul])
 zero_smul x:=aU.ext (by
  change aF k (ae k Q) 0•x.val=0;rw[map_zero,zero_smul])
private def d1 (k : Type u) [aY k] {V E : Type u}
 (Q : aA V E) (M : Type u) [aD M] : aU k Q M →+ M where
 toFun:=aU.val
 map_zero':=rfl
 map_add' _ _:=rfl
private noncomputable def bK (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) (a : E) (M : Type u) [aD M] [Module (ae k Q) M] : cc k (aU k Q M) where
 carrier:={z | ∃ m:M,aW k Q a•m=z.val}
 add_mem':=by
  rintro ko kr ⟨x,hx⟩ ⟨y,hy⟩;exact⟨x+y,(b1 (aW k Q a) x y).trans (a7 (· + ·) hx hy)⟩
 zero_mem':=⟨0,cm (aW k Q a)⟩
 smul_mem':=by
  rintro c w ⟨x,hx⟩;refine⟨aF k (ae k Q) c•x,?_⟩
  change aW k Q a•(aF k (ae k Q) c•x) =aF k (ae k Q) c•w.val
  rw[← hx,← mul_smul,← mul_smul,Algebra.commutes]
private noncomputable def cK (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) (M : Type u) [aD M] [Module (ae k Q) M] : Submodule k (aU k Q M) :=
 ⨆ a:E,bK k Q a M
private noncomputable def bb (k : Type u) [aY k] {V E : Type u} [aH V]
 (Q : aA V E) (v : V) (M : Type u) [aD M] [Module (ae k Q) M] : cc k (aU k Q M) where
 carrier:={z|aE k Q v•z.val=z.val}
 add_mem':=fun{x y} hx hy=>by
  change aE k Q v•(x.val+y.val)=x.val+y.val;rw[smul_add,hx,hy]
 zero_mem':=cm (aE k Q v)
 smul_mem':=fun c {x} hx=>by
  change aE k Q v•(aF k (ae k Q) c•x.val) =aF k (ae k Q) c•x.val
  rw[← mul_smul,← Algebra.commutes,mul_smul,hx]
private noncomputable def f4 (k : Type u) [aY k] {V E : Type u}
 (Q : aA V E) {M N : Type u} [aD M] [Module (ae k Q) M]
 [aD N] [Module (ae k Q) N] (f : M →ₗ[ae k Q] N) : aU k Q M→ₗ[k]aU k Q N where
 toFun x:=⟨f x.val⟩
 map_add' x y:=aU.ext (f.map_add x.val y.val)
 map_smul' c x:=aU.ext (f.map_smul (aF k _ c) x.val)
private noncomputable def iK (k : Type u) [aY k] {V E : Type u}
 (Q : aA V E) {M N : Type u} [aD M] [Module (ae k Q) M]
 [aD N] [Module (ae k Q) N] (e : M ≃ₗ[ae k Q] N) : aU k Q M≃ₗ[k]aU k Q N where
 toFun x:=⟨e x.val⟩
 invFun y:=⟨e.symm y.val⟩
 map_add' x y:=aU.ext (e.map_add x.val y.val)
 map_smul' c x:=aU.ext (e.map_smul (aF k _ c) x.val)
 left_inv x:=aU.ext (e.left_inv x.val)
 right_inv y:=aU.ext (e.right_inv y.val)
private noncomputable def fy (k : Type u) [aY k] {V E : Type u} [aH V] [aH E] (Q : aA V E) (v : V)
 (M : Type u) [aD M] [Module (ae k Q) M] : ℕ :=
 Module.finrank k (bb k Q v M)-Module.finrank k ↥(bb k Q v M ⊓ cK k Q M)
private theorem ig (k : Type u) [aY k] {V E : Type u} [aH V] [aH E] (Q : aA V E)
 {M N : Type u} [aD M] [Module (ae k Q) M] [aD N] [Module (ae k Q) N] (e : M ≃ₗ[ae k Q] N) (v : V) :
 Module.finrank k (bb k Q v M)=Module.finrank k (bb k Q v N) ∧
 Module.finrank k ↥(bb k Q v M ⊓ cK k Q M) =Module.finrank k ↥(bb k Q v N ⊓ cK k Q N) ∧
 fy k Q v M=fy k Q v N:=by
 let ek:=iK k Q e;have hv:∀ x:aU k Q M,x∈bb k Q v M↔ek x∈bb k Q v N:=fun x=>by
  change aE k Q v•x.val=x.val↔aE k Q v•e x.val=e x.val;rw[← e.map_smul]
  exact⟨ac e,fun h=>e.injective h⟩
 have hr:∀ x:aU k Q M,x∈cK k Q M↔ek x∈cK k Q N:=by
  have oP:∀{X Y:Type u} [aD X] [Module (ae k Q) X] [aD Y] [Module (ae k Q) Y] (f:X→ₗ[ae k Q]Y)
    (x:aU k Q X),x∈cK k Q X→f4 k Q f x∈cK k Q Y:=by
   intro X Y _ _ _ _ f x hx;have p9:(cK k Q X).map (f4 k Q f)≤cK k Q Y:=by
    rw[cK,Submodule.map_iSup];refine iSup_le fun a=>?_
    rintro _ ⟨_,⟨m,hm⟩,rfl⟩;exact Submodule.mem_iSup_of_mem a ⟨f m,by rw[← f.map_smul,hm];rfl⟩
   exact p9 ⟨x,hx,rfl⟩
  exact fun x=>⟨oP e.toLinearMap x,fun h=>by
   have h':=oP e.symm.toLinearMap (ek x) h
   have heq:f4 k Q e.symm.toLinearMap (ek x)=x:=aU.ext (e.left_inv x.val);rwa[heq]at h'⟩
 let ev:bb k Q v M≃ₗ[k]bb k Q v N:=
  {toFun:=fun x=>⟨ek x.1,(hv x.1).mp x.2⟩
   invFun:=fun y=>⟨ek.symm y.1,(hv (ek.symm y.1)).mpr (by rw[ek.apply_symm_apply];exact y.2)⟩
   map_add':=fun x y=>aK (ek.map_add x.1 y.1)
   map_smul':=fun c x=>aK (ek.map_smul c x.1)
   left_inv:=fun x=>aK (ek.left_inv x.1)
   right_inv:=fun y=>aK (ek.right_inv y.1)}
 let rr : ↥(bb k Q v M ⊓ cK k Q M)≃ₗ[k] ↥(bb k Q v N ⊓ cK k Q N):=
  {toFun:=fun x=>⟨ek x.1,(hv x.1).mp x.2.1,(hr x.1).mp x.2.2⟩
   invFun:=fun y=>⟨ek.symm y.1,(hv _).mpr (by rw[ek.apply_symm_apply];exact y.2.1),
     (hr _).mpr (by rw[ek.apply_symm_apply];exact y.2.2)⟩
   map_add':=fun x y=>aK (ek.map_add x.1 y.1)
   map_smul':=fun c x=>aK (ek.map_smul c x.1)
   left_inv:=fun x=>aK (ek.left_inv x.1)
   right_inv:=fun y=>aK (ek.right_inv y.1)}
 refine⟨a8 ev,a8 rr,?_⟩
 simp only[fy,LinearEquiv.finrank_eq ev,LinearEquiv.finrank_eq rr]
private noncomputable def iu (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) :
 aU k Q (C.m k)≃ₗ[k](C.ix→k) where
 toFun m:=m.val
 invFun f:=⟨f⟩
 map_add' _ _:=rfl
 map_smul' c m:=b4 (ae k Q) c (m.val:C.ix→k)
 left_inv _:=rfl
 right_inv _:=rfl
private theorem jS (k : Type u) [aY k] {V E : Type u} [aH V] [a5 E] {Q : aA V E}
 (C : bf Q) (v : V) : Module.finrank k (bb k Q v (C.m k)) = @Fintype.card {x:C.ix // C.dg x=v}
 (@Subtype.fintype C.ix (fun x=>C.dg x=v) (fun _=>inferInstance) C.fin):=by
 let _:=C.fin;let _:=C.dec;let eqv:bb k Q v (C.m k)≃ₗ[k]({x:C.ix//C.dg x=v}→k):=
  {toFun:=fun m x=>(m.1.val:C.ix→k) x.1
   invFun:=fun f=>⟨⟨fun x=>if h:C.dg x=v then f ⟨x,h⟩ else 0⟩,by
    refine ay fun x=>?_
    rw[C.vs k v _ x];by_cases h:C.dg x=v<;>simp [h]⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun c m=>ay fun x=>aS (b4 (ae k Q) c (m.1.val:C.ix→k)) x.1
   left_inv:=fun m=>aK (aU.ext (ay fun x=>by
    have hm:(aE k Q v•(m.1.val:C.ix→k)) x=(m.1.val:C.ix→k) x:=aS m.2 x;rw[C.vs k v m.1.val x]at hm
    by_cases h:C.dg x=v
    · exact dif_pos h
    · rw[if_neg h]at hm;exact(dif_neg h).trans hm))
   right_inv:=fun f=>ay fun x=>dif_pos x.2}
 rw[LinearEquiv.finrank_eq eqv,Module.finrank_pi]
private theorem jb (k : Type u) [aY k] {V E : Type u} [aH V] [a5 E] [aH E]
 (Q : aA V E) {u v : V} (huv : u ≠ v) : IsEmpty (aC k Q u≅aC k Q v):=by
 refine⟨fun iso=>?_⟩
 let e:=iso.toLinearEquiv
 have ms:∀(w:V) (m:aC k Q w),(⟨m⟩:aU k Q (aC k Q w))∈cK k Q (aC k Q w) →
   (m:(ao Q w).ix→k) (ai af)=0:=by
  intro w m hm;let p:aU k Q (aC k Q w)→ₗ[k]k:=
   {toFun:=fun g=>(g.val:(ao Q w).ix→k) (ai af),map_add':=fun _ _=>rfl
    map_smul':=fun c g=>aS (b4 (ae k Q) c (g.val:(ao Q w).ix→k)) (ai af)}
  have gA:cK k Q (aC k Q w)≤bD p:=by
   refine iSup_le fun a=>?_
   rintro z ⟨g,hg⟩;change(z.val:(ao Q w).ix→k) (ai af)=0
   rw[← hg,(ao Q w).as k a g (Sum.inl PUnit.unit)];refine aq fun x _=>?_
   cases x with
   | inl _=>
    refine am fun hc=>?_
    dsimp [ao]at hc
    by_cases hs:Q.src a=w
    · rw[dif_pos hs]at hc;cases hc
    · rw[dif_neg hs]at hc;cases hc
   | inr _=>exact am fun hc=>by cases hc
  exact gA hm
 have hsub:bb k Q u (aC k Q v)≤cK k Q (aC k Q v):=by
  intro m hm;let kz:(ao Q v).ix→k:=m.val;have qi:kz (ai af)=0:=by
   have h0:(aE k Q u•kz) (ai af)=kz (ai af):=aS hm (ai af)
   rw[(ao Q v).vs k u kz (Sum.inl PUnit.unit)]at h0
   change(if v=u then _ else 0)=_ at h0;rwa[if_neg huv.symm,eq_comm]at h0
  let fG:(ao Q v).ix→k:=Pi.single (ai af:(ao Q v).ix) 1
  have hsum:kz=∑ a:{a:E//Q.src a=v},kz (aj a)•(aW k Q a.1•fG):=by
   refine ay fun x=>?_
   cases x with
   | inl s=>
    cases s;rw[qi];symm
    have mN:∀ a:{a:E//Q.src a=v},(aW k Q a.1•fG) (ai af)=0:=
     fun a=>ms v (aW k Q a.1•fG) (Submodule.mem_iSup_of_mem a.1 ⟨fG,rfl⟩)
    refine(Finset.sum_apply (ai af:(ao Q v).ix) c3 _).trans ?_
    exact aq fun a _=>mul_eq_zero_of_right _ (mN a)
   | inr a=>
    symm
    refine(Finset.sum_apply (aj a:(ao Q v).ix) c3 _).trans ?_
    rw[Finset.sum_eq_single a]
    · change kz (aj a)*(aW k Q a.1•fG) (aj a)=kz (aj a);have h1:(aW k Q a.1•fG) (aj a)=1:=by
       refine((ao Q v).as k a.1 fG (aj a)).trans ?_
       refine(az (ai af:(ao Q v).ix) (fun y _ hy=>?_) (fun hy=>absurd (aI _) hy)).trans ?_
       · have nF:fG y=0:=au hy 1;rw[nF];split_ifs<;>rfl
       · have hst:(ao Q v).sp a.1 (ai af)=some (aj a):=dif_pos a.2
         exact(aw hst).trans (aG (ai af:(ao Q v).ix) 1)
      rw[h1,mul_one]
    · intro b _ jN;change kz (aj b)*(aW k Q b.1•fG) (aj a)=0;have h0:(aW k Q b.1•fG) (aj a)=0:=by
       refine((ao Q v).as k b.1 fG (aj a)).trans ?_
       refine(az (ai af:(ao Q v).ix) (fun y _ hy=>?_) (fun hy=>absurd (aI _) hy)).trans ?_
       · have nF:fG y=0:=au hy 1;rw[nF];split_ifs<;>rfl
       · refine am fun hc=>jN ?_
         dsimp [ao]at hc;rw[dif_pos b.2]at hc
         cases hc;rfl
      rw[h0,mul_zero]
    · intro ha;exact absurd (aI a) ha
  have sN:m=∑ a:{a:E//Q.src a=v},kz (aj a)•(⟨aW k Q a.1•fG⟩:aU k Q (aC k Q v)):=by
   refine aU.ext ?_
   have m4:(∑ a:{a:E//Q.src a=v},kz (aj a)•(⟨aW k Q a.1•fG⟩:aU k Q (aC k Q v))).val =
     ∑ a:{a:E//Q.src a=v},algebraMap k (ae k Q) (kz (aj a))•(aW k Q a.1•fG):=
    map_sum (d1 k Q (aC k Q v)) _ _
   rw[m4];refine hsum.trans (aJ rfl fun a _=>?_)
   exact(b4 (ae k Q) (kz (aj a)) (aW k Q a.1•fG)).symm
  rw[sN]
  exact Submodule.sum_mem _ fun a _=>(cK k Q (aC k Q v)).smul_mem (kz (aj a))
    (Submodule.mem_iSup_of_mem a.1 ⟨fG,rfl⟩)
 have n8:fy k Q u (aC k Q v)=0:=by
  have lq:bb k Q u (aC k Q v) ⊓ cK k Q (aC k Q v) =bb k Q u (aC k Q v):=inf_eq_left.mpr hsub
  rw[fy,lq,Nat.sub_self]
 have mx:0<fy k Q u (aC k Q u):=by
  have _:Module.Finite k (aU k Q (aC k Q u)):=ca (iu k (ao Q u)).symm
  have i6:bb k Q u (aC k Q u) ⊓ cK k Q (aC k Q u)<bb k Q u (aC k Q u):=by
   refine lt_of_le_of_ne inf_le_left fun heq=>?_
   let kS:(ao Q u).ix→k:=Pi.single (ai af) 1
   have oT:(⟨kS⟩:aU k Q (aC k Q u))∈bb k Q u (aC k Q u):=by
    refine ay fun x=>?_
    rw[(ao Q u).vs k u kS x]
    cases x with
    | inl s=>cases s;exact aw rfl
    | inr a=>
     have h0:kS (aj a)=0:=Pi.single_eq_of_ne (M:=fun _:(ao Q u).ix=>k)
       (fun h:(aj a:(ao Q u).ix)=ai af=>by cases h) 1
     rw[h0];split_ifs<;>rfl
   have rx:(⟨kS⟩:aU k Q (aC k Q u))∈cK k Q (aC k Q u):=(heq ▸ oT).2
   have hg1:kS (ai af)=1:=aG (ai af:(ao Q u).ix) 1;exact dl (hg1.symm.trans (ms u kS rx))
  exact Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt i6)
 rw[(ig k Q e u).2.2,n8]at mx
 exact Nat.lt_irrefl 0 mx

/-- Every finite radical-square-zero bound quiver algebra `RadSqZeroAlg k Q` is basic both as a
left module and (via `oppAlgEquiv`) as a right module over every field `k`. -/
theorem radSqZeroAlg_isBasicModule (k : Type u) [Field k] {V E : Type u}
    [Finite V] [Finite E] (Q : QuiverSpec V E) :
    IsBasicModule (ModuleCat.of (RadSqZeroAlg k Q) (RadSqZeroAlg k Q)) := by
 cases nonempty_fintype V;cases nonempty_fintype E;classical
 exact dE (aC k Q) (b8 k Q) (fun _ _ h=>jb k Q h) (gT k Q)

/-! ### Radical Exact Sequence and Projective Dimensions of Simple Modules -/

private theorem gj (k : Type u) [aY k] {V E : Type u} [Finite V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (v : V) : ∃(f:(∀ a:{a:E // Q.src a=v},a4 k Q (Q.tgt a.1))→ₗ[ae k Q] aC k Q v)
 (g:aC k Q v→ₗ[ae k Q]a4 k Q v),cl f∧bm g ∧(∀ x,g (f x)=0)∧(∀ p,g p=0→∃ x,f x=p):=by
 cases nonempty_fintype V
 let K:=∀ a:{a:E//Q.src a=v},a4 k Q (Q.tgt a.1);let f:K→ₗ[ae k Q]aC k Q v:=
  {toFun:=fun h x=>match x with
    | Sum.inl _=>0
    | Sum.inr a=>h a af
   map_add':=fun eo eZ=>ay fun x=>by cases x with|inl _=>exact(a3 0).symm|inr _=>rfl
   map_smul':=fun r h=>ay fun x=>by
    cases x with
    | inl u=>
     cases u
     symm
     change bf.smulFun k (ao Q v) r (fun x=>match x with|Sum.inl _=>0|Sum.inr a=>h a af) (ai af)=0
     unfold bf.smulFun
     dsimp [ao];rw[mul_zero,zero_add];refine aq fun a _=>aq fun y _=>?_
     cases y with
     | inl _=>split_ifs<;>simp
     | inr _=>rfl
    | inr b=>
     symm
     change bf.smulFun k (ao Q v) r (fun x=>match x with|Sum.inl _=>0|Sum.inr a=>h a af) (aj b) =
      bf.smulFun k (bN Q (Q.tgt b.1)) r (h b) af
     unfold bf.smulFun
     have hzero1:@Finset.sum E k _ c3 (fun a=>
       @Finset.sum (ao Q v).ix k _ (ao Q v).fin.elems (fun y=>@ite k ((ao Q v).sp a y=some (aj b))
         (@Option.instDecidableEq _ (ao Q v).dec _ _)
         (r.arr a*(match y with|Sum.inl _=>(0:k)|Sum.inr a=>h a af))
         0))=0:=by
      refine aq fun a _=>aq fun y _=>?_
      cases y with
      | inl s=>
       by_cases hst:(ao Q v).sp a (ai s)=some (aj b)
       · exact(aw hst).trans (a2 (r.arr a))
       · exact am hst
      | inr _=>exact am fun hc=>by cases hc
     have hzero2:@Finset.sum E k _ c3 (fun a=>@Finset.sum (bN Q (Q.tgt b.1)).ix k _
        (bN Q (Q.tgt b.1)).fin.elems (fun y=>@ite k ((bN Q (Q.tgt b.1)).sp a y=some af)
          (@Option.instDecidableEq _ (bN Q (Q.tgt b.1)).dec _ _)
          (r.arr a*h b y) 0))=0:=
      aq fun _ _=>aq fun _ _=>am fun hc=>by cases hc
     exact ac (r.vert (Q.tgt b.1)*h b af + ·) (hzero1.trans hzero2.symm)}
 let g:aC k Q v→ₗ[ae k Q]a4 k Q v:=fg k Q v (fun _=>1) (ay fun u=>by
   cases u
   rw[(bN Q v).vs k v (fun _=>(1:k)) PUnit.unit];exact aw rfl)
 have kg:∀ p:aC k Q v,g p af=p (ai af):=by
  intro p;have hz:∀ a:{a:E//Q.src a=v},(aW k Q a.1•(fun _=>(1:k):a4 k Q v)) af=0:=by
   intro a;rw[(bN Q v).as k a.1 (fun _=>(1:k)) PUnit.unit];exact aq fun _ _=>rfl
  have hgp:=aS (dH k Q v (fun _:(bN Q v).ix=>(1:k)) (ay fun u=>by
    cases u;rw[(bN Q v).vs k v (fun _=>(1:k)) PUnit.unit];exact aw rfl) p) af
  let nn:(bN Q v).ix→k:=fun _=>1
  have h1:(aF k (ae k Q) (p (ai af))•nn) af =p (ai af):=by rw[algebraMap_smul];exact bQ _
  have h2:∀ a:{a:E//Q.src a=v},(aF k (ae k Q) (p (aj a)) •(aW k Q a.1•nn)) af=0:=fun a=>by
   rw[algebraMap_smul];change p (aj a)*_=0;rw[hz a,mul_zero]
  have hsum:(∑ a:{a:E//Q.src a=v},aF k (ae k Q) (p (aj a))•(aW k Q a.1•nn)) af =0:=by
   refine(Finset.sum_apply af c3 _).trans (aq fun a _=>h2 a)
  exact hgp.trans ((a7 (· + ·) h1 hsum).trans (a3 _))
 refine⟨f,g,?_,?_,?_,?_⟩
 · intro eo eZ heq;ext a u;cases u
   exact aS heq (aj a)
 · intro s;let p:(ao Q v).ix→k:=fun x=>match x with|Sum.inl _=>s af|Sum.inr _=>0
   exact⟨p,ay fun u=>by cases u;exact kg p⟩
 · intro h;ext u;cases u;rw[kg];rfl
 · intro p hp;refine⟨fun a _=>p (aj a),ay fun x=>?_⟩
   cases x with
   | inl u=>cases u;exact((kg p).symm.trans (aS hp af)).symm
   | inr a=>rfl
private theorem dT (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E]
 (Q : aA V E) (v : V) (ot : ∀ a : E, Q.src a ≠ v) : projectiveDimension (a4 k Q v)=(0 : ℕ):=by
 cases nonempty_fintype V;classical
 obtain⟨f,g,_,hg,_,hex⟩:=gj k Q v;have jI:Function.Bijective g:=⟨fun eb d5 h=>by
  have h0:g (eb-d5)=0:=by rw[map_sub,h,sub_self]
  obtain⟨x,hx⟩:=hex _ h0;have px:x=0:=ay fun a=>absurd a.2 (ot a.1);rw[px,map_zero]at hx
  exact sub_eq_zero.mp hx.symm,hg⟩
 have iso:aC k Q v≅a4 k Q v:=(LinearEquiv.ofBijective g jI).toModuleIso
 rw[← projectiveDimension_eq_of_iso iso,Nat.cast_zero,projectiveDimension_eq_zero_iff]
 have _:=b7 k Q v
 exact⟨@ModuleCat.projective_of_categoryTheory_projective _ _ _ (b7 k Q v),(b8 k Q v).1⟩
private theorem gy (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E] (Q : aA V E) (v : V) {d : ℕ}
 (gA : ∀ a : E, Q.src a = v → projectiveDimension (a4 k Q (Q.tgt a)) ≤ d)
 (heq : ∃ a : E, Q.src a = v ∧ projectiveDimension (a4 k Q (Q.tgt a)) = d) :
 projectiveDimension (a4 k Q v)=(d+1 : ℕ):=by
 cases nonempty_fintype V;classical
 obtain⟨f,g,hf,hg,iT,hex⟩:=gj k Q v;have _:=b7 k Q v;rcases heq with⟨cy,iC,ni⟩
 have pO:projectiveDimension (ap (ae k Q) (∀ a:{a:E//Q.src a=v},a4 k Q (Q.tgt a.1)))=d:=
  jr (fun a:{a:E//Q.src a=v}=>a4 k Q (Q.tgt a.1)) (fun a=>gA a.1 a.2) ⟨⟨cy,iC⟩,ni⟩
 have _:ci (∀ a:{a:E//Q.src a=v},a4 k Q (Q.tgt a.1)):=by
  have _:c8 {a:E//Q.src a=v}:=⟨⟨cy,iC⟩⟩
  have _:ci (a4 k Q (Q.tgt cy)):=⟨fun _=>1,0,fun h=>dl (aS h af)⟩
  exact⟨Pi.single ⟨cy,iC⟩ (fun _=>1),0,fun h=>dl (by simpa using (by
       let jK:{a:E//Q.src a=v}:=⟨cy,iC⟩
       have h1:(Pi.single (M:=fun b:{a:E//Q.src a=v}=>(bN Q (Q.tgt b.1)).ix→k)
         jK (fun _=>(1:k))) jK af=1:=
        aS (aG (M:=fun b:{a:E//Q.src a=v}=>(bN Q (Q.tgt b.1)).ix→k) jK (fun _=>(1:k))) af
       exact h1.symm.trans (aS (aS h jK) af)))⟩
 have _:ci (a4 k Q v):=⟨fun _=>1,0,fun h=>dl (aS h af)⟩;exact fh (b8 k Q v) f g hf hg iT hex pO
private theorem qZ (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E]
 (Q : aA V E) (U : Set V) (md : ∀ v ∈ U, ∃ a : E, Q.src a = v ∧ Q.tgt a ∈ U) :
 ∀ v ∈ U, projectiveDimension (a4 k Q v) = ⊤ := by
 cases nonempty_fintype V;classical
 have kt:∀(m:ℕ) (v:V),v∈U→¬HasProjectiveDimensionLT (a4 k Q v) m:=by
  intro m;induction m with
  | zero=>
   intro v _ h0;exact(eG k Q v).1 ((hasProjectiveDimensionLT_zero_iff_isZero (a4 k Q v)).mp h0)
  | succ m ih=>
   intro v hv i6;rcases md v hv with⟨cy,iC,l6⟩
   obtain⟨f,g,hf,hg,iT,hex⟩:=gj k Q v;have _:=b7 k Q v;rcases m with _|m'
   · have iU:=(projective_iff_hasProjectiveDimensionLT_one (C:=ModuleCat.{u} (ae k Q))).mpr i6
     have _:ci (∀ a:{a:E//Q.src a=v},a4 k Q (Q.tgt a.1)):=⟨Pi.single ⟨cy,iC⟩ (fun _=>1),0,
      fun h=>dl (by
       let jK:{a:E//Q.src a=v}:=⟨cy,iC⟩
       have h1:(Pi.single (M:=fun b:{a:E//Q.src a=v}=>(bN Q (Q.tgt b.1)).ix→k)
         jK (fun _=>(1:k))) jK af=1:=
        aS (aG (M:=fun b:{a:E//Q.src a=v}=>(bN Q (Q.tgt b.1)).ix→k) jK (fun _=>(1:k))) af
       exact h1.symm.trans (aS (aS h jK) af))⟩
     have _:ci (a4 k Q v):=⟨fun _=>1,0,fun h=>dl (aS h af)⟩
     exact dS (b8 k Q v) f g hf hg iT hex iU
   · have hK:HasProjectiveDimensionLT (ap (ae k Q) (∀ a:{a:E//Q.src a=v},a4 k Q (Q.tgt a.1)))
       (m'+1):=(cD f g hf hg iT hex m').mp i6
     let ret:Retract (a4 k Q (Q.tgt cy)) (ap (ae k Q) (∀ a:{a:E//Q.src a=v},a4 k Q (Q.tgt a.1))):=
      cF (cp (ae k Q) (fun a:{a:E//Q.src a=v}=>a4 k Q (Q.tgt a.1)) ⟨cy,iC⟩)
       (bE (⟨cy,iC⟩:{a:E//Q.src a=v})) (fun x=>by simp)
     exact ih (Q.tgt cy) l6 (ret.hasProjectiveDimensionLT (m'+1))
 intro v hv;by_contra hne
 rcases(projectiveDimension_ne_top_iff (a4 k Q v)).mp hne with⟨d,hd⟩;exact kt (d+1) v hv hd

/-! ### Universal Arbitrary-Cardinality Projective Cover over `RadSqZeroAlg k Q` -/

private theorem ie (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) {M : Type u} [aD M] [Module (ae k Q) M]
 (a : E) {m : M} (hm : (⟨m⟩ : aU k Q M) ∈ cK k Q M) : aW k Q a•m=0:=by
 let p:aU k Q M→ₗ[k]aU k Q M:=
  {toFun:=fun x=>⟨aW k Q a•x.val⟩,map_add':=fun x y=>aU.ext (b1 (aW k Q a) x.val y.val)
   map_smul':=fun c x=>aU.ext (by
    change aW k Q a•(aF k (ae k Q) c•x.val) =aF k (ae k Q) c•(aW k Q a•x.val)
    rw[← mul_smul,← mul_smul,Algebra.commutes])}
 have gA:cK k Q M≤bD p:=by
  refine iSup_le fun b=>?_
  rintro z ⟨x,hx⟩;refine aU.ext ?_
  change aW k Q a•z.val=0;rw[← hx,← mul_smul,eE,zero_smul]
 exact ac aU.val (gA hm)
private theorem f9 (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E] [aH E]
 (Q : aA V E) (K : Type u) [aD K] [Module (ae k Q) K] (lB : ∀ (a : E) (x : K), aW k Q a • x = 0) :
 ∃ κ : V→Type u,Nonempty ((∀ v:V,κ v→₀a4 k Q v)≃ₗ[ae k Q]K):=by
 cases nonempty_fintype V;classical
 let b:∀ v:V,Module.Basis (c0 k (bb k Q v K)) k (bb k Q v K):=fun v=>ch k (bb k Q v K)
 let κ : V→Type u:=fun v=>c0 k (bb k Q v K);let e1:∀ v:V,(κ v→₀a4 k Q v)≃ₗ[k](κ v→₀k):=fun v=>
  {toFun:=fun f=>f.mapRange (fun g=>g af) rfl,invFun:=fun f=>f.mapRange (fun c _=>c) rfl
   map_add':=fun fs fr=>bh fun _=>rfl
   map_smul':=fun c f=>bh fun _=>rfl
   left_inv:=fun f=>by ext i u;cases u;simp
   right_inv:=fun f=>by ext i;simp}
 let q9:(∀ v:V,κ v→₀a4 k Q v)→K:=fun f=>∑ v:V,((b v).repr.symm (e1 v (f v))).1.val
 let iP:(∀ v:V,κ v→₀a4 k Q v)→ₗ[ae k Q]K:=
  {toFun:=q9
   map_add':=fun fs fr=>by
    change(∑ v:V,((b v).repr.symm (e1 v (fs v+fr v))).1.val) =
     (∑ v:V,((b v).repr.symm (e1 v (fs v))).1.val) +∑ v:V,((b v).repr.symm (e1 v (fr v))).1.val
    rw[← Finset.sum_add_distrib];exact aJ rfl fun v _=>by rw[map_add,map_add];rfl
   map_smul':=fun r f=>by
    have iE:∀(v:V) (x:bb k Q v K),r•x.1.val =algebraMap k (ae k Q) (r.vert v)•x.1.val:=by
     intro v x
     conv_lhs=>rw[dD k Q r]
     rw[add_smul,Finset.sum_smul,Finset.sum_smul]
     have h2:(∑ a:E,(r.arr a•aW k Q a)•x.1.val)=0:=aq fun a _=>by
       rw[Algebra.smul_def,mul_smul,lB a x.1.val,smul_zero]
     rw[h2,add_zero,Finset.sum_eq_single v]
     · rw[Algebra.smul_def,mul_smul,x.2]
     · intro w _ hwv;have hx:aE k Q v•x.1.val=x.1.val:=x.2
       have h0:aE k Q w•x.1.val=0:=by rw[← hx,← mul_smul,a9,if_neg hwv,zero_smul]
       rw[Algebra.smul_def,mul_smul,h0,smul_zero]
     · intro hv;exact absurd (aI v) hv
    simp only[q9,Finset.smul_sum,RingHom.id_apply];refine aJ rfl fun v _=>?_
    rw[iE v];have rJ:e1 v (r•f v)=r.vert v•e1 v (f v):=by
     ext i;change(r•f v i) af=r.vert v*f v i af
     change r.vert v*f v i af +∑ a:E,∑ z:PUnit,(if(none:Option PUnit)=some af then _ else 0)=_;simp
    rw[Pi.smul_apply,rJ,map_smul];rfl}
 have jI:Function.Bijective iP:=by
  have iU:∀(w:V) (f:∀ v:V,κ v→₀a4 k Q v),aE k Q w•iP f=((b w).repr.symm (e1 w (f w))).1.val:=by
   intro w f;change aE k Q w•∑ v:V,((b v).repr.symm (e1 v (f v))).1.val=_
   rw[Finset.smul_sum,Finset.sum_eq_single w]
   · exact((b w).repr.symm (e1 w (f w))).2
   · intro v _ hvw
     have hv:aE k Q v•((b v).repr.symm (e1 v (f v))).1.val =
       ((b v).repr.symm (e1 v (f v))).1.val:=((b v).repr.symm (e1 v (f v))).2
     rw[← hv,← mul_smul,a9,if_neg hvw.symm,zero_smul]
   · intro hw;exact absurd (aI w) hw
  refine⟨?_,?_⟩
  · intro fs fr h;ext w i u;cases u
    have hw:(b w).repr.symm (e1 w (fs w))=(b w).repr.symm (e1 w (fr w)):=
     aK (aU.ext ((iU w fs).symm.trans ((ac (aE k Q w • ·) h).trans (iU w fr))))
    exact aS (ac DFunLike.coe ((b w).repr.symm.injective hw)) i
  · intro x;have lP:∀ v:V,(⟨aE k Q v•x⟩:aU k Q K)∈bb k Q v K:=by
     intro v;change aE k Q v•(aE k Q v•x)=aE k Q v•x;rw[← mul_smul,a9,if_pos rfl]
    refine⟨fun v=>(e1 v).symm ((b v).repr ⟨⟨aE k Q v•x⟩,lP v⟩),?_⟩
    change ∑ v:V,((b v).repr.symm (e1 v ((e1 v).symm ((b v).repr ⟨⟨aE k Q v•x⟩,lP v⟩)))).1.val=x
    simp only[LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    rw[← Finset.sum_smul,gt,one_smul]
 exact⟨κ,⟨LinearEquiv.ofBijective iP jI⟩⟩
private theorem fD (k : Type u) [aY k] {V E : Type u} [Finite V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (M : Type u) [aD M] [Module (ae k Q) M] : ∃(ι : V→Type u)
 (π : (∀ v:V,ι v→₀aC k Q v)→ₗ[ae k Q]M),bm π ∧∀ p:∀ v:V,ι v→₀aC k Q v,π p=0 →
 ∀ v:V,∀ i : ι v,p v i (ai af)=0:=by
 cases nonempty_fintype V
 let lt:∀ v:V,cc k ↥(bb k Q v M):=fun v=>(bb k Q v M ⊓ cK k Q M).comap (bb k Q v M).subtype
 have mM:∀ v:V,∃ C:cc k ↥(bb k Q v M),IsCompl (lt v) C:=fun v=>Submodule.exists_isCompl (lt v)
 let C:∀ v:V,cc k ↥(bb k Q v M):=fun v=>bj (mM v)
 let hC:∀ v:V,IsCompl ((bb k Q v M ⊓ cK k Q M).comap (bb k Q v M).subtype) (C v):=fun v=>a6 (mM v)
 let ι : V→Type u:=fun v=>c0 k (C v);let bC:∀ v:V,Module.Basis (ι v) k (C v):=fun v=>ch k (C v)
 let c1:∀(v:V) (i : ι v),aC k Q v→ₗ[ae k Q]M:=fun v i=>fg k Q v (bC v i).1.1.val (bC v i).1.2
 let ka:∀ v:V,(ι v→₀aC k Q v)→ₗ[ae k Q]M:=fun v=>
  {toFun:=fun f=>f.sum fun i g=>c1 v i g
   map_add':=fun fs fr=>
    Finsupp.sum_add_index' (fun i=>(c1 v i).map_zero) (fun i=>(c1 v i).map_add)
   map_smul':=fun r f=>by
    classical
    refine Finsupp.induction f (by simp) ?_
    intro i p g _ _ ih
    have gB:(Finsupp.single i p+g).sum (fun j q=>c1 v j q) =c1 v i p+g.sum (fun j q=>c1 v j q):=
     (Finsupp.sum_add_index' (fun j=>(c1 v j).map_zero) (fun j=>(c1 v j).map_add)).trans
      (ac (· + g.sum fun j q=>c1 v j q) (Finsupp.sum_single_index ((c1 v i).map_zero)))
    have sR:(r•(Finsupp.single i p+g)).sum (fun j q=>c1 v j q) =
      c1 v i (r•p)+(r•g).sum (fun j q=>c1 v j q):=by
     rw[b1,Finsupp.sum_add_index' (fun j=>(c1 v j).map_zero)
      (fun j=>(c1 v j).map_add),Finsupp.smul_single]
     exact ac (· + (r•g).sum fun j q=>c1 v j q) (Finsupp.sum_single_index ((c1 v i).map_zero))
    change(r•(Finsupp.single i p+g)).sum (fun j q=>c1 v j q) =
     r•(Finsupp.single i p+g).sum (fun j q=>c1 v j q)
    rw[sR,gB,smul_add,(c1 v i).map_smul];exact ac (r•c1 v i p + ·) ih}
 let π : (∀ v:V,ι v→₀aC k Q v)→ₗ[ae k Q]M:=∑ v:V,(ka v).comp (bE v);refine⟨ι,π,?_,?_⟩
 · have oF:∀(v:V) (y:C v),y.1.1.val∈LinearMap.range π:=by
    intro v y;let la : ι v→₀k:=(bC v).repr y;have hy:y=(bC v).repr.symm la:=by simp [la]
    rw[hy];refine Finsupp.induction la (by rw[map_zero];exact⟨0,π.map_zero⟩) ?_
    intro i c f _ _ ih;rw[map_add];refine Submodule.add_mem _ ?_ ih
    classical
    let p:∀ w:V,ι w→₀aC k Q w:=Pi.single v (Finsupp.single i (Pi.single (ai af) c));refine⟨p,?_⟩
    simp only[π,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    rw[Finset.sum_eq_single v]
    · simp only[p,Pi.single_eq_same]
      have h1:ka v (Finsupp.single i (Pi.single (ai af) c)) =c1 v i (Pi.single (ai af) c):=
       Finsupp.sum_single_index ((c1 v i).map_zero)
      rw[h1]
      have i8:(Pi.single (ai af) c:(ao Q v).ix→k) =aF k (ae k Q) c •
         (Pi.single (ai af) (1:k):(ao Q v).ix→k):=by
       rw[algebraMap_smul];refine ay fun x=>?_
       change(Pi.single (ai af) c:(ao Q v).ix→k) x =c*(Pi.single (ai af) (1:k):(ao Q v).ix→k) x
       by_cases hx:x=ai af
       · subst hx
         exact(Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (ai af) c).trans ((ac (c * ·)
           (Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (ai af) (1:k))).trans (bQ c)).symm
       · exact(Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx c).trans
          ((ac (c * ·) (Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx (1:k))).trans (a2 c)).symm
      have jL:c1 v i (Pi.single (ai af) (1:k))=(bC v i).1.1.val:=
       jH k Q v (bC v i).1.1.val (bC v i).1.2
      rw[i8,(c1 v i).map_smul,jL];simp [Finsupp.linearCombination_single];rfl
    · intro w _ hwv;simp [p,Pi.single_eq_of_ne hwv]
    · intro hv;exact absurd (aI v) hv
   have gW:∀ x:M,∃ y∈LinearMap.range π,(⟨x-y⟩:aU k Q M)∈cK k Q M:=by
    intro x;have lP:∀ v:V,∃ yv∈LinearMap.range π,(⟨aE k Q v•x-yv⟩:aU k Q M)∈cK k Q M:=by
     intro v;have gY:(⟨aE k Q v•x⟩:aU k Q M)∈bb k Q v M:=by
      change aE k Q v•(aE k Q v•x)=aE k Q v•x;rw[← mul_smul,a9,if_pos rfl]
     have qh:(⟨⟨aE k Q v•x⟩,gY⟩:bb k Q v M) ∈
       (bb k Q v M ⊓ cK k Q M).comap (bb k Q v M).subtype⊔C v:=
      (hC v).sup_eq_top ▸ Submodule.mem_top
     rcases Submodule.mem_sup.mp qh with⟨r,hr,c,hc,hrc⟩
     refine⟨c.1.val,oF v ⟨c,hc⟩,?_⟩
     have hsub:aE k Q v•x-c.1.val=r.1.val:=
      (eq_sub_of_add_eq (ac (fun z:bb k Q v M=>z.1.val) hrc)).symm
     rw[hsub];exact hr.2
    refine⟨∑ v:V,bj (lP v),Submodule.sum_mem _ fun v _=>(a6 (lP v)).1,?_⟩
    have oN:x=∑ v:V,aE k Q v•x:=by rw[← Finset.sum_smul,gt,one_smul]
    have n2:(⟨x - ∑ v:V,bj (lP v)⟩:aU k Q M) =∑ v:V,(⟨aE k Q v•x-bj (lP v)⟩:aU k Q M):=by
     refine aU.ext ?_
     have m4:(∑ v:V,(⟨aE k Q v•x-bj (lP v)⟩ :aU k Q M)).val=∑ v:V,(aE k Q v•x-bj (lP v)):=
      map_sum (d1 k Q M) _ _
     rw[m4,Finset.sum_sub_distrib,← oN]
    rw[n2];exact Submodule.sum_mem _ fun v _=>(a6 (lP v)).2
   have ms:∀ z:M,(⟨z⟩:aU k Q M)∈cK k Q M→z∈LinearMap.range π:=by
    intro z hz;let mZ:cc k (aU k Q M):=
     {carrier:={w|w.val∈LinearMap.range π}
      add_mem':=(LinearMap.range π).add_mem
      zero_mem':=(LinearMap.range π).zero_mem
      smul_mem':=fun c _ hx=>(LinearMap.range π).smul_mem (aF k _ c) hx}
    have gA:cK k Q M≤mZ:=by
     refine iSup_le fun a=>?_
     rintro w ⟨m,hm⟩;change w.val∈LinearMap.range π;rw[← hm];rcases gW m with⟨y,hy,pB⟩
     have rA:m=y+(m-y):=by abel
     rw[rA,smul_add,ie k Q a pB,add_zero];exact(LinearMap.range π).smul_mem (aW k Q a) hy
    exact gA hz
   intro x;rcases gW x with⟨y,hy,hxy⟩
   have sh:x=y+(x-y):=by abel
   rw[sh];exact(LinearMap.range π).add_mem hy (ms (x-y) hxy)
 · intro p hp v
   have g6:∀(w:V) (i : ι w) (g:aC k Q w),c1 w i g=aF k (ae k Q) (g (ai af)) •(bC w i).1.1.val +
      ∑ a:{a:E//Q.src a=w},aF k (ae k Q) (g (aj a)) •(aW k Q a.1•(bC w i).1.1.val):=
    fun w i g=>dH k Q w (bC w i).1.1.val (bC w i).1.2 g
   let ef:∀ w:V,ι w→₀k:=fun w=>(p w).mapRange (fun g=>g (ai af)) rfl
   have lU:((bC v).repr.symm (ef v):C v).1.1 ∈(bb k Q v M ⊓ cK k Q M:cc k (aU k Q M)):=by
    refine⟨((bC v).repr.symm (ef v)).1.2,?_⟩
    have hvw:aE k Q v•π p=0:=by rw[hp,smul_zero]
    have hsplit:∀ w:V,∃ rw:M,(⟨rw⟩:aU k Q M)∈cK k Q M ∧
      ka w (p w)=((bC w).repr.symm (ef w):C w).1.1.val+rw:=by
     intro w
     classical
     have hF:∀ f : ι w→₀aC k Q w,∃ rw:M,(⟨rw⟩:aU k Q M)∈cK k Q M ∧
       ka w f=((bC w).repr.symm (f.mapRange (fun g=>g (ai af)) rfl) :C w).1.1.val+rw:=by
      intro f;refine Finsupp.induction f ⟨0,Submodule.zero_mem _,by simp;rfl⟩ ?_
      intro i g f' _ _ ih;rcases ih with⟨rw',hrw',heq'⟩
      let ri:M:=∑ a:{a:E//Q.src a=w},aF k (ae k Q) (g (aj a)) •(aW k Q a.1•(bC w i).1.1.val)
      have nv:(⟨ri⟩:aU k Q M)∈cK k Q M:=by
       have nW:(⟨ri⟩:aU k Q M)=∑ a:{a:E//Q.src a=w},
         g (aj a)•(⟨aW k Q a.1•(bC w i).1.1.val⟩:aU k Q M):=
        aU.ext (map_sum (d1 k Q M) _ _).symm
       rw[nW];exact Submodule.sum_mem _ fun a _=>
        (cK k Q M).smul_mem (g (aj a)) (Submodule.mem_iSup_of_mem a.1 ⟨_,rfl⟩)
      refine⟨ri+rw',Submodule.add_mem _ nv hrw',?_⟩
      have p7:(Finsupp.single i g+f').mapRange (fun q:aC k Q w=>q (ai af)) rfl =
        Finsupp.single i (g (ai af)) +f'.mapRange (fun q=>q (ai af)) rfl:=by
       ext j;change(Finsupp.single i g j+f' j) (ai af) =Finsupp.single i (g (ai af)) j+f' j (ai af)
       by_cases jD:j=i
       · subst jD;rw[Finsupp.single_eq_same,Finsupp.single_eq_same];rfl
       · rw[Finsupp.single_eq_of_ne jD,Finsupp.single_eq_of_ne jD];exact rfl
      rw[map_add,heq',p7,map_add]
      have mD:ka w (Finsupp.single i g)=c1 w i g:=Finsupp.sum_single_index ((c1 w i).map_zero)
      rw[mD,g6 w i g]
      have sl:((bC w).repr.symm (Finsupp.single i (g (ai af))) :C w).1.1.val =
        algebraMap k (ae k Q) (g (ai af))•(bC w i).1.1.val:=by
       simp [Finsupp.linearCombination_single];rfl
      have l7:((bC w).repr.symm (Finsupp.single i (g (ai af))) +
        (bC w).repr.symm (f'.mapRange (fun q=>q (ai af)) rfl)).1.1.val =
        ((bC w).repr.symm (Finsupp.single i (g (ai af)))).1.1.val +
         ((bC w).repr.symm (f'.mapRange (fun q=>q (ai af)) rfl)).1.1.val:=
       rfl
      rw[l7,sl];change _+ri+(_+rw')=_+(ri+rw')
      abel
     exact hF (p w)
    have nc : π p=(∑ w:V,((bC w).repr.symm (ef w):C w).1.1.val) +∑ w:V,bj (hsplit w):=by
     simp only[π,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
     rw[← Finset.sum_add_distrib];exact aJ rfl fun w _=>(a6 (hsplit w)).2
    rw[nc,smul_add,Finset.smul_sum]at hvw
    have mT:(∑ w:V,aE k Q v•((bC w).repr.symm (ef w):C w).1.1.val) =
      ((bC v).repr.symm (ef v):C v).1.1.val:=by
     rw[Finset.sum_eq_single v]
     · exact((bC v).repr.symm (ef v)).1.2
     · intro w _ hwv
       have hw:aE k Q w•((bC w).repr.symm (ef w):C w).1.1.val =
         ((bC w).repr.symm (ef w):C w).1.1.val:=
        ((bC w).repr.symm (ef w)).1.2
       rw[← hw,← mul_smul,a9,if_neg hwv.symm,zero_smul]
     · intro hv;exact absurd (aI v) hv
    rw[mT]at hvw
    have oy:∀ z:M,(⟨z⟩:aU k Q M)∈cK k Q M →(⟨aE k Q v•z⟩:aU k Q M)∈cK k Q M:=by
     intro z hz;let pv:aU k Q M→ₗ[k]aU k Q M:=
      {toFun:=fun x=>⟨aE k Q v•x.val⟩,map_add':=fun x y=>aU.ext (b1 _ x.val y.val)
       map_smul':=fun c x=>aU.ext (by
        change aE k Q v•(aF k _ c•x.val) =aF k _ c•(aE k Q v•x.val)
        rw[← mul_smul,← mul_smul,Algebra.commutes])}
     have gA:cK k Q M≤(cK k Q M).comap pv:=by
      refine iSup_le fun a=>?_
      rintro x ⟨m,hm⟩;change(⟨aE k Q v•x.val⟩:aU k Q M)∈cK k Q M;rw[← hm,← mul_smul,cb];split_ifs
      · exact Submodule.mem_iSup_of_mem a ⟨m,rfl⟩
      · rw[zero_smul];exact Submodule.zero_mem _
     exact gA hz
    have heq:((bC v).repr.symm (ef v):C v).1.1=-(⟨aE k Q v•∑ w:V,bj (hsplit w)⟩:aU k Q M):=
     aU.ext (eq_neg_of_add_eq_zero_left hvw)
    rw[heq];have lX:(⟨∑ w:V,bj (hsplit w)⟩:aU k Q M) =∑ w:V,(⟨bj (hsplit w)⟩:aU k Q M):=
     aU.ext (map_sum (d1 k Q M) (fun w:V=>(⟨bj (hsplit w)⟩:aU k Q M)) c3).symm
    refine(cK k Q M).neg_mem (oy _ ?_)
    rw[lX];exact Submodule.sum_mem _ fun w _=>(a6 (hsplit w)).1
   let y:C v:=(bC v).repr.symm (ef v)
   have nF:y.1∈(bb k Q v M ⊓ cK k Q M).comap (bb k Q v M).subtype ⊓ C v:=⟨lU,y.2⟩
   rw[(hC v).inf_eq_bot,Submodule.mem_bot]at nF
   have su:ef v=0:=(bC v).repr.symm.injective ((aK nF:y=0).trans (bk _).symm);intro i
   exact aS (ac DFunLike.coe su) i
private theorem fq (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E] (Q : aA V E) (m : ℕ)
 (lE : ∀ v : V, projectiveDimension (a4 k Q v) ≠ ⊤ → projectiveDimension (a4 k Q v) ≤ m)
 (M : ModuleCat.{u} (ae k Q)) (hM : projectiveDimension M ≠ ⊤) : projectiveDimension M≤(m+1 : ℕ):=by
 cases nonempty_fintype V;classical
 obtain⟨ι,π,gs,hE⟩:=fD k Q M;let P:=∀ v:V,ι v→₀aC k Q v
 have _:bP (ae k Q) P:=@eq _ _ _ _ (fun v=>ι v→₀aC k Q v) _ _ fun v=>
   @cW _ _ (ι v) (aC k Q v) _ _ (b7 k Q v)
 have nA:bP (ae k Q) P:=‹_›;let K:=bD π;have lB:∀(a:E) (x:K),aW k Q a•x=0:=by
  intro a ⟨p,hp⟩;apply aK
  ext v i y;have h0:=hE p hp v i;change(aW k Q a•p v i) y=0;rw[(ao Q v).as k];refine aq fun z _=>?_
  cases z with
  | inl u=>cases u;split_ifs<;>simp [h0]
  | inr _=>rfl
 obtain⟨κ,⟨eK⟩⟩:=f9 k Q K lB;rcases(projectiveDimension_ne_top_iff M).mp hM with⟨r,hr⟩
 have lh:projectiveDimension (ap (ae k Q) K)≠⊤:=by
  rcases r with _|r'
  · have hP:c4 M:=(cI M).mpr hr;have pW:Epi (ofHom π):=(cR (ofHom π)).mpr gs
    obtain⟨s,hs⟩:=Projective.factors (𝟙 M) (ofHom π)
    have sy:∀ x:M,π (s.hom x)=x:=fun x=>ac (fun φ : M⟶M=>φ.hom x) hs;let rK:P→ₗ[ae k Q]K:=
     {toFun:=fun p=>⟨p-s.hom (π p),by
       change π (p-s.hom (π p))=0;rw[map_sub,sy,sub_self]⟩
      map_add':=fun eb d5=>aK (by
       change(eb+d5)-s.hom (π (eb+d5))=(eb-s.hom (π eb))+(d5-s.hom (π d5));rw[map_add,map_add];abel)
      map_smul':=fun c p=>aK (by
       change c•p-s.hom (π (c•p))=c•(p-s.hom (π p));rw[map_smul,map_smul,smul_sub])}
    let ret:Retract (ap (ae k Q) K) (ap (ae k Q) P):=cF K.subtype rK (fun x=>aK (by
      change x.1-s.hom (π x.1)=x.1;rw[x.2,map_zero,sub_zero]))
    have _:HasProjectiveDimensionLT (ap (ae k Q) P) 1:=
     projective_iff_hasProjectiveDimensionLT_one.mp
      (@ModuleCat.projective_of_categoryTheory_projective _ _ _ nA)
    have sj:HasProjectiveDimensionLT (ap (ae k Q) K) 1:=ret.hasProjectiveDimensionLT 1
    exact(projectiveDimension_ne_top_iff _).mpr ⟨0,sj⟩
  · have r6:HasProjectiveDimensionLE (ap (ae k Q) K) r':=(cD K.subtype π d4 gs
      (fun x=>x.2) (fun p hp=>⟨⟨p,hp⟩,rfl⟩) r').mp hr
    exact(projectiveDimension_ne_top_iff _).mpr ⟨r',r6⟩
 have nw:HasProjectiveDimensionLE (ap (ae k Q) K) m:=by
  have hV:∀ v:V,HasProjectiveDimensionLE (ap (ae k Q) (κ v→₀a4 k Q v)) m:=by
   intro v;by_cases hne:c8 (κ v)
   · rcases hne with⟨er⟩
     classical
     let iS:a4 k Q v→ₗ[ae k Q]K:=eK.toLinearMap.comp ((cp (ae k Q)
       (fun w=>κ w→₀a4 k Q w) v).comp (Finsupp.lsingle er))
     let rS:K→ₗ[ae k Q]a4 k Q v:=(Finsupp.lapply er).comp ((bE v).comp eK.symm.toLinearMap)
     let ret:Retract (a4 k Q v) (ap (ae k Q) K):=cF iS rS (fun x=>by simp [iS,rS])
     have rB:projectiveDimension (a4 k Q v)≠⊤:=fun ht=>
      lh (top_unique (ht ▸ ret.projectiveDimension_le))
     exact fE (κ v) m (a4 k Q v) ((projectiveDimension_le_iff _ m).mp (lE v rB))
   · have _:fp (κ v):=not_nonempty_iff.mp hne
     have hz:IsZero (ap (ae k Q) (κ v→₀a4 k Q v)):=(bi _).mpr inferInstance
     have _:=hz.hasProjectiveDimensionLT_zero
     exact hasProjectiveDimensionLT_of_ge _ 0 (m+1) (Nat.zero_le _)
  have pY:HasProjectiveDimensionLT (ap (ae k Q) (∀ v:V,κ v→₀a4 k Q v)) (m+1):=
   dP (fun v=>κ v→₀a4 k Q v) (m+1) hV
  exact hasProjectiveDimensionLT_of_iso eK.toModuleIso (m+1)
 rw[projectiveDimension_le_iff]
 exact(cD K.subtype π d4 gs (fun x=>x.2) (fun p hp=>⟨⟨p,hp⟩,rfl⟩) m).mpr nw

/-! ## Section 4: The Four-Parameter Chain-Bridge Algebras and Finite-`pd` Classification -/

/-- Underlying `k`-vector-space dimension (`finrank`) of a module over a `k`-algebra `A`, obtained
by restricting scalars along `algebraMap k A`. -/
noncomputable def algebraFinrank (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (M : Type u) [AddCommGroup M] [Module A M] : ℕ :=
  @Module.finrank k M _ _ (Module.compHom M (algebraMap k A))

/-- Vertex type `ULift.{u} (Fin (d₁ + d₂ + 2))` of the chain-bridge quiver: `0` is the left loop
vertex, `0 → 1 → ⋯ → d₁` is the left chain ending at sink `d₁`, `d₁ + 1` is the source vertex with
bridge `d₁ + 1 → d₁`, and `d₁ + 1 → d₁ + 2 → ⋯ → d₁ + d₂ + 1` is the right chain ending at the
right loop vertex `d₁ + d₂ + 1`. -/
abbrev ChainVert (d₁ d₂ : ℕ) : Type u :=
  ULift.{u} (Fin (d₁ + d₂ + 2))

/-- Arrow type of the four-parameter chain-bridge quiver `chainQuiver d₁ d₂ q₁ q₂`, consisting of
`q₁` loops at `0`, `d₁` left-chain steps, `1` bridge `d₁ + 1 → d₁`, `d₂` right-chain steps, and
`q₂` loops at `d₁ + d₂ + 1`. -/
inductive ChainArr (d₁ d₂ q₁ q₂ : ℕ) : Type u
  | leftLoop : Fin q₁ → ChainArr d₁ d₂ q₁ q₂
  | leftStep : Fin d₁ → ChainArr d₁ d₂ q₁ q₂
  | bridge : ChainArr d₁ d₂ q₁ q₂
  | rightStep : Fin d₂ → ChainArr d₁ d₂ q₁ q₂
  | rightLoop : Fin q₂ → ChainArr d₁ d₂ q₁ q₂
  deriving DecidableEq

/-- Canonical equivalence decomposing `ChainArr d₁ d₂ q₁ q₂` into its five finite arrow blocks. -/
def chainArrEquiv (d₁ d₂ q₁ q₂ : ℕ) :
    ChainArr d₁ d₂ q₁ q₂ ≃ ULift.{u} ((Fin q₁ ⊕ Fin d₁) ⊕ (PUnit.{1} ⊕ (Fin d₂ ⊕ Fin q₂))) where
  toFun a := ULift.up <| match a with
    | .leftLoop r => Sum.inl (Sum.inl r)
    | .leftStep i => Sum.inl (Sum.inr i)
    | .bridge => Sum.inr (Sum.inl PUnit.unit)
    | .rightStep j => Sum.inr (Sum.inr (Sum.inl j))
    | .rightLoop s => Sum.inr (Sum.inr (Sum.inr s))
  invFun x := match x.down with
    | Sum.inl (Sum.inl r) => .leftLoop r
    | Sum.inl (Sum.inr i) => .leftStep i
    | Sum.inr (Sum.inl PUnit.unit) => .bridge
    | Sum.inr (Sum.inr (Sum.inl j)) => .rightStep j
    | Sum.inr (Sum.inr (Sum.inr s)) => .rightLoop s
  left_inv a := ChainArr.casesOn a (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl)
  right_inv x := match x with
    | ⟨Sum.inl (Sum.inl _)⟩ => rfl
    | ⟨Sum.inl (Sum.inr _)⟩ => rfl
    | ⟨Sum.inr (Sum.inl PUnit.unit)⟩ => rfl
    | ⟨Sum.inr (Sum.inr (Sum.inl _))⟩ => rfl
    | ⟨Sum.inr (Sum.inr (Sum.inr _))⟩ => rfl

/-- Finite enumeration instance on `ChainArr d₁ d₂ q₁ q₂`. -/
instance instFintypeChainArr.{v} (d₁ d₂ q₁ q₂ : ℕ) : Fintype (ChainArr.{v} d₁ d₂ q₁ q₂) :=
  Fintype.ofEquiv (ULift.{v} ((Fin q₁ ⊕ Fin d₁) ⊕ (PUnit.{1} ⊕ (Fin d₂ ⊕ Fin q₂))))
    (chainArrEquiv.{v} d₁ d₂ q₁ q₂).symm

/-- The four-parameter chain-bridge quiver on `d₁ + d₂ + 2` vertices and
`d₁ + d₂ + 1 + q₁ + q₂` arrows. -/
def chainQuiver (d₁ d₂ q₁ q₂ : ℕ) :
    QuiverSpec (ChainVert d₁ d₂) (ChainArr d₁ d₂ q₁ q₂) where
  src a := match a with
    | .leftLoop _ => ⟨⟨0, Nat.zero_lt_succ _⟩⟩
    | .leftStep i =>
      ⟨⟨i.1, Nat.lt_trans i.2 (Nat.lt_add_of_pos_right (Nat.succ_pos (d₂ + 1)))⟩⟩
    | .bridge =>
      ⟨⟨d₁ + 1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_add_right d₁ d₂))⟩⟩
    | .rightStep j =>
      ⟨⟨d₁ + j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 d₁))⟩⟩
    | .rightLoop _ => ⟨⟨d₁ + d₂ + 1, Nat.lt_succ_self _⟩⟩
  tgt a := match a with
    | .leftLoop _ => ⟨⟨0, Nat.zero_lt_succ _⟩⟩
    | .leftStep i =>
      ⟨⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.2
        (Nat.le_trans (Nat.le_add_right d₁ d₂) (Nat.le_succ _)))⟩⟩
    | .bridge =>
      ⟨⟨d₁, Nat.lt_of_le_of_lt (Nat.le_add_right d₁ d₂)
        (Nat.lt_add_of_pos_right (Nat.succ_pos 1))⟩⟩
    | .rightStep j =>
      ⟨⟨d₁ + j.1 + 2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.add_lt_add_left j.2 d₁))⟩⟩
    | .rightLoop _ => ⟨⟨d₁ + d₂ + 1, Nat.lt_succ_self _⟩⟩

/-- The four-parameter radical-square-zero chain-bridge `k`-algebra
`ChainAlg k d₁ d₂ q₁ q₂ := RadSqZeroAlg k (chainQuiver d₁ d₂ q₁ q₂)`. -/
abbrev ChainAlg (k : Type u) (d₁ d₂ q₁ q₂ : ℕ) : Type u :=
  RadSqZeroAlg k (chainQuiver d₁ d₂ q₁ q₂)

private abbrev aN := ChainVert
private abbrev cP := ChainArr
private abbrev ce {a b c d} := @ChainArr.leftStep a b c d
private abbrev dh {a b c d} := @ChainArr.rightStep a b c d
private def bd {aa ad : ℕ} (n : ℕ) (h : n < aa + ad + 2) : aN aa ad :=
 ⟨⟨n,h⟩⟩
private def cX (aa ad : ℕ) (v : aN aa ad) : aN ad aa :=
 ⟨⟨ad+aa+1-v.down.1,Nat.sub_lt_succ (ad+aa+1) v.down.1⟩⟩
private theorem df (aa ad : ℕ) (v : aN aa ad) : cX ad aa (cX aa ad v)=v:=by
 rcases v with⟨⟨n,hn⟩⟩
 apply bl;apply aX
 change aa+ad+1-(ad+aa+1-n)=n;omega
private def cA (aa ad ak al : ℕ) : cP aa ad ak al→cP ad aa al ak
 | .leftLoop r => .rightLoop r
 | .leftStep i => .rightStep ⟨aa-(i.1+1),Nat.sub_lt (Nat.zero_lt_of_lt i.2) (Nat.succ_pos _)⟩
 | .bridge => .bridge
 | .rightStep j => .leftStep ⟨ad-(j.1+1),Nat.sub_lt (Nat.zero_lt_of_lt j.2) (Nat.succ_pos _)⟩
 | .rightLoop s => .leftLoop s
private theorem dq (aa ad ak al : ℕ) (a : cP aa ad ak al) : cA ad aa al ak (cA aa ad ak al a)=a:=by
 cases a with
 | leftLoop r=>rfl
 | leftStep i=>
  rcases i with⟨i,hi⟩
  change ce ⟨aa-(aa-(i+1)+1),_⟩=ce ⟨i,hi⟩;congr 1;apply aX;dsimp;omega
 | bridge=>rfl
 | rightStep j=>
  rcases j with⟨j,hj⟩
  change dh ⟨ad-(ad-(j+1)+1),_⟩=dh ⟨j,hj⟩;congr 1;apply aX;dsimp;omega
 | rightLoop s=>rfl
private theorem iW (aa ad ak al : ℕ) (a : cP aa ad ak al) :
 (chainQuiver ad aa al ak).src (cA aa ad ak al a) =cX aa ad ((chainQuiver aa ad ak al).tgt a):=by
 cases a<;>apply bl<;>apply aX<;>
  dsimp [chainQuiver,cA,cX]<;>omega
private theorem iZ (aa ad ak al : ℕ) (a : cP aa ad ak al) :
 (chainQuiver ad aa al ak).tgt (cA aa ad ak al a) =cX aa ad ((chainQuiver aa ad ak al).src a):=by
 cases a<;>apply bl<;>apply aX<;>
  dsimp [chainQuiver,cA,cX]<;>omega
private noncomputable def aT (k : Type u) [aY k] (aa ad ak al : ℕ) :
 (ChainAlg k aa ad ak al)ᵐᵒᵖ ≃ₐ[k]ChainAlg k ad aa al ak where
 toFun x:=
  {vert:=fun v=>x.unop.vert (cX ad aa v)
   arr:=fun a=>x.unop.arr (cA ad aa al ak a)}
 invFun y:=cQ
  {vert:=fun v=>y.vert (cX aa ad v)
   arr:=fun a=>y.arr (cA aa ad ak al a)}
 left_inv x:=et<|b9 (ay fun v=>ac x.unop.vert (df aa ad v))
  (ay fun a=>ac x.unop.arr (dq aa ad ak al a))
 right_inv y:=b9 (ay fun v=>ac y.vert (df ad aa v)) (ay fun a=>ac y.arr (dq ad aa al ak a))
 map_mul' x y:=b9 (ay fun _=>mul_comm _ _) (ay fun a=>by
   change y.unop.vert ((chainQuiver aa ad ak al).tgt (cA ad aa al ak a)) *
     x.unop.arr (cA ad aa al ak a) +
     y.unop.arr (cA ad aa al ak a) *
     x.unop.vert ((chainQuiver aa ad ak al).src (cA ad aa al ak a)) =
    x.unop.vert (cX ad aa ((chainQuiver ad aa al ak).tgt a)) *y.unop.arr (cA ad aa al ak a) +
     x.unop.arr (cA ad aa al ak a) *
     y.unop.vert (cX ad aa ((chainQuiver ad aa al ak).src a))
   have hs:=iW ad aa al ak a;have ht:=iZ ad aa al ak a;rw[hs,ht];ring)
 map_add' _ _:=rfl
 commutes' _:=rfl
private theorem jp (k : Type u) [aY k] (aa ad ak al : ℕ) (v : aN aa ad) :
 aT k aa ad ak al (cQ (aE k (chainQuiver aa ad ak al) v)) =
 aE k (chainQuiver ad aa al ak) (cX aa ad v):=by
 refine b9 (ay fun w=>?_) (ay fun _=>rfl)
 change(if cX ad aa w=v then(1:k) else 0) =if w=cX aa ad v then 1 else 0;by_cases h:w=cX aa ad v
 · rw[h,df,if_pos rfl,if_pos rfl]
 · rw[if_neg h,if_neg];intro hc;apply h;rw[← hc,df]
private theorem jt (k : Type u) [aY k] (aa ad ak al : ℕ) (a : cP aa ad ak al) :
 aT k aa ad ak al (cQ (aW k (chainQuiver aa ad ak al) a)) =
 aW k (chainQuiver ad aa al ak) (cA aa ad ak al a):=by
 refine b9 (ay fun _=>rfl) (ay fun b=>?_)
 change(if cA ad aa al ak b=a then(1:k) else 0) =if b=cA aa ad ak al a then 1 else 0
 by_cases h:b=cA aa ad ak al a
 · rw[h,dq,if_pos rfl,if_pos rfl]
 · rw[if_neg h,if_neg];intro hc;apply h;rw[← hc,dq]

/-- The `k`-vector-space dimension of `ChainAlg k d₁ d₂ q₁ q₂` is `2(d₁ + d₂) + 3 + q₁ + q₂`. -/
theorem chainAlg_finrank (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    Module.finrank k (ChainAlg k d₁ d₂ q₁ q₂) = 2 * (d₁ + d₂) + 3 + q₁ + q₂ := by
 rw[radSqZeroAlg_finrank]
 have hv:Fintype.card (ChainVert.{u} d₁ d₂)=d₁+d₂+2:=by rw[Fintype.card_ulift,Fintype.card_fin]
 have ha:Fintype.card (ChainArr.{u} d₁ d₂ q₁ q₂)=q₁+d₁+(1+(d₂+q₂)):=by
  rw[Fintype.card_congr (chainArrEquiv.{u} d₁ d₂ q₁ q₂),Fintype.card_ulift]
  simp only[Fintype.card_sum,Fintype.card_fin,Fintype.card_unique]
 rw[hv,ha];omega

/-- Opposite-algebra parameter-swap duality: `(ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ` is isomorphic as a
`k`-algebra to `ChainAlg k d₂ d₁ q₂ q₁`. -/
theorem chainAlg_opp_algEquiv (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    Nonempty ((ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ ≃ₐ[k] ChainAlg k d₂ d₁ q₂ q₁) := by
 exact⟨aT k d₁ d₂ q₁ q₂⟩

/-- Every chain-bridge algebra `ChainAlg k d₁ d₂ q₁ q₂` is a connected ring. -/
theorem chainAlg_isConnectedRing (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    IsConnectedRing (ChainAlg k d₁ d₂ q₁ q₂) := by
 refine radSqZeroAlg_isConnectedRing k (chainQuiver d₁ d₂ q₁ q₂) ⟨⟨bd 0 (by omega)⟩,?_⟩
 let Q:=chainQuiver d₁ d₂ q₁ q₂
 let rel:aN d₁ d₂→aN d₁ d₂→Prop:=fun x y=>∃ a,(Q.src a=x∧Q.tgt a=y)∨(Q.src a=y∧Q.tgt a=x)
 have ic:∀ n (h1:n+1<d₁+d₂+2),rel (bd n (by omega)) (bd (n+1) h1):=by
  intro n h1;by_cases i6:n<d₁
  · exact⟨.leftStep ⟨n,i6⟩,Or.inl ⟨rfl,rfl⟩⟩
  · by_cases heq:n=d₁
    · subst heq;exact⟨.bridge,Or.inr ⟨rfl,rfl⟩⟩
    · have hj:n-(d₁+1)<d₂:=by omega
      refine⟨.rightStep ⟨n-(d₁+1),hj⟩,Or.inl ⟨?_,?_⟩⟩<;>
       (apply bl;apply aX;dsimp [Q,chainQuiver,bd];omega)
 have h0:∀ n (hn:n<d₁+d₂+2),Relation.ReflTransGen rel (bd 0 (by omega)) (bd n hn):=by
  intro n
  induction n with
  | zero=>intro _;exact Relation.ReflTransGen.refl
  | succ m ih=>
   intro hm;exact Relation.ReflTransGen.tail (ih (by omega)) (ic m hm)
 have hsymm:∀{x y},Relation.ReflTransGen rel x y→Relation.ReflTransGen rel y x:=by
  intro x y h
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hxy ih=>
   refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ?_) ih
   rcases hxy with⟨a,h1|h2⟩
   · exact⟨a,Or.inr h1⟩
   · exact⟨a,Or.inl h2⟩
 intro⟨⟨u,hu⟩⟩ ⟨⟨v,hv⟩⟩;exact Relation.ReflTransGen.trans (hsymm (h0 u hu)) (h0 v hv)

/-- Every chain-bridge algebra `ChainAlg k d₁ d₂ q₁ q₂` is basic both as a left module and as a
right module (left `Aᵐᵒᵖ`-module) over every field `k`. -/
theorem chainAlg_isBasicModule (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    IsBasicModule (ModuleCat.of (ChainAlg k d₁ d₂ q₁ q₂) (ChainAlg k d₁ d₂ q₁ q₂)) ∧
      IsBasicModule (ModuleCat.of (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ) := by
 refine⟨radSqZeroAlg_isBasicModule k (chainQuiver d₁ d₂ q₁ q₂),?_⟩
 let e:=(aT k d₁ d₂ q₁ q₂).toRingEquiv;let B:=ap (ChainAlg k d₂ d₁ q₂ q₁) (ChainAlg k d₂ d₁ q₂ q₁)
 let Bres:=(aZ e.toRingHom).obj B
 have hB':IsBasicModule Bres:=(fB e B).mpr (radSqZeroAlg_isBasicModule k (chainQuiver d₂ d₁ q₂ q₁))
 let lin:Bres≃ₗ[(ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ](ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ:=
  {toFun:=fun x:ChainAlg k d₂ d₁ q₂ q₁=>e.symm x,invFun:=fun y=>e y
   map_add':=fun x y=>e.symm.map_add x y
   map_smul':=fun r (x:ChainAlg k d₂ d₁ q₂ q₁)=>by
    change e.symm (e r*x)=r*e.symm x;rw[map_mul,e.symm_apply_apply]
   left_inv:=e.apply_symm_apply
   right_inv:=e.symm_apply_apply}
 exact bV lin.toModuleIso hB'

/-! ### Simple-Module Projective Dimensions, `tM`, and Exact Finitistic Dimensions -/

private def bX (aa ad ak al : ℕ) : bf (chainQuiver aa ad ak al) where
 ix:=ULift.{u} (PUnit.{1}⊕Fin ak)
 fin:=inferInstance
 dec:=inferInstance
 dg _:=bd 0 (by omega)
 sp a x:=match a,x.down with
  | .leftLoop r,Sum.inl PUnit.unit=>some ⟨aj r⟩
  | _,_=>none
 ss:=fun{a x _} h=>by
  rcases x with⟨x⟩;cases a<;>cases x
  case leftLoop.inl=>exact rfl
  all_goals cases h
 st:=fun{a x _} h=>by
  rcases x with⟨x⟩;cases a<;>cases x
  case leftLoop.inl=>exact rfl
  all_goals cases h
 sq:=fun{a x y} b h1=>by
  rcases x with⟨x⟩;cases a<;>cases x<;>cases h1
  cases b<;>rfl
private abbrev dC (k : Type u) [aY k] (aa ad ak al : ℕ) : ModuleCat.{u} (ChainAlg k aa ad ak al) :=
 (bX aa ad ak al).m k
private theorem cx (k : Type u) [aY k] (aa ad ak al : ℕ) : IsIndecomposable (dC k aa ad ak al):=by
 refine cT k (bX aa ad ak al) ⟨ai af⟩ ?_
 intro⟨y⟩ hy
 cases y with
 | inl u=>cases u;exact absurd rfl hy
 | inr r=>
  refine⟨.leftLoop r,rfl,fun⟨z⟩ hz=>?_⟩
  cases z with|inl u=>cases u;rfl|inr _=>cases hz
private theorem d8 (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 1 ≤ aa) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) :
 (∀ r : ℕ,r < aa →projectiveDimension (a4 k (chainQuiver aa ad ak al) (bd (aa-r) (by omega))) =
 (r : ℕ)) ∧(∀ v:aN aa ad,(v.down.1=0∨aa+1≤v.down.1) →
 projectiveDimension (a4 k (chainQuiver aa ad ak al) v) = ⊤):=by
 let Q:=chainQuiver aa ad ak al
 have gz:∀ r : ℕ,r<aa →projectiveDimension (a4 k Q (bd (aa-r) (by omega)))=(r : ℕ):=by
  intro r
  induction r with
  | zero=>
   intro _;refine dT k Q (bd aa (by omega)) fun a ha=>?_
   have h1:=ac (fun v:aN aa ad=>v.down.1) ha
   cases a<;>dsimp [Q,chainQuiver,bd]at h1<;>omega
  | succ s ih=>
   intro hs;have hsub:aa-(s+1)<aa:=by omega
   let cy:cP aa ad ak al:=.leftStep ⟨aa-(s+1),hsub⟩;have kW:Q.src cy=bd (aa-(s+1)) (by omega):=rfl
   have l6:Q.tgt cy=bd (aa-s) (by omega):=by apply bl;apply aX;dsimp [Q,chainQuiver,cy,bd];omega
   have jZ:∀ a,Q.src a=bd (aa-(s+1)) (by omega)→a=cy:=by
    intro a ha;have h1:=ac (fun v:aN aa ad=>v.down.1) ha
    cases a with
    | leftStep i=>
     dsimp [Q,chainQuiver,bd]at h1
     exact ac ce (aX h1)
    | _=>dsimp [Q,chainQuiver,bd]at h1;omega
   refine gy k Q (bd (aa-(s+1)) (by omega))
    (fun b hb=>by rw[jZ b hb,l6,ih (by omega)])
    ⟨cy,kW,by rw[l6,ih (by omega)]⟩
 have lq:∀ v:aN aa ad,(v.down.1=0∨aa+1≤v.down.1) →projectiveDimension (a4 k Q v)=⊤:=by
  let U:Set (aN aa ad):={v|v.down.1=0∨aa+1≤v.down.1};refine qZ k Q U ?_
  intro v hv;rcases hv with hv0|hvge
  · refine⟨.leftLoop ⟨0,b3⟩,?_,Or.inl rfl⟩
    apply bl;apply aX;exact hv0.symm
  · by_cases i6:v.down.1<aa+ad+1
    · have hj:v.down.1-(aa+1)<ad:=by omega
      refine⟨.rightStep ⟨v.down.1-(aa+1),hj⟩,?_,?_⟩
      · apply bl;apply aX;dsimp [Q,chainQuiver];omega
      · right;dsimp [Q,chainQuiver];omega
    · refine⟨.rightLoop ⟨0,b2⟩,?_,?_⟩
      · apply bl;apply aX;dsimp [Q,chainQuiver];omega
      · right;dsimp [Q,chainQuiver];omega
 exact⟨gz,lq⟩
private noncomputable def d6 (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (v : V) (cy : {a : E // Q.src a = v}) : a4 k Q (Q.tgt cy.1)→ₗ[ae k Q]aC k Q v :=
 (bN Q (Q.tgt cy.1)).mh k (fun _=>(Pi.single (aj cy) (1:k):(ao Q v).ix→k)) (fun w _=>ay fun x=>by
   rw[(ao Q v).vs k w]
   change(if(ao Q v).dg x=w then _ else 0) =
    (if Q.tgt cy.1=w then(Pi.single (aj cy) (1:k):(ao Q v).ix→k) else 0) x
   by_cases hx:x=aj cy
   · subst hx;have hd:(ao Q v).dg (aj cy)=Q.tgt cy.1:=rfl;rw[hd];by_cases hw:Q.tgt cy.1=w
     · rw[if_pos hw,if_pos hw]
     · rw[if_neg hw,if_neg hw];rfl
   · have h0:(Pi.single (aj cy) (1:k):(ao Q v).ix→k) x=0:=au hx 1;rw[h0];by_cases hw:Q.tgt cy.1=w
     · rw[if_pos hw,h0];split_ifs<;>rfl
     · rw[if_neg hw];split_ifs<;>rfl)
  (fun a _=>ay fun x=>by
   rw[(ao Q v).as k a];refine aq fun y _=>?_
   cases y with
   | inl s=>
    cases s
    have h0:(Pi.single (aj cy) (1:k):(ao Q v).ix→k) (ai af)=0:=au (fun hc=>by cases hc) 1
    rw[h0];split_ifs<;>rfl
   | inr _=>exact am fun hc=>by cases hc)
private theorem bW (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E]
 (Q : aA V E) (v : V) (cy : {a : E // Q.src a = v}) (s : a4 k Q (Q.tgt cy.1)) (x : (ao Q v).ix) :
 d6 k Q v cy s x = @ite k (x=aj cy) ((ao Q v).dec x (aj cy)) (s af) 0:=by
 let _:=(ao Q v).dec
 have hsum:(d6 k Q v cy s:(ao Q v).ix→k) =aF k (ae k Q) (s af) •
    (Pi.single (aj cy) (1:k):(ao Q v).ix→k):=
  @Finset.sum_eq_single (bN Q (Q.tgt cy.1)).ix ((ao Q v).ix→k) _ c3 (fun u=>aF k (ae k Q) (s u) •
    (Pi.single (aj cy) (1:k):(ao Q v).ix→k)) af
   (fun u _ h=>by cases u;exact absurd rfl h) (fun h=>absurd (aI _) h)
 rw[congrFun hsum x,algebraMap_smul];change s af*(Pi.single (aj cy) (1:k):(ao Q v).ix→k) x=_
 by_cases hx:x=aj cy
 · subst hx
   exact(ac (s af * ·) (Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (aj cy) 1)).trans
    ((bQ _).trans (aw rfl).symm)
 · exact(ac (s af * ·) (Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx 1)).trans
    ((a2 _).trans (am hx).symm)
private noncomputable def dj (k : Type u) [aY k] {V E : Type u}
 [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E} (C : bf Q) (bx : C.ix) (v : V) (hv : C.dg bx = v) :
 aC k Q v→ₗ[ae k Q]C.m k :=
 let eX:C.m k:=fun y=>@ite k (y=bx) (C.dec y bx) 1 0
 fg k Q v eX (ay fun y=>(C.vs k v eX y).trans (by
  let _:=C.dec;by_cases h:y=bx
  · subst h;exact aw hv
  · dsimp only[eX];rw[if_neg h,ite_self]))
private theorem fe (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E}
 (C : bf Q) (bx : C.ix) (v : V) (hv : C.dg bx = v) (p : aC k Q v) (y : C.ix) : dj k C bx v hv p y =
 @ite k (y=bx) (C.dec y bx) (p (ai af)) 0 +∑ b:{a:E // Q.src a=v},
 @ite k (C.sp b.1 bx=some y) (@Option.instDecidableEq _ C.dec _ _) (p (aj b)) 0:=by
 let _:=C.dec;let eX:C.m k:=fun z=>@ite k (z=bx) (C.dec z bx) 1 0;dsimp only[dj];rw[dH]
 have i8:∀(s:k) (m:C.m k),(aF k (ae k Q) s•m) y=s*m y:=fun s m=>by
  change s*m y+∑ a,∑ z,(if C.sp a z=some y then(0:k)*m z else 0)=_;simp
 have iE:∀(u:fo {a:E//Q.src a=v}) (G:{a:E//Q.src a=v}→C.m k),
   (∑ b∈u,G b) y=∑ b∈u,G b y:=fun u G=>
  Finset.induction_on u rfl fun b u hu ih=>by
   rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac (G b y + ·) ih
 change(aF k (ae k Q) (p (ai af))•eX) y +(∑ b:{a:E//Q.src a=v},
   aF k (ae k Q) (p (aj b))•(aW k Q b.1•eX)) y=_
 rw[i8,iE];congr 1
 · dsimp only[eX];by_cases h:y=bx<;>simp [h]
 · refine aJ rfl fun b _=>?_
   rw[i8,C.as k b.1 eX y,az bx (fun z _ hz=>by dsimp only[eX];rw[if_neg hz,ite_self])
    (fun h=>absurd (aI _) h)]
   dsimp only[eX];rw[if_pos rfl];by_cases h:C.sp b.1 bx=some y<;>simp [h]
private theorem c5 (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E}
 (C : bf Q) (bx : C.ix) (v : V) (hv : C.dg bx = v)
 (km : ∀ b : {a : E // Q.src a = v}, C.sp b.1 bx ≠ some bx) (p : aC k Q v) :
 dj k C bx v hv p bx=p (ai af):=by
 let _:=C.dec;rw[fe,aw rfl,aq fun b _=>am (km b),a3]
private theorem cv (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E}
 (C : bf Q) (bx : C.ix) (v : V) (hv : C.dg bx = v)
 (y : C.ix) (hy : y ≠ bx) (lS : {a : E // Q.src a = v}) (nP : C.sp lS.1 bx = some y)
 (jZ : ∀ b : {a : E // Q.src a = v}, C.sp b.1 bx = some y → b = lS) (p : aC k Q v) :
 dj k C bx v hv p y=p (aj lS):=by
 let _:=C.dec
 rw[fe,am hy,bI,az lS (fun b _ hb=>am fun hc=>hb (jZ b hc)) (fun h=>absurd (aI _) h),aw nP]
private theorem dB (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E}
 (C : bf Q) (bx : C.ix) (v : V) (hv : C.dg bx = v)
 (y : C.ix) (hy : y ≠ bx) (km : ∀ b : {a : E // Q.src a = v}, C.sp b.1 bx ≠ some y) (p : aC k Q v) :
 dj k C bx v hv p y=0:=by
 let _:=C.dec;rw[fe,if_neg hy,zero_add,Finset.sum_eq_zero fun b _=>if_neg (km b)]
private theorem fO (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E}
 (C : bf Q) (bx : C.ix) (v : V) (hv : C.dg bx = v) (cy : {a : E // Q.src a = v})
 (km : ∀ b : {a : E // Q.src a = v}, C.sp b.1 bx ≠ some bx)
 (i5 : ∀ b : {a : E // Q.src a = v}, b ≠ cy → ∃ y : C.ix, y ≠ bx ∧ C.sp b.1 bx = some y ∧
 ∀ b' : {a : E // Q.src a = v}, C.sp b'.1 bx = some y → b' = b) (kj : ∀ y : C.ix, y ≠ bx →
 ∃ b : {a : E // Q.src a = v}, b ≠ cy ∧ C.sp b.1 bx = some y)
 {d : ℕ} (hd : projectiveDimension (a4 k Q (Q.tgt cy.1)) = d) :
 projectiveDimension (C.m k)=(d+1 : ℕ):=by
 classical
 let _:a5 V:=Fintype.ofFinite V;let _:=C.dec;let _:=(ao Q v).dec;let f:=d6 k Q v cy
 let g:=dj k C bx v hv;have _:bP (ae k Q) (aC k Q v):=b7 k Q v
 have _:ci (C.m k):=⟨0,fun _=>1,fun h=>zero_ne_one (aS h bx)⟩
 have _:ci (a4 k Q (Q.tgt cy.1)):=⟨0,fun _=>1,fun h=>zero_ne_one (aS h af)⟩
 refine fh (b8 k Q v) f g (fun kO hk hs=>ay fun u=>by
   cases u
   exact((aw rfl).symm.trans (bW k Q v cy kO (aj cy)).symm).trans ((aS hs (aj cy)).trans
     ((bW k Q v cy hk (aj cy)).trans (aw rfl))))
  (fun m=>⟨fun z=>match z with
    | Sum.inl PUnit.unit=>m bx
    | Sum.inr b=>match C.sp b.1 bx with|some y=>m y|none=>0,
   ay fun y=>by
    by_cases hy:y=bx
    · subst hy;exact c5 k C y v hv km _
    · obtain⟨b,hb,hst⟩:=kj y hy;obtain⟨y',_,s0,hu⟩:=i5 b hb
      cases bg (hst.symm.trans s0)
      refine(cv k C bx v hv y hy b hst hu _).trans ?_
      dsimp only;rw[hst]⟩)
  (fun s=>ay fun y=>by
   by_cases hy:y=bx
   · subst hy;exact(c5 k C y v hv km _).trans ((bW k Q v cy s _).trans (am fun h=>nomatch h))
   · obtain⟨b,hb,hst⟩:=kj y hy;obtain⟨y',_,s0,hu⟩:=i5 b hb
     cases bg (hst.symm.trans s0)
     exact(cv k C bx v hv y hy b hst hu _).trans ((bW k Q v cy s _).trans (am fun h=>hb (ct h))))
  (fun p hp=>⟨fun _=>p (aj cy),ay fun z=>by
   dsimp only[f];rw[bW]
   cases z with
   | inl u=>
    cases u;rw[if_neg fun h=>nomatch h];exact((c5 k C bx v hv km p).symm.trans (aS hp bx)).symm
   | inr b=>
    by_cases hb:b=cy
    · subst hb;exact aw rfl
    · have hne:(aj b:(ao Q v).ix)≠aj cy:=fun h=>hb (ct h);obtain⟨y,hy,hst,hu⟩:=i5 b hb
      exact(am hne).trans (((cv k C bx v hv y hy b hst hu p).symm.trans (aS hp y)).symm)⟩) hd
private theorem go (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E}
 (C : bf Q) (cV c6 s : C.ix) (dw eg : E) (ng : ∀ x : C.ix, C.dg x = C.dg cV → x = cV ∨
 ∃ a : E, C.sp a cV = some x ∧ ∀ z, C.sp a z = some x → z = cV)
 (k6 : ∀ x : C.ix, C.dg x = C.dg c6 → x = c6)
 (mv : C.sp dw cV = some s) (pJ : ∀ z, C.sp dw z = some s → z = cV)
 (n6 : C.sp eg c6 = some s) (qo : ∀ z, C.sp eg z = some s → z = c6)
 (jF : ∀ y : C.ix, y ≠ cV → y ≠ c6 →
 (∃ a : E, C.sp a cV = some y ∧ ∀ z, C.sp a z = some y → z = cV) ∨
 (∃ a : E, C.sp a c6 = some y ∧ ∀ z, C.sp a z = some y → z = c6)) : IsIndecomposable (C.m k):=by
 classical
 let _:a5 V:=Fintype.ofFinite V;let _:=C.dec
 have _:ci (C.m k):=⟨0,fun _=>1,fun h=>zero_ne_one (aS h cV)⟩;refine cG (C.ix→k) fun f hf=>?_
 let δ : C.ix→C.m k:=fun x y=>@ite k (y=x) (C.dec y x) 1 0;have hδs:∀ x,δ x x=1:=fun x=>aw rfl
 have hδn:∀{x y},y≠x→δ x y=0:=fun h=>am h;have iE:∀(r:k) (g:C.ix→k),f (r•g)=r•f g:=fun r g=>by
  rw[← algebraMap_smul (RadSqZeroAlg k Q) r,f.map_smul,algebraMap_smul]
 have ll:∀ x y,C.dg y≠C.dg x→f (δ x) y=0:=fun x y hne=>by
  have hv:aE k Q (C.dg x)•δ x=δ x:=ay fun z=>(C.vs k _ _ z).trans (by
    by_cases h:z=x
    · subst h;exact aw rfl
    · rw[hδn h,ite_self])
  have h:=aS (ac f hv.symm) y;rw[f.map_smul,C.vs k,if_neg hne]at h;exact h
 have ic:∀(a:E) (t y:C.ix),C.sp a t=some y →
   (∀ z,C.sp a z=some y→z=t)→aW k Q a•δ t=δ y:=fun a t y hst _=>
  ay fun z=>(C.as k a (δ t) z).trans ((az t (fun w _ hw=>by rw[hδn hw,ite_self])
    (fun h=>absurd (aI _) h)).trans (by
    rw[hst,hδs];by_cases hz:z=y
    · subst hz;exact(aw rfl).trans (hδs _).symm
    · exact(am fun hc=>hz (bg hc).symm).trans (hδn hz).symm))
 have mS:∀(a:E) (t y:C.ix),C.sp a t=some y →
   (∀ z,C.sp a z=some y→z=t)→f (δ y) y=f (δ t) t:=fun a t y hst hu=>by
  have h:=aS (ac f (ic a t y hst hu).symm) y
  rw[f.map_smul,C.as k,az t (fun z _ hz=>am fun hc=>hz (hu z hc))
    (fun h=>absurd (aI _) h),aw hst]at h
  exact h
 have jB:∀(a:E) (t y:C.ix),C.sp a t=some y →
   (∀ w,C.sp a w=some y→w=t)→f (δ y)=f (δ t) t•δ y:=fun a t y hst hu=>
  ay fun z=>by
   change f (δ y) z=f (δ t) t * δ y z;by_cases hzy:z=y
   · subst hzy;rw[hδs,mul_one];exact mS a t z hst hu
   · rw[hδn hzy,mul_zero];have h:=aS (ac f (ic a t y hst hu).symm) z;rw[f.map_smul,C.as k]at h
     refine h.trans (aq fun w _=>?_)
     by_cases hc:C.sp a w=some z
     · rw[if_pos hc];by_cases pT:w=t
       · subst pT;exact absurd (bg (hc.symm.trans hst)) hzy
       · by_cases hd:C.dg w=C.dg t
         · have rX:∃ b,C.sp b t=some w:=by
            by_cases ht:t=cV
            · subst ht;exact(ng w hd).elim (fun hw=>absurd hw pT) fun⟨b,hb,_⟩=>⟨b,hb⟩
            · have sv:t=c6:=Decidable.byContradiction fun h2=>by
               rcases jF t ht h2 with⟨b,hb,_⟩|⟨b,hb,_⟩<;>
                exact absurd (C.sq a hb) (by rw[hst];exact fun q=>nomatch q)
              subst sv;exact absurd (k6 w hd) pT
           rcases rX with⟨b,hb⟩
           exact absurd (C.sq a hb) (by rw[hc];exact fun q=>nomatch q)
         · exact ll t w hd
     · exact am hc
 let c:k:=f (δ cV) cV;have nB:f (δ c6) c6=c:=(mS eg c6 s n6 qo).symm.trans (mS dw cV s mv pJ)
 have qC:f (δ c6)=c•δ c6:=ay fun z=>by
  change f (δ c6) z=c * δ c6 z;by_cases pA:z=c6
  · subst pA;rw[hδs,mul_one];exact nB
  · rw[hδn pA,mul_zero];exact ll c6 z fun hd=>pA (k6 z hd)
 have jX:c=0∨c=1:=by
  have h:=aS (LinearMap.congr_fun hf (δ c6)) c6;change f (f (δ c6)) c6=f (δ c6) c6 at h
  rw[qC,iE,qC]at h
  change c*(c * δ c6 c6)=c * δ c6 c6 at h;rw[hδs,mul_one]at h
  exact(mul_eq_zero.mp (show c*(c-1)=0 by rw[mul_sub,mul_one,h,sub_self])).imp
   id sub_eq_zero.mp
 have k4:∀ x:C.ix,x≠cV→f (δ x)=c•δ x:=fun x qv=>by
  by_cases pb:x=c6
  · subst pb;exact qC
  · rcases jF x qv pb with⟨a,ha,hu⟩|⟨a,ha,hu⟩
    · exact jB a cV x ha hu
    · rw[← nB];exact jB a c6 x ha hu
 let S:fo C.ix:=Finset.univ.filter fun z=>z≠cV∧C.dg z=C.dg cV
 have hsum:f (δ cV)=c•δ cV+∑ z∈S,f (δ cV) z•δ z:=ay fun y=>by
  simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply];by_cases hy:y=cV
  · subst hy;rw[hδs,bQ,aq fun z hz=>by rw[hδn (Finset.mem_filter.mp hz).2.1.symm,mul_zero],a3]
  · rw[hδn hy,mul_zero,zero_add];by_cases hd:C.dg y=C.dg cV
    · rw[Finset.sum_eq_single y (fun z _ hz=>by rw[hδn hz.symm,mul_zero])
       (fun h=>absurd (Finset.mem_filter.mpr ⟨aI _,hy,hd⟩) h),hδs,bQ]
    · rw[ll cV y hd];exact(aq fun z hz=>by
       rw[hδn fun h=>hd (by rw[h];exact(Finset.mem_filter.mp hz).2.2),
        a2]).symm
 have lf:f (c•δ cV+∑ z∈S,f (δ cV) z•δ z)=f (δ cV):=by
  rw[← hsum];exact LinearMap.congr_fun hf (δ cV)
 rw[map_add,iE,map_sum]at lf
 have ny:f (δ cV)=c•δ cV:=by
  rw[hsum,aq fun y hy=>by
   rcases Finset.mem_filter.mp hy with⟨_,oU,_⟩
   have he:=aS lf y;simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]at he
   have pj:(∑ z∈S,(f (f (δ cV) z•δ z)) y)=c*f (δ cV) y:=by
    rw[az y (fun z hz hzy=>by
      rw[iE,k4 z (Finset.mem_filter.mp hz).2.1]
      change f (δ cV) z*(c * δ z y)=0;rw[hδn hzy.symm,mul_zero,mul_zero])
     (fun h=>absurd hy h),iE,k4 y oU]
    change f (δ cV) y*(c * δ y y)=_;rw[hδs,mul_one,mul_comm]
   rw[pj]at he
   have se:f (δ cV) y=0:=by
    rcases jX with hc|hc
    · rw[hc,zero_mul,zero_add]at he;exact he.symm
    · rw[hc,one_mul]at he;exact add_left_cancel (he.trans (a3 _).symm)
   rw[se,zero_smul],a3]
 have j1:∀ g:C.ix→k,f g=c•g:=fun g=>by
  have hg:g=∑ x:C.ix,g x•δ x:=ay fun y=>by
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw[Finset.sum_eq_single y (fun x _ hx=>by rw[hδn hx.symm,mul_zero])
    (fun h=>absurd (aI _) h),hδs,bQ]
  conv_lhs=>rw[hg]
  conv_rhs=>rw[hg]
  rw[map_sum,Finset.smul_sum];refine aJ rfl fun x _=>?_
  rw[iE];by_cases hx:x=cV
  · subst hx;rw[ny];exact ay fun y=>mul_left_comm (g x) c (δ x y)
  · rw[k4 x hx];exact ay fun y=>mul_left_comm (g x) c (δ x y)
 rcases jX with hc|hc
 · exact Or.inl (cg fun g=>by rw[j1 g,hc,zero_smul];rfl)
 · exact Or.inr (cg fun g=>by rw[j1 g,hc,one_smul];rfl)
private theorem gM (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E}
 (C : bf Q) (cV c6 s : C.ix) (dM dU : V) (h6 : C.dg cV = dM) (h8 : C.dg c6 = dU)
 (dw : {a : E // Q.src a = dM}) (eg : {a : E // Q.src a = dU})
 (h12 : cV ≠ c6) (mD : s ≠ cV) (pj : s ≠ c6)
 (ln : C.sp dw.1 cV = some s) (lI : C.sp eg.1 c6 = some s)
 (nq : ∀ b : {a // Q.src a = dM}, C.sp b.1 cV = some s → b = dw)
 (mY : ∀ b : {a // Q.src a = dU}, C.sp b.1 c6 = some s → b = eg)
 (lc : ∀ b : {a // Q.src a = dM}, C.sp b.1 cV ≠ some cV ∧ C.sp b.1 cV ≠ some c6)
 (lL : ∀ b : {a // Q.src a = dU}, C.sp b.1 c6 ≠ some cV ∧ C.sp b.1 c6 ≠ some c6)
 (mI : ∀ b : {a // Q.src a = dM}, b ≠ dw → ∃ y : C.ix, y ≠ cV ∧ y ≠ c6 ∧ y ≠ s ∧
 C.sp b.1 cV = some y ∧ (∀ b' : {a // Q.src a = dM}, C.sp b'.1 cV = some y → b' = b) ∧
 (∀ b' : {a // Q.src a = dU}, C.sp b'.1 c6 ≠ some y))
 (my : ∀ b : {a // Q.src a = dU}, b ≠ eg → ∃ y : C.ix, y ≠ cV ∧ y ≠ c6 ∧ y ≠ s ∧
 C.sp b.1 c6 = some y ∧ (∀ b' : {a // Q.src a = dU}, C.sp b'.1 c6 = some y → b' = b) ∧
 (∀ b' : {a // Q.src a = dM}, C.sp b'.1 cV ≠ some y)) (kj : ∀ y : C.ix, y ≠ cV → y ≠ c6 → y ≠ s →
 (∃ b : {a // Q.src a = dM}, b ≠ dw ∧ C.sp b.1 cV = some y) ∨
 (∃ b : {a // Q.src a = dU}, b ≠ eg ∧ C.sp b.1 c6 = some y))
 (mA : projectiveDimension (a4 k Q (Q.tgt dw.1)) = (0 : ℕ)) :
 projectiveDimension (C.m k)=(1 : ℕ):=by
 classical
 let _:a5 V:=Fintype.ofFinite V;let _:=C.dec;let _:=(ao Q dM).dec;let _:=(ao Q dU).dec;let A:=ae k Q
 have rg:Q.tgt dw.1=Q.tgt eg.1:=(C.st ln).trans (C.st lI).symm;let fs:=d6 k Q dM dw
 let fr:a4 k Q (Q.tgt dw.1)→ₗ[A]aC k Q dU:=
  {toFun:=fun x=>d6 k Q dU eg x,map_add':=fun x y=>(d6 k Q dU eg).map_add x y
   map_smul':=fun r x=>by
    have rP:(@SMul.smul _ (a4 k Q (Q.tgt dw.1)) _ r x:PUnit→k) =
      @SMul.smul _ (a4 k Q (Q.tgt eg.1)) _ r x:=ay fun u=>by
     cases u
     change r.vert (Q.tgt dw.1)*x _+_=r.vert (Q.tgt eg.1)*x _+_;rw[rg]
    exact(ac (d6 k Q dU eg) rP).trans ((d6 k Q dU eg).map_smul r x)}
 let f:a4 k Q (Q.tgt dw.1)→ₗ[A]aC k Q dM×aC k Q dU:=fs.prod fr
 let g:aC k Q dM×aC k Q dU→ₗ[A]C.m k:=(dj k C cV dM h6).comp (bZ A _ _) -
   (dj k C c6 dU h8).comp (bF A _ _)
 have j2:∀ p:aC k Q dM×aC k Q dU,g p cV=p.1 (ai af):=
  fun p=>(a7 (· - ·) (c5 k C cV dM h6 (fun b=>(lc b).1) p.1)
   (dB k C c6 dU h8 cV h12 (fun b=>(lL b).1) p.2)).trans (sub_zero _)
 have j5:∀ p:aC k Q dM×aC k Q dU,g p c6=-p.2 (ai af):=fun p=>(a7 (· - ·)
   (dB k C cV dM h6 c6 h12.symm (fun b=>(lc b).2) p.1)
   (c5 k C c6 dU h8 (fun b=>(lL b).2) p.2)).trans (zero_sub _)
 have k3:∀ p:aC k Q dM×aC k Q dU,g p s=p.1 (aj dw)-p.2 (aj eg):=
  fun p=>a7 (· - ·) (cv k C cV dM h6 s mD dw ln nq p.1) (cv k C c6 dU h8 s pj eg lI mY p.2)
 have jY:∀ b (hb:b≠dw) y,C.sp b.1 cV=some y →
   ∀ p:aC k Q dM×aC k Q dU,g p y=p.1 (aj b):=fun b hb y hst p=>by
  obtain⟨y',oU,oW,_,s0,hu,sg⟩:=mI b hb
  cases bg (hst.symm.trans s0)
  exact(a7 (· - ·) (cv k C cV dM h6 y oU b hst hu p.1)
   (dB k C c6 dU h8 y oW sg p.2)).trans (sub_zero _)
 have j4:∀ b (hb:b≠eg) y,C.sp b.1 c6=some y →
   ∀ p:aC k Q dM×aC k Q dU,g p y=-p.2 (aj b):=fun b hb y hst p=>by
  obtain⟨y',oU,oW,_,s0,hu,qf⟩:=my b hb
  cases bg (hst.symm.trans s0)
  exact(a7 (· - ·) (dB k C cV dM h6 y oU qf p.1)
   (cv k C c6 dU h8 y oW b hst hu p.2)).trans (zero_sub _)
 have i5:cl f:=fun im il hx=>ay fun u=>by
  cases u
  exact((aw rfl).symm.trans (bW k Q dM dw im (aj dw)).symm).trans ((aS (ac dt hx) (aj dw)).trans
    ((bW k Q dM dw il (aj dw)).trans (aw rfl)))
 have gs:bm g:=fun m=>⟨(fun z=>match z with
    | Sum.inl PUnit.unit=>m cV
    | Sum.inr b=>if b=dw then m s else
                 match C.sp b.1 cV with|some y=>m y|none=>0,
   fun z=>match z with
    | Sum.inl PUnit.unit=>-m c6
    | Sum.inr b=>if b=eg then 0 else
                 match C.sp b.1 c6 with|some y=>-m y|none=>0),
   ay fun y=>by
    by_cases h1:y=cV
    · subst h1;exact j2 _
    · by_cases h2:y=c6
      · subst h2;exact(j5 _).trans (neg_neg _)
      · by_cases hs:y=s
        · subst hs;exact(k3 _).trans (by dsimp only;rw[if_pos rfl,if_pos rfl,sub_zero])
        · rcases kj y h1 h2 hs with⟨b,hb,hst⟩|⟨b,hb,hst⟩
          · exact(jY b hb y hst _).trans (by dsimp only;rw[if_neg hb,hst])
          · exact(j4 b hb y hst _).trans (by dsimp only;rw[if_neg hb,hst,neg_neg])⟩
 have iT:∀ x,g (f x)=0:=fun x=>ay fun y=>by
  by_cases h1:y=cV
  · subst h1;exact(j2 _).trans ((bW k Q dM dw x _).trans (am fun h=>nomatch h))
  · by_cases h2:y=c6
    · subst h2;exact(j5 _).trans (neg_eq_zero.mpr ((bW k Q dU eg x _).trans (am fun h=>nomatch h)))
    · by_cases hs:y=s
      · subst hs;refine(k3 _).trans ?_
        exact(a7 (· - ·) ((bW k Q dM dw x (aj dw)).trans (aw rfl))
         ((bW k Q dU eg x (aj eg)).trans (aw rfl))).trans
         (c9 _)
      · rcases kj y h1 h2 hs with⟨b,hb,hst⟩|⟨b,hb,hst⟩
        · exact(jY b hb y hst _).trans ((bW k Q dM dw x _).trans (am fun h=>hb (ct h)))
        · exact(j4 b hb y hst _).trans (neg_eq_zero.mpr
           ((bW k Q dU eg x _).trans (am fun h=>hb (ct h))))
 have hex:∀ p,g p=0→∃ x,f x=p:=fun p hp=>⟨fun _=>p.1 (aj dw),co (ay fun z=>by
    refine(bW k Q dM dw (fun _=>p.1 (aj dw)) z).trans ?_
    cases z with
    | inl u=>cases u;rw[if_neg fun h=>nomatch h]
             exact((j2 p).symm.trans (aS hp cV)).symm
    | inr b=>
     by_cases hb:b=dw
     · subst hb;exact aw rfl
     · have hne:(aj b:(ao Q dM).ix)≠aj dw:=fun h=>hb (ct h);obtain⟨y,_,_,_,hst,_,_⟩:=mI b hb
       exact(am hne).trans (((jY b hb y hst p).symm.trans (aS hp y)).symm))
   (ay fun z=>by
    refine(bW k Q dU eg (fun _=>p.1 (aj dw)) z).trans ?_
    cases z with
    | inl u=>cases u;rw[if_neg fun h=>nomatch h]
             exact(neg_eq_zero.mp ((j5 p).symm.trans (aS hp c6))).symm
    | inr b=>
     by_cases hb:b=eg
     · subst hb;exact(aw rfl).trans (sub_eq_zero.mp ((k3 p).symm.trans (aS hp s)))
     · have hne:(aj b:(ao Q dU).ix)≠aj eg:=fun h=>hb (ct h);obtain⟨y,_,_,_,hst,_,_⟩:=my b hb
       exact(am hne).trans (neg_eq_zero.mp ((j4 b hb y hst p).symm.trans (aS hp y))).symm)⟩
 have _:bP A (aC k Q dM):=b7 k Q dM;have _:bP A (aC k Q dU):=b7 k Q dU
 have pI:HasProjectiveDimensionLE (a4 k Q (Q.tgt dw.1)) 0:=
  (projectiveDimension_le_iff _ 0).mp (le_of_eq mA)
 have qb:HasProjectiveDimensionLE (C.m k) 1:=(cD f g i5 gs iT hex 0).mpr pI
 refine(fX (C.m k) 1).mpr ⟨qb,fun i6=>?_⟩
 have _:c4 (C.m k):=(cI (C.m k)).mpr i6;have _:Epi (ofHom g):=(cR _).mpr gs
 obtain⟨sec,qO⟩:=Projective.factors (𝟙 (C.m k)) (ofHom g)
 have rq:∀ m,g (sec.hom m)=m:=fun m=>aS (ac (fun φ : C.m k⟶_=>(φ.hom:_→_)) qO) m
 let r4:aC k Q dM:=Pi.single (ai af) 1;let rz:aC k Q dU:=Pi.single (ai af) 1
 let eb:aC k Q dM×aC k Q dU:=(r4,0);let d5:aC k Q dM×aC k Q dU:=(0,-rz)
 obtain⟨kO,oM⟩:=hex (eb-sec.hom (g eb)) (by rw[map_sub,rq,sub_self])
 obtain⟨hk,oj⟩:=hex (d5-sec.hom (g d5)) (by rw[map_sub,rq,sub_self])
 have oa:(sec.hom (g eb)).1 (ai af)=1:=by
  have h0:=((am fun h=>nomatch h).symm.trans (bW k Q dM dw kO (ai af)).symm).trans
   (aS (ac dt oM) (ai af))
  exact(sub_eq_zero.mp h0.symm).symm.trans (Pi.single_eq_same (M:=fun _:(ao Q dM).ix=>k) (ai af) 1)
 have nJ:(sec.hom (g d5)).1 (ai af)=0:=by
  have h0:=((am fun h=>nomatch h).symm.trans (bW k Q dM dw hk (ai af)).symm).trans
   (aS (ac dt oj) (ai af))
  exact(sub_eq_zero.mp h0.symm).symm
 let δs:C.ix→C.m k:=fun x y=>@ite k (y=x) (C.dec y x) 1 0;have pS:g eb=δs cV:=ay fun y=>by
  by_cases h1:y=cV
  · subst h1;exact(j2 eb).trans ((Pi.single_eq_same (M:=fun _:(ao Q dM).ix=>k)
     (ai af) 1).trans (aw rfl).symm)
  · refine(?_:g eb y=0).trans (am h1).symm
    by_cases h2:y=c6
    · subst h2;exact(j5 eb).trans neg_zero
    · by_cases hs:y=s
      · subst hs;exact(k3 eb).trans ((ac (· - (0:k)) (Pi.single_eq_of_ne (M:=fun _:(ao Q dM).ix=>k)
          (show(aj dw:(ao Q dM).ix)≠ai af from fun h=>nomatch h) 1)).trans (sub_zero 0))
      · rcases kj y h1 h2 hs with⟨b,hb,hst⟩|⟨b,hb,hst⟩
        · exact(jY b hb y hst eb).trans (Pi.single_eq_of_ne (M:=fun _:(ao Q dM).ix=>k)
            (show(aj b:(ao Q dM).ix)≠ai af from fun h=>nomatch h) 1)
        · exact(j4 b hb y hst eb).trans neg_zero
 have pz:g d5=δs c6:=ay fun y=>by
  by_cases h2:y=c6
  · subst h2;exact(j5 d5).trans ((neg_neg _).trans
     ((Pi.single_eq_same (M:=fun _:(ao Q dU).ix=>k) (ai af) 1).trans (aw rfl).symm))
  · refine(?_:g d5 y=0).trans (am h2).symm
    by_cases h1:y=cV
    · subst h1;exact j2 d5
    · by_cases hs:y=s
      · subst hs;exact(k3 d5).trans ((zero_sub _).trans (neg_eq_zero.mpr (neg_eq_zero.mpr
         (Pi.single_eq_of_ne (M:=fun _:(ao Q dU).ix=>k) (show(aj eg:(ao Q dU).ix)≠ai af from
           fun h=>nomatch h) 1))))
      · rcases kj y h1 h2 hs with⟨b,hb,hst⟩|⟨b,hb,hst⟩
        · exact jY b hb y hst d5
        · exact(j4 b hb y hst d5).trans ((neg_neg _).trans
           (Pi.single_eq_of_ne (M:=fun _:(ao Q dU).ix=>k) (show(aj b:(ao Q dU).ix)≠ai af from
             fun h=>nomatch h) 1))
 have has:∀(a:E) (t:C.ix),C.sp a t=some s→aW k Q a•δs t=δs s:=
  fun a t hst=>ay fun z=>(C.as k a (δs t) z).trans
   ((az t (fun w _ hw=>by dsimp only[δs];rw[if_neg hw,ite_self])
    (fun h=>absurd (aI _) h)).trans (by
    dsimp only[δs];rw[hst,if_pos rfl];by_cases hz:z=s
    · subst hz;exact(aw rfl).trans (aw rfl).symm
    · exact(am fun hc=>hz (bg hc).symm).trans (am hz).symm))
 have q2:∀(a:E) (q:aC k Q dM),(aW k Q a•q) (aj dw)=if a=dw.1 then q (ai af) else 0:=
  fun a q=>((ao Q dM).as k a q _).trans ((az (ai af) (fun w _ hw=>by cases w with
     | inl u=>cases u;exact absurd rfl hw
     | inr _=>exact am fun h=>nomatch h)
    (fun h=>absurd (aI _) h)).trans (by
    by_cases ha:a=dw.1
    · subst ha;rw[if_pos rfl];exact aw (dif_pos dw.2)
    · rw[if_neg ha];refine am fun hc=>ha ?_
      dsimp [ao]at hc;split_ifs at hc
      exact ac Subtype.val (ct (bg hc))))
 have he1:(sec.hom (δs s)).1 (aj dw)=1:=by
  rw[← has dw.1 cV ln,← pS,map_smul];exact(q2 dw.1 _).trans (by rw[if_pos rfl,oa])
 have kT:(sec.hom (δs s)).1 (aj dw)=0:=by
  rw[← has eg.1 c6 lI,← pz,map_smul];exact(q2 eg.1 _).trans (by split_ifs<;>simp [nJ])
 exact dl (he1.symm.trans kT)
private theorem dN (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 1 ≤ aa) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) :
 projectiveDimension (dC k aa ad ak al)=(aa : ℕ):=by
 let Q:=chainQuiver.{u} aa ad ak al;let C:=bX.{u} aa ad ak al
 let cs:ChainVert.{u} aa ad:=bd 0 (by omega)
 let cy:{a:ChainArr.{u} aa ad ak al//Q.src a=cs}:=⟨.leftStep ⟨0,aQ⟩,rfl⟩
 have ns:∀ b:{a//Q.src a=cs},b=cy∨∃ r:Fin ak,b=⟨.leftLoop r,rfl⟩:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | leftLoop r=>exact Or.inr ⟨r,rfl⟩
  | leftStep i=>
   dsimp [Q,chainQuiver,cs,bd]at hv
   exact Or.inl (aK (ac ce (aX hv)))
  | _=>dsimp [Q,chainQuiver,cs,bd]at hv;omega
 have rH:projectiveDimension (a4 k Q (Q.tgt cy.1))=((aa-1 : ℕ):dF ℕ∞):=by
  have h:=(d8 (ad:=ad) k aQ b3 b2).1 (aa-1) (by omega)
  rwa[show bd (aa-(aa-1)) (by omega)=Q.tgt cy.1 from
   bl _ _ (aX (show aa-(aa-1)=0+1 by omega))]at h
 have h:=fO k C ⟨ai af⟩ cs rfl cy
  (fun b=>by rcases ns b with rfl|⟨r,rfl⟩<;>exact fun hc=>nomatch hc)
  (fun b hb=>by
   rcases ns b with rfl|⟨r,rfl⟩
   · exact absurd rfl hb
   · refine⟨⟨aj r⟩,?_,rfl,fun b' hb'=>?_⟩
     · intro hc;cases hc
     · rcases ns b' with rfl|⟨r',rfl⟩
       · cases hb'
       · exact aK (ac ChainArr.leftLoop (ct (cE (bg hb')))))
  (fun⟨y⟩ hy=>by
   rcases y with⟨⟩|r
   · exact absurd rfl hy
   · exact⟨⟨.leftLoop r,rfl⟩,(fun hc=>by cases ac Subtype.val hc),rfl⟩) rH
 rwa[show aa-1+1=aa by omega]at h

/-- Exact little and big finitistic dimensions of `ChainAlg k d₁ d₂ q₁ q₂` on both sides: for all
`1 ≤ d₁`, `1 ≤ d₂`, `1 ≤ q₁`, `1 ≤ q₂`, both `finitisticDimension` and `bigFinitisticDimension`
equal `d₁` on `A` and `d₂` on `Aᵐᵒᵖ`. -/
theorem chainAlg_finitisticDimension (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    finitisticDimension (ChainAlg k d₁ d₂ q₁ q₂) = (d₁ : ℕ) ∧
      bigFinitisticDimension (ChainAlg k d₁ d₂ q₁ q₂) = (d₁ : ℕ) ∧
      finitisticDimension (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ = (d₂ : ℕ) ∧
      bigFinitisticDimension (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ = (d₂ : ℕ) := by
 have hone:∀{a b r s : ℕ},1≤a→1≤r→1≤s →finitisticDimension (ChainAlg k a b r s)=(a : ℕ) ∧
    bigFinitisticDimension (ChainAlg k a b r s)=(a : ℕ):=by
  intro a b r s ha hr hs;obtain⟨gz,lq⟩:=d8 (ad:=b) k ha hr hs
  have lE:∀ v:aN a b,projectiveDimension (a4 k (chainQuiver a b r s) v)≠⊤ →
    projectiveDimension (a4 k (chainQuiver a b r s) v)≤((a-1 : ℕ):dF ℕ∞):=by
   intro v hne;by_cases hv:v.down.1=0∨a+1≤v.down.1
   · exact absurd (lq v hv) hne
   · have i6:a-v.down.1<a:=by omega
     have jk:v=bd (a-(a-v.down.1)) (by omega):=by apply bl;apply aX;dsimp [bd];omega
     rw[jk,gz (a-v.down.1) i6];have gA:a-v.down.1≤a-1:=by omega
     exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr gA)
  have hbound:∀ M:ModuleCat.{u} (ChainAlg k a b r s),
    projectiveDimension M≠⊤→projectiveDimension M≤(a : ℕ):=by
   intro M hM;have h:=fq k (chainQuiver a b r s) (a-1) lE M hM;have mv:a-1+1=a:=by omega
   rwa[mv]at h
  exact fx a hbound ⟨dC k a b r s,(bX a b r s).mf k,dN k ha hr hs⟩
 obtain⟨hL1,hL2⟩:=hone (b:=d₂) hd₁ hq₁ hq₂;obtain⟨hR1,hR2⟩:=hone (b:=d₁) hd₂ hq₂ hq₁
 obtain⟨hC1,hC2⟩:=ei (aT k d₁ d₂ q₁ q₂).toRingEquiv;exact⟨hL1,hL2,hC1.trans hR1,hC2.trans hR2⟩

/-! ### Arbitrary-Cardinality Classification of Finite-`pd` Modules over `ChainAlg` -/

private def cw (aa ad ak al : ℕ) : bf (chainQuiver aa ad ak al) where
 ix:=ULift.{u} (Fin 2)
 fin:=inferInstance
 dec:=inferInstance
 dg x:=if x.down.1=0 then bd (aa+1) (by omega)
  else bd (min (aa+2) (aa+ad+1)) (by omega)
 sp a x:=match a with
  | .rightStep j=>if j.1=0∧x.down.1=0 then some ⟨1⟩ else none
  | _=>none
 ss:=fun{a x _} h=>by
  rcases x with⟨x⟩;cases a<;>dsimp at h
  case rightStep j=>
   split_ifs at h with hj
   rcases hj with⟨hj0,px⟩;rw[if_pos px];apply bl;apply aX;dsimp [chainQuiver,bd];omega
  all_goals cases h
 st:=fun{a x _} h=>by
  rcases x with⟨x⟩;cases a<;>dsimp at h
  case rightStep j=>
   split_ifs at h with hj
   cases h;rcases hj with⟨hj0,_⟩
   have sH:=j.2;rw[if_neg (by dsimp;omega : ¬((1:Fin 2).1=0))]
   apply bl;apply aX;dsimp [chainQuiver,bd];omega
  all_goals cases h
 sq:=fun{a x y} b h1=>by
  rcases x with⟨x⟩;cases a<;>dsimp at h1
  case rightStep j=>
   split_ifs at h1;cases h1
   cases b<;>dsimp
   case rightStep j'=>exact am fun h'=>Nat.one_ne_zero h'.2
  all_goals cases h1
private abbrev gu (k : Type u) [aY k] (aa ad ak al : ℕ) : ModuleCat.{u} (ChainAlg k aa ad ak al) :=
 (cw aa ad ak al).m k
private theorem ey (k : Type u) [aY k] {aa ad ak al : ℕ} (aV : 1 ≤ ad) :
 IsIndecomposable (gu k aa ad ak al):=by
 refine cT k (cw aa ad ak al) ⟨0⟩ ?_
 intro⟨y⟩ hy;rcases y with⟨n,hn⟩
 have qf:n=1:=by
  by_cases h0:n=0
  · exact absurd (ac ULift.up (aX h0)) hy
  · omega
 subst qf;refine⟨.rightStep ⟨0,aV⟩,rfl,fun⟨⟨m,hm⟩⟩ hz=>?_⟩
 by_cases qi:m=0
 · subst qi;rfl
 · exact absurd hz (by dsimp [cw];rw[if_neg (by omega)];intro hc;cases hc)
private theorem eJ (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 1 ≤ aa) (aV : 1 ≤ ad) :
 projectiveDimension (gu k aa ad ak al)=(1 : ℕ):=by
 have _:=aQ;let Q:=chainQuiver.{u} aa ad ak al;let C:=cw.{u} aa ad ak al
 let vs:ChainVert.{u} aa ad:=bd (aa+1) (by omega)
 let ab:{a:ChainArr.{u} aa ad ak al//Q.src a=vs}:=⟨.bridge,rfl⟩
 let ar:{a:ChainArr.{u} aa ad ak al//Q.src a=vs}:=
  ⟨.rightStep ⟨0,aV⟩,bl _ _ (aX (by dsimp [Q,chainQuiver,vs,bd]))⟩
 have ns:∀ b:{a//Q.src a=vs},b=ab∨b=ar:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | bridge=>exact Or.inl rfl
  | rightStep j=>
   dsimp [Q,chainQuiver,vs,bd]at hv
   exact Or.inr (aK (ac dh (aX (show j.1=0 by omega))))
  | _=>dsimp [Q,chainQuiver,vs,bd]at hv;omega
 exact fO k C ⟨0⟩ vs rfl ab (fun b=>by rcases ns b with rfl|rfl<;>(intro hc;cases hc))
  (fun b hb=>by
   rcases ns b with rfl|rfl
   · exact absurd rfl hb
   · exact⟨⟨1⟩,(fun hc=>by cases hc),rfl,fun b' hb'=>
      (ns b').resolve_left fun h=>by rw[h]at hb';cases hb'⟩)
  (fun⟨⟨n,hn⟩⟩ hy=>by
   match n,hn with
   | 0,_=>exact absurd rfl hy
   | 1,_=>exact⟨ar,(fun hc=>by cases ac Subtype.val hc),rfl⟩
   | _+2,_=>omega)
  (dT k Q (Q.tgt ab.1) fun a ha=>by
   have hv:=ac (fun v:aN aa ad=>v.down.1) ha
   cases a<;>dsimp [Q,chainQuiver,ab,bd]at hv<;>omega)
private def cu (aa ad ak al : ℕ) (aQ : 2 ≤ aa) (aV : 1 ≤ ad) : bf (chainQuiver aa ad ak al) where
 ix:=ULift.{u} (Fin 4)
 fin:=inferInstance
 dec:=inferInstance
 dg x:=match x.down with
  | ⟨0,_⟩=>bd (aa-1) (by omega)
  | ⟨1,_⟩=>bd aa (by omega)
  | ⟨2,_⟩=>bd (aa+1) (by omega)
  | ⟨_+3,_⟩=>bd (aa+2) (by omega)
 sp a x:=match a,x.down with
  | .leftStep i,⟨0,_⟩=>if i.1=aa-1 then some ⟨1⟩ else none
  | .bridge,⟨2,_⟩=>some ⟨1⟩
  | .rightStep j,⟨2,_⟩=>if j.1=0 then some ⟨3⟩ else none
  | _,_=>none
 ss:=fun{a x _} h=>by
  rcases x with⟨⟨n,hn⟩⟩
  cases a with
  | leftStep i=>
   match n with
   | 0=>
    by_cases hi:i.1=aa-1
    · apply bl;apply aX;dsimp [chainQuiver,bd];omega
    · exact absurd h (by
       have h0:(if i.1=aa-1 then some (⟨1⟩:ULift.{u} (Fin 4)) else none)=none:=am hi
       exact fun hc=>by have h':=h0.symm.trans hc;cases h')
   | 1 | 2|_+3=>cases h
  | bridge=>
   match n with
   | 2=>rfl
   | 0 | 1|_+3=>cases h
  | rightStep j=>
   match n with
   | 2=>
    by_cases hj:j.1=0
    · apply bl;apply aX;dsimp [chainQuiver,bd];omega
    · exact absurd h (by
       have h0:(if j.1=0 then some (⟨3⟩:ULift.{u} (Fin 4)) else none)=none:=am hj
       exact fun hc=>by have h':=h0.symm.trans hc;cases h')
   | 0 | 1|_+3=>cases h
  | leftLoop _|rightLoop _=>
   match n with | 0 | 1 | 2|_+3=>cases h
 st:=fun{a x y} h=>by
  rcases x with⟨⟨n,hn⟩⟩
  cases a with
  | leftStep i=>
   match n with
   | 0=>
    change(if i.1=aa-1 then some ⟨1⟩ else none)=some y at h;by_cases hi:i.1=aa-1
    · rw[if_pos hi]at h;cases h
      apply bl;apply aX;dsimp [chainQuiver,bd];omega
    · rw[if_neg hi]at h;cases h
   | 1 | 2|_+3=>cases h
  | bridge=>
   match n with
   | 2=>cases h;rfl
   | 0 | 1|_+3=>cases h
  | rightStep j=>
   match n with
   | 2=>
    change(if j.1=0 then some ⟨3⟩ else none)=some y at h;by_cases hj:j.1=0
    · rw[if_pos hj]at h;cases h
      apply bl;apply aX;dsimp [chainQuiver,bd];omega
    · rw[if_neg hj]at h;cases h
   | 0 | 1|_+3=>cases h
  | leftLoop _|rightLoop _=>
   match n with | 0 | 1 | 2|_+3=>cases h
 sq:=fun{a x y} b h1=>by
  have hy:y=⟨1⟩∨y=⟨3⟩:=by
   rcases x with⟨⟨n,hn⟩⟩
   cases a with
   | leftStep i=>
    match n with
    | 0=>
     change(if i.1=aa-1 then some ⟨1⟩ else none)=some y at h1
     split_ifs at h1;cases h1;exact Or.inl rfl
    | 1 | 2|_+3=>cases h1
   | bridge=>
    match n with
    | 2=>cases h1;exact Or.inl rfl
    | 0 | 1|_+3=>cases h1
   | rightStep j=>
    match n with
    | 2=>
     change(if j.1=0 then some ⟨3⟩ else none)=some y at h1;split_ifs at h1;cases h1;exact Or.inr rfl
    | 0 | 1|_+3=>cases h1
   | leftLoop _|rightLoop _=>
    match n with | 0 | 1 | 2|_+3=>cases h1
  rcases hy with rfl|rfl<;>cases b<;>rfl
private abbrev gO (k : Type u) [aY k] {aa ad : ℕ} (ak al : ℕ)
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) : ModuleCat.{u} (ChainAlg k aa ad ak al) :=
 (cu aa ad ak al aQ aV).m k
private theorem gq (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 2 ≤ aa) (aV : 1 ≤ ad) :
 IsIndecomposable (gO k ak al aQ aV):=by
 let C:=cu.{u} aa ad ak al aQ aV
 have nQ:∀ z:C.ix,C.sp (.leftStep ⟨aa-1,by omega⟩) z=some ⟨1⟩→z=⟨0⟩:=by
  rintro⟨⟨n,hn⟩⟩ h;match n,hn with
  | 0,_=>rfl | 1,_ | 2,_ | 3,_=>cases h|_+4,_=>omega
 have qJ:∀ z:C.ix,C.sp .bridge z=some ⟨1⟩→z=⟨2⟩:=by
  rintro⟨⟨n,hn⟩⟩ h;match n,hn with
  | 2,_=>rfl | 0,_ | 1,_ | 3,_=>cases h|_+4,_=>omega
 have qe:∀ z:C.ix,C.sp (.rightStep ⟨0,aV⟩) z=some ⟨3⟩→z=⟨2⟩:=by
  rintro⟨⟨n,hn⟩⟩ h;match n,hn with
  | 2,_=>rfl | 0,_ | 1,_ | 3,_=>cases h|_+4,_=>omega
 refine go k C ⟨0⟩ ⟨2⟩ ⟨1⟩ (.leftStep ⟨aa-1,by omega⟩) .bridge
  (fun⟨⟨n,hn⟩⟩ hd=>by
   have hv:=ac (fun v:aN aa ad=>v.down.1) hd;match n,hn with
   | 0,_=>exact Or.inl rfl
   | 1,_ | 2,_ | 3,_=>dsimp [C,cu,bd]at hv;omega
   | _+4,_=>omega)
  (fun⟨⟨n,hn⟩⟩ hd=>by
   have hv:=ac (fun v:aN aa ad=>v.down.1) hd;match n,hn with
   | 2,_=>rfl
   | 0,_ | 1,_ | 3,_=>dsimp [C,cu,bd]at hv;omega
   | _+4,_=>omega)
  (aw rfl) nQ rfl qJ (fun⟨⟨n,hn⟩⟩ h0 h2=>?_)
 match n,hn with
 | 0,_=>exact absurd rfl h0
 | 1,_=>exact Or.inl ⟨.leftStep ⟨aa-1,by omega⟩,aw rfl,nQ⟩
 | 2,_=>exact absurd rfl h2
 | 3,_=>exact Or.inr ⟨.rightStep ⟨0,aV⟩,rfl,qe⟩
 | _+4,_=>omega
private theorem iJ (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 2 ≤ aa) (aV : 1 ≤ ad) :
 projectiveDimension (gO k ak al aQ aV)=(1 : ℕ):=by
 let Q:=chainQuiver.{u} aa ad ak al;let C:=cu.{u} aa ad ak al aQ aV
 let vL:ChainVert.{u} aa ad:=bd (aa-1) (by omega)
 let vR:ChainVert.{u} aa ad:=bd (aa+1) (by omega)
 let aL:{a:ChainArr.{u} aa ad ak al//Q.src a=vL}:=⟨.leftStep ⟨aa-1,by omega⟩,rfl⟩
 let ab:{a:ChainArr.{u} aa ad ak al//Q.src a=vR}:=⟨.bridge,rfl⟩
 let ar:{a:ChainArr.{u} aa ad ak al//Q.src a=vR}:=
  ⟨.rightStep ⟨0,aV⟩,bl _ _ (aX (by dsimp [Q,chainQuiver,vR,bd]))⟩
 have lO:∀ b:{a//Q.src a=vL},b=aL:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | leftStep i=>
   dsimp [Q,chainQuiver,vL,bd]at hv
   exact aK (ac ce (aX hv))
  | _=>dsimp [Q,chainQuiver,vL,bd]at hv;omega
 have k1:∀ b:{a//Q.src a=vR},b=ab∨b=ar:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | bridge=>exact Or.inl rfl
  | rightStep j=>
   dsimp [Q,chainQuiver,vR,bd]at hv
   exact Or.inr (aK (ac dh (aX (show j.1=0 by omega))))
  | _=>dsimp [Q,chainQuiver,vR,bd]at hv;omega
 have kd:C.sp aL.1 ⟨0⟩=some ⟨1⟩:=aw rfl
 exact gM k C ⟨0⟩ ⟨2⟩ ⟨1⟩ vL vR rfl rfl aL ab
  (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h)
  kd rfl (fun b _=>lO b)
  (fun b hb=>(k1 b).resolve_right fun h=>by rw[h]at hb;cases hb)
  (fun b=>by rw[lO b,kd];exact⟨(fun h=>by cases h),fun h=>by cases h⟩)
  (fun b=>by rcases k1 b with rfl|rfl<;>exact⟨(fun h=>by cases h),fun h=>by cases h⟩)
  (fun b hb=>absurd (lO b) hb)
  (fun b hb=>by
   rcases k1 b with rfl|rfl
   · exact absurd rfl hb
   · exact⟨⟨3⟩,(fun h=>by cases h),(fun h=>by cases h),(fun h=>by cases h),
       rfl,
      (fun b' hb'=>(k1 b').resolve_left fun h=>by rw[h]at hb';cases hb'),
      (fun b' hb'=>by rw[lO b',kd]at hb';cases hb')⟩)
  (fun⟨⟨n,hn⟩⟩ h0 h2 h1=>by
   match n,hn with
   | 0,_=>exact absurd rfl h0 | 1,_=>exact absurd rfl h1 | 2,_=>exact absurd rfl h2
   | 3,_=>exact Or.inr ⟨ar,(fun h=>by cases ac Subtype.val h),rfl⟩
   | _+4,_=>omega)
  (dT k Q (Q.tgt aL.1) fun a ha=>by
   have hv:=ac (fun v:aN aa ad=>v.down.1) ha
   cases a<;>dsimp [Q,chainQuiver,aL,bd]at hv<;>omega)
private inductive a1 (aa ad : ℕ) : Type
 | proj:Fin (aa+ad+2)→a1 aa ad
 | cS:Fin (aa-1)→a1 aa ad
 | tM:a1 aa ad
 | sQ:a1 aa ad
 | aM:a1 aa ad deriving DecidableEq
private def i4 {aa ad : ℕ} (aQ : 2 ≤ aa) : a1 aa ad≃Fin (2*aa+ad+4) where
 toFun I:=match I with
  | .proj v=>⟨v.1,by omega⟩
  | .cS i=>⟨aa+ad+2+i.1,by omega⟩
  | .tM=>⟨2*aa+ad+1,by omega⟩
  | .sQ=>⟨2*aa+ad+2,by omega⟩
  | .aM=>⟨2*aa+ad+3,by omega⟩
 invFun n:=if h1:n.1<aa+ad+2 then .proj ⟨n.1,h1⟩
  else if h2:n.1<2*aa+ad+1 then .cS ⟨n.1-(aa+ad+2),by omega⟩
  else if n.1=2*aa+ad+1 then .tM
  else if n.1=2*aa+ad+2 then .sQ
  else .aM
 left_inv I:=by
  cases I with
  | proj v=>dsimp;rw[dif_pos v.2]
  | cS i=>
   dsimp;rw[dif_neg (by omega),dif_pos (by omega)]
   exact ac a1.cS (aX (by dsimp;omega))
  | tM=>dsimp;rw[dif_neg (by omega),dif_neg (by omega),if_pos rfl]
  | sQ=>
   dsimp;rw[dif_neg (by omega),dif_neg (by omega),if_neg (by omega),if_pos rfl]
  | aM=>
   dsimp;rw[dif_neg (by omega),dif_neg (by omega),if_neg (by omega),if_neg (by omega)]
 right_inv n:=by
  apply aX;dsimp;by_cases h1:n.1<aa+ad+2
  · rw[dif_pos h1]
  · rw[dif_neg h1];by_cases h2:n.1<2*aa+ad+1
    · rw[dif_pos h2];dsimp;omega
    · rw[dif_neg h2];by_cases h3:n.1=2*aa+ad+1
      · rw[if_pos h3];dsimp;omega
      · rw[if_neg h3];by_cases h4:n.1=2*aa+ad+2
        · rw[if_pos h4];dsimp;omega
        · rw[if_neg h4];dsimp;omega
private instance jR (aa ad : ℕ) : a5 (a1 aa ad) :=
 Fintype.ofEquiv (Fin (aa+ad+2)⊕Fin (aa-1)⊕Fin 3)
  {toFun:=fun x=>match x with
    | Sum.inl v=>.proj v
    | Sum.inr (Sum.inl i)=>.cS i
    | Sum.inr (Sum.inr ⟨0,_⟩)=>.tM
    | Sum.inr (Sum.inr ⟨1,_⟩)=>.sQ
    | Sum.inr (Sum.inr ⟨_+2,_⟩)=>.aM
   invFun:=fun I=>match I with
    | .proj v=>ai v
    | .cS i=>aj (ai i)
    | .tM=>aj (aj 0)
    | .sQ=>aj (aj 1)
    | .aM=>aj (aj 2)
   left_inv:=fun x=>by
    rcases x with v|(i|⟨n,hn⟩)
    · rfl
    · rfl
    · match n with | 0=>rfl | 1=>rfl|m+2=>(have:m=0:=by omega);subst m;rfl
   right_inv:=fun I=>by cases I<;>rfl}
private def bv {aa ad : ℕ} (ak al : ℕ) (aQ : 2 ≤ aa) (aV : 1 ≤ ad) :
 a1 aa ad→bf (chainQuiver aa ad ak al)
 | .proj v=>ao (chainQuiver aa ad ak al) ⟨v⟩
 | .cS i=>bN (chainQuiver aa ad ak al) (bd (i.1+1) (by omega))
 | .tM=>bX aa ad ak al
 | .sQ=>cw aa ad ak al
 | .aM=>cu aa ad ak al aQ aV
private abbrev aR (k : Type u) [aY k] {aa ad : ℕ} (ak al : ℕ)
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (I : a1 aa ad) : ModuleCat.{u} (ChainAlg k aa ad ak al) :=
 (bv ak al aQ aV I).m k
private theorem de (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (I : a1 aa ad) : IsIndecomposable (aR k ak al aQ aV I):=by
 cases I with
 | proj v=>exact b8 k (chainQuiver aa ad ak al) ⟨v⟩
 | cS i=>
  exact eG k (chainQuiver aa ad ak al) (bd (i.1+1) (by omega))
 | tM=>exact cx k aa ad ak al
 | sQ=>exact ey k aV
 | aM=>exact gq k aQ aV
private theorem fv (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) :
 projectiveDimension (aR k ak al aQ aV .tM)=(aa : ℕ) ∧(∀ I:a1 aa ad,I ≠ .tM →
 projectiveDimension (aR k ak al aQ aV I)≤((aa-1 : ℕ):dF ℕ∞)) ∧
 (∀ I:a1 aa ad,projectiveDimension (aR k ak al aQ aV I) ≠ ⊤):=by
 have gW:projectiveDimension (aR k ak al aQ aV .tM)=(aa : ℕ):=dN k (by omega) b3 b2
 have gA:∀ I:a1 aa ad,I≠.tM →projectiveDimension (aR k ak al aQ aV I)≤((aa-1 : ℕ):dF ℕ∞):=by
  intro I hI
  cases I with
  | proj v=>
   have _:c4 (aC k (chainQuiver aa ad ak al) ⟨v⟩):=
    @ModuleCat.projective_of_categoryTheory_projective _ _ _ (b7 k (chainQuiver aa ad ak al) ⟨v⟩)
   have h0:projectiveDimension (aC k (chainQuiver aa ad ak al) ⟨v⟩)=(0 : ℕ):=by
    rw[Nat.cast_zero,projectiveDimension_eq_zero_iff]
    exact⟨inferInstance,(b8 k (chainQuiver aa ad ak al) ⟨v⟩).1⟩
   change projectiveDimension (aC k (chainQuiver aa ad ak al) ⟨v⟩)≤_
   rw[h0];exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.zero_le _))
  | cS i=>
   obtain⟨gz,_⟩:=d8 (ad:=ad) k (by omega:1≤aa) b3 b2
   have pQ:=i.2;have hr:aa-(i.1+1)<aa:=by omega
   have hv:bd (aa-(aa-(i.1+1))) (by omega) =
     (bd (i.1+1) (by omega):aN aa ad):=by
    apply bl;apply aX;dsimp [bd];omega
   have kn:=gz (aa-(i.1+1)) hr;rw[hv]at kn
   change projectiveDimension (a4 k _ (bd (i.1+1) (by omega)))≤_
   rw[kn];have s4:aa-(i.1+1)≤aa-1:=by omega
   exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr s4)
  | tM=>exact absurd rfl hI
  | sQ=>
   change projectiveDimension (gu k aa ad ak al)≤_;rw[eJ k (by omega) aV]
   have s4:1≤aa-1:=by omega
   exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr s4)
  | aM=>
   change projectiveDimension (gO k ak al aQ aV)≤_;rw[iJ k aQ aV];have s4:1≤aa-1:=by omega
   exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr s4)
 refine⟨gW,gA,fun I=>?_⟩
 by_cases hI:I=.tM
 · rw[hI,gW];exact fun hc=>ENat.natCast_ne_top aa (WithBot.coe_inj.mp hc)
 · intro ht;have h:=gA I hI;rw[ht]at h
   exact ENat.natCast_ne_top (aa-1) (WithBot.coe_inj.mp (top_unique h))
private noncomputable def aP (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) {α : Type u} (x : C.ix) : (α →₀C.m k)→ₗ[k](α →₀k) where
 toFun f:=f.mapRange (fun g=>g x) rfl
 map_add' _ _:=bh fun _=>rfl
 map_smul' _ _:=bh fun _=>rfl
private noncomputable def cO (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) {β : Type u} (h : C.ix → (β →₀ k)) : β →₀C.m k:=by
 classical
 let _:=C.fin;exact ∑ x:C.ix,(h x).mapRange (fun c=>(Pi.single x c:C.ix→k)) (Pi.single_zero x)
private theorem cB (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) {β : Type u}
 (h : C.ix → (β →₀ k)) (b : β) (y : C.ix) : cO k C h b y=h y b:=by
 classical
 let _:=C.fin;let _:=C.dec
 unfold cO
 rw[Finsupp.finsetSum_apply];refine(Finset.sum_apply y c3 _).trans ?_
 rw[Finset.sum_eq_single y]
 · exact Pi.single_eq_same (M:=fun _:C.ix=>k) y (h y b)
 · intro x _ hxy;exact Pi.single_eq_of_ne (M:=fun _:C.ix=>k) hxy.symm (h x b)
 · intro hy;exact absurd (aI y) hy
private noncomputable def aB (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) {α β : Type u} (φ : (α →₀ k) →ₗ[k] (β →₀ k)) :
 (α →₀C.m k)→ₗ[ae k Q](β →₀C.m k) where
 toFun f:=cO k C (fun x=>φ (aP k C x f))
 map_add' fs fr:=bh fun b=>ay fun y=>by
  change cO k C _ b y =cO k C _ b y+cO k C _ b y;rw[cB,cB,cB,map_add,map_add];rfl
 map_smul' r f:=bh fun b=>ay fun y=>by
  let _:=C.fin;let _:=C.dec;change cO k C _ b y=(r•cO k C _ b) y;rw[cB]
  have m9:aP k C y (r•f) =r.vert (C.dg y)•aP k C y f +∑ a:E,∑ x:C.ix,
      if C.sp a x=some y then r.arr a•aP k C x f else 0:=by
   ext i;change(r•f i) y=r.vert (C.dg y)*f i y+_
   change r.vert (C.dg y)*f i y+_=r.vert (C.dg y)*f i y+_;congr 1;rw[Finsupp.finsetSum_apply]
   refine aJ rfl fun a _=>?_
   rw[Finsupp.finsetSum_apply];refine aJ rfl fun x _=>?_
   split_ifs<;>rfl
  rw[m9,map_add,map_smul,map_sum]
  change r.vert (C.dg y) * φ (aP k C y f) b+_ =r.vert (C.dg y)*cO k C _ b y+_;rw[cB];congr 1
  rw[Finsupp.finsetSum_apply];refine aJ rfl fun a _=>?_
  rw[map_sum,Finsupp.finsetSum_apply];refine aJ rfl fun x _=>?_
  split_ifs
  · rw[map_smul,cB];rfl
  · rw[map_zero];rfl
private theorem bn (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) {α β : Type u}
 (φ : (α →₀ k) →ₗ[k] (β →₀ k)) (f : α →₀ C.m k) (b : β) (y : C.ix) :
 aB k C φ f b y = φ (aP k C y f) b :=
 cB k C _ b y
private theorem fu (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) {α β : Type u}
 (φ : (α →₀ k) →ₗ[k] (β →₀ k)) (f : α →₀ C.m k) (y : C.ix) :
 aP k C y (aB k C φ f) = φ (aP k C y f) :=
 bh fun b=>bn k C φ f b y
private theorem i9 (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) {α β : Type u}
 {φ : (α →₀ k) →ₗ[k] (β →₀ k)} (hφ : bm φ) : Function.Surjective (aB k C φ):=by
 intro g;let oz:C.ix→(α →₀k):=fun x=>bj (hφ (aP k C x g))
 have pm:∀ x,φ (oz x)=aP k C x g:=fun x=>a6 (hφ (aP k C x g))
 refine⟨cO k C oz,bh fun b=>ay fun y=>?_⟩
 rw[bn];have hc:aP k C y (cO k C oz)=oz y:=bh fun a=>cB k C oz a y;rw[hc,pm y];rfl
private noncomputable def bB {R : Type u} [Ring R] {M N : Type u}
 [aD M] [Module R M] [aD N] [Module R N]
 (α : Type u) (ψ : M →ₗ[R] N) : (α →₀ M) →ₗ[R] (α →₀ N) where
 toFun f:=f.mapRange ψ ψ.map_zero
 map_add' fs fr:=bh fun i=>ψ.map_add (fs i) (fr i)
 map_smul' r f:=bh fun i=>ψ.map_smul r (f i)
private theorem dc {R : Type u} [Ring R] {M N : Type u} [aD M] [Module R M] [aD N] [Module R N]
 (α : Type u) {ψ : M →ₗ[R] N} (hψ : bm ψ) : Function.Surjective (bB α ψ):=by
 classical
 intro g;refine Finsupp.induction g ⟨0,by ext;exact ψ.map_zero⟩ ?_
 intro i n g' _ _ ⟨f',hf'⟩;rcases hψ n with⟨m,rfl⟩
 refine⟨Finsupp.single i m+f',?_⟩
 rw[map_add,hf'];refine ac (· + g') (bh fun j=>?_)
 change ψ (Finsupp.single i m j)=Finsupp.single i (ψ m) j;by_cases jD:j=i
 · subst jD;rw[Finsupp.single_eq_same,Finsupp.single_eq_same]
 · rw[Finsupp.single_eq_of_ne jD,Finsupp.single_eq_of_ne jD,ψ.map_zero]
private noncomputable def bO (k : Type u) [aY k] {V E : Type u}
 [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E} (ι : V → Type u) (v : V) (a : {a : E // Q.src a = v}) :
 (ι v→₀k)→ₗ[k]aU k Q (∀ w:V,ι w→₀aC k Q w) where
 toFun c:=⟨Pi.single v (c.mapRange (fun s=>(Pi.single (aj a) s:(ao Q v).ix→k)) (Pi.single_zero _))⟩
 map_add' fS fQ:=aU.ext (ay fun w=>by
  let jx:k→(ao Q v).ix→k:=fun s=>Pi.single (aj a) s
  have gB:∀ i x,jx (fS i+fQ i) x=jx (fS i) x+jx (fQ i) x:=fun i x=>by
   let _:=(ao Q v).dec;by_cases hx:x=aj a
   · subst hx
     exact(Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (aj a) _).trans (a7 (· + ·)
       (Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (aj a) (fS i))
       (Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (aj a) (fQ i))).symm
   · exact(Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx _).trans ((a7 (· + ·)
       (Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx (fS i))
       (Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx (fQ i))).trans
       (a3 0)).symm
  have k0:jx 0=0:=Pi.single_zero (M:=fun _:(ao Q v).ix=>k) (aj a)
  have p7:(fS+fQ).mapRange jx k0=fS.mapRange jx k0+fQ.mapRange jx k0:=bh fun i=>ay fun x=>gB i x
  change Pi.single (M:=fun w=>ι w→₀aC k Q w) v ((fS+fQ).mapRange jx k0) w =
   Pi.single (M:=fun w=>ι w→₀aC k Q w) v (fS.mapRange jx k0) w +
    Pi.single (M:=fun w=>ι w→₀aC k Q w) v (fQ.mapRange jx k0) w
  rw[p7];by_cases hw:w=v
  · subst hw;rw[Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_same]
  · rw[Pi.single_eq_of_ne hw,Pi.single_eq_of_ne hw,Pi.single_eq_of_ne hw,add_zero])
 map_smul' s c:=aU.ext (ay fun w=>by
  let jx:k→(ao Q v).ix→k:=fun t=>Pi.single (aj a) t
  have k0:jx 0=0:=Pi.single_zero (M:=fun _:(ao Q v).ix=>k) (aj a)
  have iE:(s•c).mapRange jx k0 =algebraMap k (ae k Q) s•c.mapRange jx k0:=bh fun i=>ay fun x=>by
    let _:=(ao Q v).dec
    have hR:(aF k (ae k Q) s•(c.mapRange jx k0 i)) x =s*jx (c i) x:=aS (b4 (ae k Q) s (jx (c i))) x
    refine(?_:jx (s*c i) x=s*jx (c i) x).trans hR.symm
    by_cases hx:x=aj a
    · subst hx
      exact(Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (aj a) _).trans
       (ac (s * ·) (Pi.single_eq_same (M:=fun _:(ao Q v).ix=>k) (aj a) (c i))).symm
    · exact(Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx _).trans
       ((ac (s * ·) (Pi.single_eq_of_ne (M:=fun _:(ao Q v).ix=>k) hx (c i))).trans (a2 s)).symm
  change Pi.single (M:=fun w=>ι w→₀aC k Q w) v ((s•c).mapRange jx k0) w =aF k (ae k Q) s •
    (Pi.single (M:=fun w=>ι w→₀aC k Q w) v (c.mapRange jx k0) w)
  rw[iE];by_cases hw:w=v
  · subst hw;rw[Pi.single_eq_same,Pi.single_eq_same]
  · rw[Pi.single_eq_of_ne hw,Pi.single_eq_of_ne hw,smul_zero])
private theorem gk {k : Type u} [aY k] {V E : Type u} [a5 V] {pc qN : aH V} [a5 E] [aH E]
 {Q : aA V E} (ι : V → Type u) (v : V) (a : {a // Q.src a = v}) (f : ι v →₀ aC k Q v)
 (gW : ∀ i, f i (ai af) = 0) (mW : ∀ i (b : {a // Q.src a = v}), b ≠ a → f i (aj b) = 0) :
 @Pi.single V (fun w => ι w→₀aC k Q w) _ pc v f =(let _:=qN;bO k (Q:=Q) ι v a
 (aP k (ao Q v) (aj a) f)).val:=by
 cases br pc qN
 let _:aH V:=pc;refine ay fun w=>?_
 by_cases hw:w=v
 · subst hw;let _:=(ao Q w).dec;simp only[bO,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_eq_same]
   refine bh fun i=>ay fun x=>?_
   rw[Finsupp.mapRange_apply];change f i x=Pi.single (M:=fun _:(ao Q w).ix=>k) (aj a) (f i (aj a)) x
   cases x with
   | inl u=>
    cases u;rw[gW i];have hne:(ai af:(ao Q w).ix)≠aj a:=fun hc=>nomatch hc
    exact(Pi.single_eq_of_ne (M:=fun _:(ao Q w).ix=>k) hne (f i (aj a))).symm
   | inr b=>
    by_cases jN:b=a
    · subst jN;exact(Pi.single_eq_same (M:=fun _:(ao Q w).ix=>k) (aj b) (f i (aj b))).symm
    · rw[mW i b jN];have hne:(aj b:(ao Q w).ix)≠aj a:=fun hc=>jN (ct hc)
      exact(Pi.single_eq_of_ne (M:=fun _:(ao Q w).ix=>k) hne (f i (aj a))).symm
 · simp [bO,Pi.single_eq_of_ne hw]
private theorem dQ {k : Type u} [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E} {C : bf Q}
 {α β : Type u} {M : ModuleCat.{u} (ae k Q)} (q : C.m k →ₗ[ae k Q] M)
 (φ : (α →₀ k) →ₗ[k] (β →₀ k)) (f : α →₀ C.m k) (h : bB β q (aB k C φ f) = 0)
 (x : C.ix) (hq : ∀ m, q m = 0 → m x = 0) : φ (aP k C x f)=0 :=
 bh fun b=>(bn k C φ f b x).symm.trans (hq _ (Finsupp.ext_iff.mp h b))
private theorem d7 {k : Type u} [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E} {C : bf Q}
 {α β : Type u} (φ : (α →₀ k) →ₗ[k] (β →₀ k)) (f : α →₀ C.m k) (h : aB k C φ f = 0) (x : C.ix) :
 φ (aP k C x f)=0 :=
 bh fun b=>(bn k C φ f b x).symm.trans (aS (Finsupp.ext_iff.mp h b) x)
private theorem fj {k : Type u} [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E} {C C' : bf Q}
 {α β : Type u} (q : C.m k →ₗ[ae k Q] C'.m k) (φ : (α →₀ k) →ₗ[k] (β →₀ k)) (f : α →₀ C.m k)
 (h : ∀ (b : β) (y : C'.ix), (∀ x, (aB k C φ f b) x = (φ (aP k C x f)) b) →
 q (aB k C φ f b) y = 0) : bB β q (aB k C φ f)=0 :=
 bh fun b=>ay fun y=>h b y (bn k C φ f b)
private theorem fW {k : Type u} [aY k] {V E : Type u}
 [Finite V] [a5 E] {Q : aA V E} {db dy C' : bf Q} {td tf γ : Type u} (ak : db.m k →ₗ[ae k Q] C'.m k)
 (al : dy.m k →ₗ[ae k Q] C'.m k) (s9 : (td →₀ k) →ₗ[k] (γ →₀ k)) (tb : (tf →₀ k) →ₗ[k] (γ →₀ k))
 (fs : td →₀ db.m k) (fr : tf →₀ dy.m k) (h : ∀ (c : γ) (y : C'.ix),
 (∀ x, (aB k db s9 fs c) x = (s9 (aP k db x fs)) c) →
 (∀ x, (aB k dy tb fr c) x = (tb (aP k dy x fr)) c) →
 ak (aB k db s9 fs c) y - al (aB k dy tb fr c) y = 0) : bB γ ak (aB k db s9 fs) -
 bB γ al (aB k dy tb fr)=0 :=
 bh fun c=>ay fun y=>h c y (bn k db s9 fs c) (bn k dy tb fr c)
private theorem gp {k : Type u} [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E} {db dy : bf Q}
 {td tf γ : Type u} {M : ModuleCat.{u} (ae k Q)} (ak : db.m k →ₗ[ae k Q] M)
 (al : dy.m k →ₗ[ae k Q] M) (s9 : (td →₀ k) →ₗ[k] (γ →₀ k)) (tb : (tf →₀ k) →ₗ[k] (γ →₀ k))
 (fs : td →₀ db.m k) (fr : tf →₀ dy.m k) (h : bB γ ak (aB k db s9 fs) -
 bB γ al (aB k dy tb fr) = 0) : (∀(im:db.ix),(∀ fM fJ,ak fM-al fJ=0→fM im=0) →
 s9 (aP k db im fs)=0) ∧(∀(il:dy.ix),(∀ fM fJ,ak fM-al fJ=0→fJ il=0) →tb (aP k dy il fr)=0) ∧
 (∀(im:db.ix) (il:dy.ix),(∀ fM fJ,ak fM-al fJ=0→fM im=fJ il) →
 s9 (aP k db im fs)=tb (aP k dy il fr)):=by
 have hc:∀ c,ak (aB k db s9 fs c)-al (aB k dy tb fr c)=0:=fun c=>Finsupp.ext_iff.mp h c
 exact⟨fun im hx=>bh fun c=>(bn k db s9 fs c im).symm.trans (hx _ _ (hc c)),fun il hx=>bh fun c=>
   (bn k dy tb fr c il).symm.trans (hx _ _ (hc c)),
  fun im il hx=>bh fun c=>(bn k db s9 fs c im).symm.trans
    ((hx _ _ (hc c)).trans (bn k dy tb fr c il))⟩
private theorem gb (k : Type u) [aY k] {V E : Type u} [Finite V] [a5 E] {Q : aA V E} (C : bf Q)
 {ι α β : Type u} (e : ((α →₀ k) × (β →₀ k)) ≃ₗ[k] (ι →₀ k)) (fa : α →₀ C.m k) (fb : β →₀ C.m k) :
 ∃ p : ι →₀C.m k,aB k C ((bZ k _ _).comp e.symm.toLinearMap) p=fa ∧
 aB k C ((bF k _ _).comp e.symm.toLinearMap) p=fb:=by
 have hc:∀{X Y Z:Type u} (ψ : (Y→₀k)→ₗ[k](Z→₀k)) (φ : (X→₀k)→ₗ[k](Y→₀k)) (f:X→₀C.m k),
   aB k C ψ (aB k C φ f)=aB k C (ψ.comp φ) f:=
  fun ψ φ f=>bh fun _=>ay fun _=>by rw[bn,fu,bn];rfl
 have h0:∀{X Y:Type u} (θ : (X→₀k)→ₗ[k](Y→₀k)),(∀ z,θ z=0) →∀ f:X→₀C.m k,aB k C θ f=0:=fun θ h f=>
  (ac (fun t=>aB k C t f) (cg h)).trans (bh fun _=>ay fun _=>bn k C 0 f _ _)
 have h1:∀{X:Type u} (θ : (X→₀k)→ₗ[k](X→₀k)),(∀ z,θ z=z) →∀ f:X→₀C.m k,aB k C θ f=f:=fun θ h f=>
  (ac (fun t=>aB k C t f) (cg h)).trans (bh fun _=>ay fun _=>bn k C dr f _ _)
 refine⟨aB k C (e.toLinearMap.comp (LinearMap.inl k _ _)) fa +
   aB k C (e.toLinearMap.comp (LinearMap.inr k _ _)) fb,?_,?_⟩
 · rw[map_add,hc,hc,h1 _ fun z=>by simp,h0 _ fun z=>by simp,add_zero]
 · rw[map_add,hc,hc,h0 _ fun z=>by simp,h1 _ fun z=>by simp,zero_add]
private theorem gc (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E}
 (C : bf Q) {α A1 A2 A3 : Type u} (e : ((A1 →₀ k) × (A2 →₀ k) × (A3 →₀ k)) ≃ₗ[k] (α →₀ k))
 (f1 : A1 →₀ C.m k) (f2 : A2 →₀ C.m k) (f3 : A3 →₀ C.m k) : ∃ pw : α →₀C.m k,
 aB k C ((bZ k _ _).comp e.symm.toLinearMap) pw=f1 ∧aB k C
 ((bZ k _ _).comp ((bF k _ _).comp e.symm.toLinearMap)) pw=f2 ∧aB k C
 ((bF k _ _).comp ((bF k _ _).comp e.symm.toLinearMap)) pw=f3:=by
 have hc:∀{β γ δ : Type u} (ψ : (γ →₀k)→ₗ[k](δ →₀k)) (φ : (β →₀k)→ₗ[k](γ →₀k)) (f : β →₀C.m k),
   aB k C ψ (aB k C φ f)=aB k C (ψ.comp φ) f:=
  fun ψ φ f=>bh fun d=>ay fun y=>by rw[bn,fu,bn];rfl
 have h0:∀{β γ : Type u} (θ : (β →₀k)→ₗ[k](γ →₀k)),(∀ z,θ z=0) →
   ∀ f : β →₀C.m k,aB k C θ f=0:=fun θ hθ f=>
  (ac (fun t=>aB k C t f) (cg hθ)).trans (bh fun _=>ay fun _=>bn k C 0 f _ _)
 have h1:∀{β : Type u} (θ : (β →₀k)→ₗ[k](β →₀k)),(∀ z,θ z=z) →
   ∀ f : β →₀C.m k,aB k C θ f=f:=fun θ hθ f=>
  (ac (fun t=>aB k C t f) (cg hθ)).trans (bh fun _=>ay fun _=>bn k C dr f _ _)
 refine⟨aB k C (e.toLinearMap.comp (LinearMap.inl k _ _)) f1 +aB k C
   (e.toLinearMap.comp ((LinearMap.inr k _ _).comp (LinearMap.inl k _ _))) f2 +
  aB k C (e.toLinearMap.comp ((LinearMap.inr k _ _).comp (LinearMap.inr k _ _))) f3,?_,?_,?_⟩
 · rw[bS,bS,hc,hc,hc,h1 _ fun z=>ac dt (e.symm_apply_apply (z,0)),
    h0 _ fun z=>ac dt (e.symm_apply_apply (0,z,0)),
    h0 _ fun z=>ac dt (e.symm_apply_apply (0,0,z)),a3,a3]
 · rw[bS,bS,hc,hc,hc,h0 _ fun z=>ac (fun q=>q.2.1) (e.symm_apply_apply (z,0)),
    h1 _ fun z=>ac (fun q=>q.2.1) (e.symm_apply_apply (0,z,0)),
    h0 _ fun z=>ac (fun q=>q.2.1) (e.symm_apply_apply (0,0,z)),bI,a3]
 · rw[bS,bS,hc,hc,hc,h0 _ fun z=>ac (fun q=>q.2.2) (e.symm_apply_apply (z,0)),
    h0 _ fun z=>ac (fun q=>q.2.2) (e.symm_apply_apply (0,z,0)),
    h1 _ fun z=>ac (fun q=>q.2.2) (e.symm_apply_apply (0,0,z)),a3,bI]
private theorem iw (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 2 ≤ aa) (tu : 1 ≤ ad) :
 let Q:=chainQuiver aa ad ak al;let A:=ChainAlg k aa ad ak al;let cs:aN aa ad:=bd 0 (by omega)
 let vL:aN aa ad:=bd (aa-1) (by omega);let vR:aN aa ad:=bd (aa+1) (by omega)
 let aL:{a:cP aa ad ak al//Q.src a=vL}:=⟨.leftStep ⟨aa-1,by omega⟩,rfl⟩
 let ab:{a:cP aa ad ak al//Q.src a=vR}:=⟨.bridge,rfl⟩;let iI:{a:cP aa ad ak al//Q.src a=vR}:=
   ⟨.rightStep ⟨0,by omega⟩,bl _ _ (aX (by dsimp [Q,chainQuiver,vR,bd]))⟩
  ∃(gr:aC k Q cs→ₗ[A]dC k aa ad ak al) (ew:∀ w,aC k Q w→ₗ[A]a4 k Q w)
    (gn:aC k Q vR→ₗ[A]gu k aa ad ak al)
    (qAmL:aC k Q vL→ₗ[A]gO k ak al aQ tu)
    (qAmR:aC k Q vR→ₗ[A]gO k ak al aQ tu),
    (∀ p,gr p ⟨ai af⟩=p (ai af) ∧∀ r:Fin ak,gr p ⟨aj r⟩=p (aj ⟨.leftLoop r,rfl⟩)) ∧
    bm gr ∧
    (∀ w p,ew w p af=p (ai af)) ∧
    (∀ w,bm (ew w)) ∧
    (∀ p,gn p ⟨0⟩=p (ai af)∧gn p ⟨1⟩=p (aj iI)) ∧
    bm gn ∧
    (∀ b:{a//Q.src a=vL},b=aL) ∧
    (∀ b:{a//Q.src a=vR},b=ab∨b=iI) ∧
    (∀ p,qAmL p ⟨0⟩=p (ai af)∧qAmL p ⟨1⟩=p (aj aL) ∧qAmL p ⟨2⟩=0∧qAmL p ⟨3⟩=0) ∧
    (∀ p,qAmR p ⟨0⟩=0∧qAmR p ⟨1⟩=p (aj ab) ∧qAmR p ⟨2⟩=p (ai af)∧qAmR p ⟨3⟩=p (aj iI)):=by
 intro Q A cs vL vR aL ab iI
 have hv0:∀ b:{a//Q.src a=cs},b=⟨.leftStep ⟨0,by omega⟩,rfl⟩∨∃ r:Fin ak,b=⟨.leftLoop r,rfl⟩:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | leftLoop r=>exact Or.inr ⟨r,rfl⟩
  | leftStep i=>
   dsimp [Q,chainQuiver,cs,bd]at hv
   exact Or.inl (aK (ac ce (aX hv)))
  | _=>dsimp [Q,chainQuiver,cs,bd]at hv;omega
 have lO:∀ b:{a//Q.src a=vL},b=aL:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | leftStep i=>
   dsimp [Q,chainQuiver,vL,bd]at hv
   exact aK (ac ce (aX hv))
  | _=>dsimp [Q,chainQuiver,vL,bd]at hv;omega
 have k1:∀ b:{a//Q.src a=vR},b=ab∨b=iI:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | bridge=>exact Or.inl rfl
  | rightStep j=>
   dsimp [Q,chainQuiver,vR,bd]at hv
   exact Or.inr (aK (ac dh (aX (show j.1=0 by omega))))
  | _=>dsimp [Q,chainQuiver,vR,bd]at hv;omega
 let gr:=dj k (bX.{u} aa ad ak al) ⟨ai af⟩ cs rfl;let ew:=fun w=>dj k (bN Q w) af w rfl
 let gn:=dj k (cw.{u} aa ad ak al) ⟨0⟩ vR rfl;let Cam:=cu.{u} aa ad ak al aQ tu
 let qAmL:=dj k Cam ⟨0⟩ vL rfl;let qAmR:=dj k Cam ⟨2⟩ vR rfl
 have kd:Cam.sp aL.1 ⟨0⟩=some ⟨1⟩:=aw rfl
 have jn:∀ p,gr p ⟨ai af⟩=p (ai af) ∧∀ r:Fin ak,gr p ⟨aj r⟩=p (aj ⟨.leftLoop r,rfl⟩):=fun p=>
  ⟨c5 k (bX.{u} aa ad ak al) ⟨ai af⟩ cs rfl
    (fun b=>by rcases hv0 b with rfl|⟨r,rfl⟩<;>(intro h;cases h)) p,
   fun r=>cv k (bX.{u} aa ad ak al) ⟨ai af⟩ cs rfl ⟨aj r⟩ (fun h=>by cases h) ⟨.leftLoop r,rfl⟩ rfl
    (fun b hb=>by
     rcases hv0 b with rfl|⟨r',rfl⟩
     · cases hb
     · exact aK (ac ChainArr.leftLoop (ct (cE (bg hb))))) p⟩
 have ip:∀ w p,ew w p af=p (ai af):=fun w p=>c5 k (bN Q w) af w rfl (fun _ h=>by cases h) p
 have jm:∀ p,gn p ⟨0⟩=p (ai af)∧gn p ⟨1⟩=p (aj iI):=fun p=>⟨c5 k (cw.{u} aa ad ak al) ⟨0⟩ vR rfl
    (fun b=>by rcases k1 b with rfl|rfl<;>(intro h;cases h)) p,
   cv k (cw.{u} aa ad ak al) ⟨0⟩ vR rfl ⟨1⟩ (fun h=>by cases h) iI rfl
    (fun b hb=>(k1 b).resolve_left fun h=>by rw[h]at hb;cases hb) p⟩
 refine⟨gr,ew,gn,qAmL,qAmR,jn,fun m=>⟨fun z=>match z with
   | Sum.inl PUnit.unit=>m ⟨ai af⟩
   | Sum.inr ⟨.leftLoop r,_⟩=>m ⟨aj r⟩
   | Sum.inr _=>0,ay fun⟨y⟩=>by
    rcases y with⟨⟩|r
    · exact(jn _).1
    · exact(jn _).2 r⟩,
  ip,fun w m=>⟨fun _=>m af,ay fun u=>by cases u;exact ip w _⟩,
  jm,fun m=>⟨fun z=>match z with
   | Sum.inl PUnit.unit=>m ⟨0⟩
   | Sum.inr ⟨.rightStep _,_⟩=>m ⟨1⟩
   | Sum.inr _=>0,ay fun⟨⟨n,hn⟩⟩=>by
    match n,hn with
    | 0,_=>exact(jm _).1 | 1,_=>exact(jm _).2|_+2,_=>omega⟩,
  lO,k1,
  fun p=>⟨c5 k Cam ⟨0⟩ vL rfl (fun b h=>by rw[lO b,kd]at h;cases h) p,
   cv k Cam ⟨0⟩ vL rfl ⟨1⟩ (fun h=>by cases h) aL kd (fun b _=>lO b) p,
   dB k Cam ⟨0⟩ vL rfl ⟨2⟩ (fun h=>by cases h)
    (fun b h=>by rw[lO b,kd]at h;cases h) p,
   dB k Cam ⟨0⟩ vL rfl ⟨3⟩ (fun h=>by cases h)
    (fun b h=>by rw[lO b,kd]at h;cases h) p⟩,
  fun p=>⟨dB k Cam ⟨2⟩ vR rfl ⟨0⟩ (fun h=>by cases h)
    (fun b=>by rcases k1 b with rfl|rfl<;>(intro h;cases h)) p,
   cv k Cam ⟨2⟩ vR rfl ⟨1⟩ (fun h=>by cases h) ab rfl
    (fun b hb=>(k1 b).resolve_right fun h=>by rw[h]at hb;cases hb) p,
   c5 k Cam ⟨2⟩ vR rfl (fun b=>by rcases k1 b with rfl|rfl<;>(intro h;cases h)) p,
   cv k Cam ⟨2⟩ vR rfl ⟨3⟩ (fun h=>by cases h) iI rfl
    (fun b hb=>(k1 b).resolve_left fun h=>by rw[h]at hb;cases hb) p⟩⟩
private theorem eC (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] [a5 E] [aH E] {Q : aA V E}
 (ι : V → Type u) (cs w : V) (cy : {a : E // Q.src a = cs}) (hw : Q.tgt cy.1 = w)
 (qE : cs ≠ w) (kW : ∀ b : {a : E // Q.src a = cs}, Q.tgt b.1 = w → b = cy)
 (mW : ∀ (v : V), v ≠ cs → ∀ b : {a : E // Q.src a = v}, Q.tgt b.1 ≠ w)
 (p : ∀ v : V, ι v →₀ aC k Q v) (gW : ∀ v i, p v i (ai af) = 0) :
 (bO k ι cs cy (aP k (ao Q cs) (aj cy) (p cs))).val =aE k Q w•p:=ay fun v=>by
 by_cases hv:v=cs
 · subst v;let _:=(ao Q cs).dec;let f0:=aP k (ao Q cs) (aj cy) (p cs)
   have hl:∀ i x,((bO k ι cs cy f0).val cs) i x =
     (Pi.single (aj cy) (p cs i (aj cy)):(ao Q cs).ix→k) x:=fun i x=>by
    dsimp only[bO,LinearMap.coe_mk,AddHom.coe_mk];rw[Pi.single_eq_same];rfl
   refine bh fun i=>ay fun x=>(hl i x).trans ((?_:_=_).trans ((ao Q cs).vs k w (p cs i) x).symm)
   cases x with
   | inl u=>
    cases u
    have hne:(ai af:(ao Q cs).ix)≠aj cy:=fun hc=>by cases hc
    exact(au hne _).trans (am qE).symm
   | inr b=>
    by_cases hb:b=cy
    · subst b;exact(aG _ _).trans (aw hw).symm
    · exact(au (fun hc=>hb (ct hc)) _).trans (am fun hc=>hb (kW b hc)).symm
 · change(Pi.single cs _:∀ v,ι v→₀aC k Q v) v=aE k Q w•p v
   rw[Pi.single_eq_of_ne hv];refine(bh fun i=>ay fun x=>?_).symm
   change(aE k Q w•p v i) x=0;rw[(ao Q v).vs k w]
   cases x with
   | inl u=>cases u;rw[gW v i,ite_self]
   | inr b=>exact am (mW v hv b)
private theorem gJ (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 1 ≤ aa) (b3 : 1 ≤ ak) (b2 : 1 ≤ al)
 (ι : ChainVert.{u} aa ad → Type u) (K : cc (ChainAlg k aa ad ak al)
 (∀ v, ι v →₀ aC k (chainQuiver aa ad ak al) v))
 (lh : projectiveDimension (ap (ChainAlg k aa ad ak al) K) ≠ ⊤)
 (hE : ∀ p ∈ K, ∀ v i, p v i (ai af) = 0)
 (v : ChainVert.{u} aa ad) (hv : v.down.1 = 0 ∨ aa + 1 ≤ v.down.1)
 (p : ∀ w, ι w →₀ aC k (chainQuiver aa ad ak al) w) (hp : p ∈ K) :
 aE k (chainQuiver aa ad ak al) v•p=0:=by
 let Q:=chainQuiver.{u} aa ad ak al;let A:=ChainAlg k aa ad ak al
 have lB:∀(a:cP aa ad ak al) (x:K),aW k Q a•x=0:=fun a ⟨q,hq⟩=>aK (ay fun w=>bh fun i=>ay fun y=>
   ((ao Q w).as k a (q w i) y).trans (aq fun z _=>by
    cases z with
    | inl u=>cases u;rw[hE q hq w i,ite_self]
    | inr _=>exact am fun hc=>by cases hc))
 by_contra hne
 obtain⟨κ,⟨eK⟩⟩:=f9 k Q K lB;let xK:K:=⟨aE k Q v•p,K.smul_mem _ hp⟩
 have oD:eK.symm xK v≠0:=fun h0=>hne (ac Subtype.val (eK.symm.injective ((ay fun w=>by
   by_cases hw:w=v
   · subst w;exact h0
   · have iE:aE k Q w•xK=0:=aK (by
      change aE k Q w•(aE k Q v•p)=0;rw[← mul_smul,a9,if_neg hw,zero_smul])
     have he:=aS (eK.symm.map_smul (aE k Q w) xK) w;rw[iE,map_zero]at he
     exact bh fun i=>ay fun u=>by
      cases u
      exact(((bN Q w).vs k w (eK.symm xK w i) af).trans (aw rfl)).symm.trans
       (aS (ac (fun f : κ w→₀_=>f i) he.symm) af)).trans
   eK.symm.map_zero.symm)))
 classical
 have⟨er,_⟩:∃ i,eK.symm xK v i≠0:=Decidable.byContradiction fun j1=>oD (bh fun i=>
   Decidable.not_not.mp fun hi=>j1 ⟨i,hi⟩)
 let iS:a4 k Q v→ₗ[A]K:=eK.toLinearMap.comp ((cp A (fun w=>κ w→₀a4 k Q w) v).comp
   (Finsupp.lsingle er))
 let rS:K→ₗ[A]a4 k Q v:=(Finsupp.lapply er).comp ((bE v).comp eK.symm.toLinearMap)
 have ret:Retract (a4 k Q v) (ap A K):=cF iS rS (fun s=>by simp [iS,rS])
 exact lh (top_unique ((d8 k aQ b3 b2).2 v hv ▸ ret.projectiveDimension_le))
private theorem jd (k : Type u) [aY k] {aa ad ak al : ℕ} (aQ : 2 ≤ aa) (tu : 1 ≤ ad)
 (qAmL : ((ao (chainQuiver.{u} aa ad ak al) (bd (aa - 1) (by omega))).ix → k) →
 ((cu.{u} aa ad ak al aQ tu).ix → k))
 (qAmR : ((ao (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega))).ix → k) →
 ((cu.{u} aa ad ak al aQ tu).ix → k)) (h9 : ∀ p, qAmL p ⟨0⟩ = p (ai af) ∧
 qAmL p ⟨1⟩ = p (aj ⟨.leftStep ⟨aa - 1, by omega⟩, rfl⟩) ∧ qAmL p ⟨2⟩ = 0 ∧ qAmL p ⟨3⟩ = 0)
 (ia : ∀ p, qAmR p ⟨0⟩ = 0 ∧ qAmR p ⟨1⟩ = p (aj ⟨.bridge, rfl⟩) ∧ qAmR p ⟨2⟩ = p (ai af) ∧
 qAmR p ⟨3⟩ = p (aj ⟨.rightStep ⟨0, tu⟩, bl _ _ (aX (by dsimp [chainQuiver, bd]))⟩)) :
 ∀ m,∃ x:((ao (chainQuiver.{u} aa ad ak al) (bd (aa-1) (by omega))).ix→k) ×
 ((ao (chainQuiver.{u} aa ad ak al) (bd (aa+1) (by omega))).ix→k),qAmL x.1-qAmR x.2=m:=by
 classical
 intro m;let Q:=chainQuiver.{u} aa ad ak al;let iI:{a//Q.src a=bd (aa+1) (by omega)}:=
  ⟨.rightStep ⟨0,tu⟩,bl _ _ (aX (by dsimp [Q,chainQuiver,bd]))⟩
 let eb:(ao Q (bd (aa-1) (by omega))).ix→k:=
  fun x=>if x=ai af then m ⟨0⟩ else m ⟨1⟩
 let d5:(ao Q (bd (aa+1) (by omega))).ix→k:=fun x=>
  if x=ai af then -m ⟨2⟩ else if x=aj iI then -m ⟨3⟩ else 0
 refine⟨(eb,d5),ay fun⟨⟨n,hn⟩⟩=>?_⟩
 obtain⟨l0,l1,l2,l3⟩:=h9 eb;obtain⟨r0,r1,r2,r3⟩:=ia d5
 have jN:(aj ⟨.bridge,rfl⟩:(ao Q _).ix)≠aj iI:=fun hc=>by cases ac Subtype.val (ct hc)
 have ql:eb (aj ⟨.leftStep ⟨aa-1,by omega⟩,rfl⟩)=m ⟨1⟩:=
  am fun hc=>nomatch hc
 have pN:d5 (ai af)=-m ⟨2⟩:=aw rfl
 have pP:d5 (aj ⟨.bridge,rfl⟩)=0:=(am fun hc=>nomatch hc).trans (am jN)
 have qd:d5 (aj iI)=-m ⟨3⟩:=(am fun hc=>nomatch hc).trans (aw rfl);match n,hn with
 | 0,_=>change qAmL eb ⟨0⟩-qAmR d5 ⟨0⟩=m ⟨0⟩;rw[l0,r0,sub_zero];exact aw rfl
 | 1,_=>change qAmL eb ⟨1⟩-qAmR d5 ⟨1⟩=m ⟨1⟩;rw[l1,r1,ql,pP,sub_zero]
 | 2,_=>change qAmL eb ⟨2⟩-qAmR d5 ⟨2⟩=m ⟨2⟩;rw[l2,r2,zero_sub,pN,neg_neg]
 | 3,_=>change qAmL eb ⟨3⟩-qAmR d5 ⟨3⟩=m ⟨3⟩;rw[l3,r3,zero_sub,qd,neg_neg]
 | _+4,hn=>omega
private theorem i2 {aa ad : ℕ} (aQ : 2 ≤ aa) {α : ChainVert.{u} aa ad → Type u}
 [∀ v, AddCommMonoid (α v)] (p : ∀ v, α v)
 (lK : ∀ (v : ChainVert.{u} aa ad), v.down.1 ≠ 0 → ¬ v.down.1 < aa - 1 →
 v.down.1 ≠ aa - 1 → v.down.1 ≠ aa + 1 → p v = 0) : let cs:ChainVert.{u} aa ad:=bd 0 (by omega)
 let cN:Fin (aa-2)→ChainVert.{u} aa ad:=fun t=>bd (t.1+1) (by omega)
 let vL:ChainVert.{u} aa ad:=bd (aa-1) (by omega);let vR:ChainVert.{u} aa ad:=bd (aa+1) (by omega)
 p=Pi.single cs (p cs)+(∑ t:Fin (aa-2),Pi.single (cN t) (p (cN t))) +
 (Pi.single vL (p vL)+Pi.single vR (p vR)):=by
 intro cs cN vL vR;have gZ:∀{x y:ChainVert.{u} aa ad},x.down.1≠y.down.1→x≠y:=
  fun h hc=>h (ac (fun z:aN aa ad=>z.down.1) hc)
 refine ay fun⟨⟨n,hn⟩⟩=>?_
 simp only[Pi.add_apply,Finset.sum_apply];by_cases h0:n=0
 · subst h0
   rw[show(⟨⟨0,hn⟩⟩:aN aa ad)=cs from rfl,aG,aq (fun t _=>au (gZ (show 0≠t.1+1 by omega)) _),
    au (gZ (show 0≠aa-1 by omega)),
    au (gZ (show 0≠aa+1 by omega)),a3,a3,a3]
 · by_cases hm:n<aa-1
   · let mi:Fin (aa-2):=⟨n-1,by omega⟩
     have qM:(⟨⟨n,hn⟩⟩:aN aa ad)=cN mi:=bl _ _ (aX (show n=n-1+1 by omega))
     rw[au (gZ (show n≠0 from h0)),bI,az mi (fun t _ ht=>au
       (gZ fun hc:n=t.1+1=>ht (aX (show t.1=n-1 by omega))) _)
       (fun h=>absurd (aI _) h),
      qM,aG,
      au (gZ (show mi.1+1≠aa-1 by omega)),
      au (gZ (show mi.1+1≠aa+1 by omega)),a3,a3]
   · by_cases hL:n=aa-1
     · subst hL
       rw[show(⟨⟨aa-1,hn⟩⟩:aN aa ad)=vL from rfl,au (gZ (show aa-1≠0 by omega)),
        aq (fun t _=>Pi.single_eq_of_ne (gZ (show aa-1≠t.1+1 by have:=t.2;omega)) _),
        aG,
        au (gZ (show aa-1≠aa+1 by omega)),
        bI,bI,a3]
     · by_cases hR:n=aa+1
       · subst hR
         rw[show(⟨⟨aa+1,hn⟩⟩:aN aa ad)=vR from rfl,au (gZ (show aa+1≠0 by omega)),
          aq (fun t _=>Pi.single_eq_of_ne (gZ (show aa+1≠t.1+1 by have:=t.2;omega)) _),
          au (gZ (show aa+1≠aa-1 by omega)),
          aG,bI,bI,bI]
       · rw[lK ⟨⟨n,hn⟩⟩ h0 hm hL hR,au (gZ (show n≠0 from h0)),aq (fun t _=>
           Pi.single_eq_of_ne (gZ (show n≠t.1+1 by have:=t.2;omega)) _),
          au (gZ (show n≠aa-1 from hL)),
          au (gZ (show n≠aa+1 from hR)),
          a3,a3]
private theorem gH (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (tu : 1 ≤ ad) (ι : ChainVert.{u} aa ad → Type u)
 (jf : ∀ b : {a // (chainQuiver.{u} aa ad ak al).src a = bd (aa - 1) (by omega)},
 b = ⟨.leftStep ⟨aa - 1, by omega⟩, rfl⟩)
 (iB : ∀ b : {a // (chainQuiver.{u} aa ad ak al).src a = bd (aa + 1) (by omega)},
 b = ⟨.bridge, rfl⟩ ∨ b = ⟨.rightStep ⟨0, tu⟩, bl _ _ (aX (by dsimp [chainQuiver, bd]))⟩)
 (p : ∀ v : ChainVert.{u} aa ad, ι v →₀ aC k (chainQuiver.{u} aa ad ak al) v)
 (gW : ∀ v i, p v i (ai af) = 0) : let Q:=chainQuiver.{u} aa ad ak al
 let vL:ChainVert.{u} aa ad:=bd (aa-1) (by omega);let vR:ChainVert.{u} aa ad:=bd (aa+1) (by omega)
 let aL:{a//Q.src a=vL}:=⟨.leftStep ⟨aa-1,by omega⟩,rfl⟩;let ab:{a//Q.src a=vR}:=⟨.bridge,rfl⟩
 (bO k ι vL aL (aP k (ao Q vL) (aj aL) (p vL))).val +
 (bO k ι vR ab (aP k (ao Q vR) (aj ab) (p vR))).val =aE k Q (bd aa (by omega))•p:=by
 classical
 intro Q vL vR aL ab;let wk:ChainVert.{u} aa ad:=bd aa (by omega)
 let iI:{a//Q.src a=vR}:=⟨.rightStep ⟨0,tu⟩,bl _ _ (aX (by dsimp [Q,chainQuiver,vR,bd]))⟩
 have hne_LR:vL≠vR:=fun hc=>by have:=ac (fun z:aN aa ad=>z.down.1) hc;dsimp [vL,vR,bd]at this;omega
 refine ay fun v=>?_
 change(bO k ι vL aL _).val v +(bO k ι vR ab _).val v=aE k Q wk•p v;by_cases hvL:v=vL
 · subst hvL;simp only[bO,LinearMap.coe_mk,AddHom.coe_mk,aG,au hne_LR,a3]
   refine bh fun i=>ay fun x=>?_
   let _:=(ao Q vL).dec;rw[Finsupp.mapRange_apply,Finsupp.smul_apply,(ao Q vL).vs k wk]
   cases x with
   | inl u=>
    cases u;rw[am (fun hc=>by have h1:aa-1=aa:=ac (fun z:aN aa ad=>z.down.1) hc;omega)]
    have hne:(ai af:(ao Q vL).ix)≠aj aL:=fun hc=>nomatch hc
    exact Pi.single_eq_of_ne (M:=fun _:(ao Q vL).ix=>k) hne (p vL i (aj aL))
   | inr b=>
    rw[jf b,if_pos (ULift.ext _ _ (Fin.ext (show aa-1+1=aa by omega)))]
    exact Pi.single_eq_same (M:=fun _:(ao Q vL).ix=>k) (aj aL) (p vL i (aj aL))
 · by_cases hvR:v=vR
   · subst hvR;simp only[bO,LinearMap.coe_mk,AddHom.coe_mk,aG,au hne_LR.symm,bI]
     let _:=(ao Q vR).dec;refine bh fun i=>ay fun x=>?_
     rw[Finsupp.mapRange_apply,Finsupp.smul_apply,(ao Q vR).vs k wk]
     cases x with
     | inl u=>
      cases u;rw[am (fun hc=>by have h1:aa+1=aa:=ac (fun z:aN aa ad=>z.down.1) hc;omega)]
      have hne:(ai af:(ao Q vR).ix)≠aj ab:=fun hc=>nomatch hc
      exact Pi.single_eq_of_ne (M:=fun _:(ao Q vR).ix=>k) hne (p vR i (aj ab))
     | inr b=>
      rcases iB b with hb|hb
      · rw[hb]
        exact(Pi.single_eq_same (M:=fun _:(ao Q vR).ix=>k)
         (aj ab) (p vR i (aj ab))).trans (aw (rfl:wk=wk)).symm
      · rw[hb,am (fun hc=>by
         have h1:aa+0+2=aa:=ac (fun z:aN aa ad=>z.down.1) hc;omega)]
        have hne:(aj iI:(ao Q vR).ix)≠aj ab:=fun hc=>by cases ac Subtype.val (ct hc)
        exact Pi.single_eq_of_ne (M:=fun _:(ao Q vR).ix=>k) hne (p vR i (aj ab))
   · simp only[bO,LinearMap.coe_mk,AddHom.coe_mk,au hvL,au hvR,a3]
     refine(bh fun i=>ay fun x=>?_).symm
     rw[Finsupp.smul_apply,(ao Q v).vs k wk]
     cases x with
     | inl u=>cases u;rw[gW v i];split_ifs<;>rfl
     | inr b=>
      refine am fun hc=>?_
      have ht:=ac (fun z:aN aa ad=>z.down.1) hc;rcases b with⟨b,hb⟩
      cases b with
      | leftStep j=>
       change j.1+1=aa at ht;exact hvL (hb.symm.trans (bl _ _ (aX (show j.1=aa-1 by omega))))
      | bridge=>exact hvR hb.symm
      | leftLoop _=>change 0=aa at ht;omega
      | rightStep j=>change aa+j.1+2=aa at ht;omega
      | rightLoop _=>change aa+ad+1=aa at ht;omega
private abbrev eY {aa ad : ℕ} (s1 sP αL βL αR βR sZ : Type u)
 (αMid βMid : Fin (aa - 2) → Type u) (ι : ChainVert.{u} aa ad → Type u) : a1 aa ad→Type u :=
 fun I=>match I with
 | .proj v=>
  if v.1=0 then sP
  else if hm:v.1<aa-1 then if h2:aa=2 then sP else βMid ⟨v.1-1,by omega⟩
  else if v.1=aa-1 then βL
  else if v.1=aa+1 then βR
  else ι ⟨v⟩
 | .cS i=>
  if hm:i.1<aa-2 then αMid ⟨i.1,hm⟩ else αL
 | .tM=>s1
 | .sQ=>αR
 | .aM=>sZ
private noncomputable def eW (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (tu : 1 ≤ ad) (ι : ChainVert.{u} aa ad → Type u)
 {s1 sP αL βL αR βR sZ : Type u} {αMid βMid : Fin (aa - 2) → Type u}
 (dK : ((s1 →₀ k) × (sP →₀ k)) ≃ₗ[k] (ι (bd 0 (by omega)) →₀ k)) (fF : ∀ t : Fin (aa - 2),
 ((αMid t →₀ k) × (βMid t →₀ k)) ≃ₗ[k] (ι (bd (t.1 + 1) (by omega)) →₀ k))
 (eL : ((αL →₀ k) × (sZ →₀ k) × (βL →₀ k)) ≃ₗ[k] (ι (bd (aa - 1) (by omega)) →₀ k))
 (eR : ((αR →₀ k) × (sZ →₀ k) × (βR →₀ k)) ≃ₗ[k] (ι (bd (aa + 1) (by omega)) →₀ k))
 (gr : (aC k (chainQuiver.{u} aa ad ak al) (bd 0 (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((bX.{u} aa ad ak al).m k : Type u))
 (ew : ∀ w, (aC k (chainQuiver.{u} aa ad ak al) w : Type u) →ₗ[ChainAlg k aa ad ak al]
 (a4 k (chainQuiver.{u} aa ad ak al) w : Type u))
 (gn : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cw.{u} aa ad ak al).m k : Type u))
 (qAmL : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa - 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u))
 (qAmR : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u)) : ∀ I:a1 aa ad,
 (∀ v:ChainVert.{u} aa ad,ι v→₀aC k (chainQuiver.{u} aa ad ak al) v)→ₗ[ChainAlg k aa ad ak al]
 (eY s1 sP αL βL αR βR sZ αMid βMid ι I→₀aR k ak al aQ tu I) :=
 let Q:=chainQuiver.{u} aa ad ak al;let A:=ChainAlg k aa ad ak al
 let P:=∀ v:ChainVert.{u} aa ad,ι v→₀aC k Q v;let cs:ChainVert.{u} aa ad:=bd 0 (by omega)
 let cN:Fin (aa-2)→ChainVert.{u} aa ad:=fun t=>bd (t.1+1) (by omega)
 let vL:ChainVert.{u} aa ad:=bd (aa-1) (by omega)
 let vR:ChainVert.{u} aa ad:=bd (aa+1) (by omega)
 let γ:=eY s1 sP αL βL αR βR sZ αMid βMid ι
 fun I=>
 match I with
 | .proj v=>
  if hv0:v.1=0 then
   have jk:(⟨v⟩:aN aa ad)=cs:=bl _ _ (aX hv0)
   have kR:(P→ₗ[A](sP→₀aC k Q cs)) =(P→ₗ[A](γ (.proj v)→₀aR k ak al aQ tu (.proj v))):=by
    have hg : γ (.proj v)=sP:=aw hv0;change _=(P→ₗ[A](γ (.proj v)→₀aC k Q ⟨v⟩));rw[hg,jk]
   cast kR ((aB k (ao Q cs) ((bF k _ _).comp dK.symm.toLinearMap)).comp (bE cs))
  else if g9:v.1<aa-1 then
   let t:Fin (aa-2):=⟨v.1-1,by omega⟩
   have jk:(⟨v⟩:aN aa ad)=cN t:=bl _ _ (aX (by dsimp [cN,bd,t];omega))
   have kR:(P→ₗ[A](βMid t→₀aC k Q (cN t))) =(P→ₗ[A](γ (.proj v)→₀aR k ak al aQ tu (.proj v))):=by
    have hg : γ (.proj v)=βMid t:=by dsimp only[γ,eY];rw[if_neg hv0,dif_pos g9,dif_neg (by omega)]
    change _=(P→ₗ[A](γ (.proj v)→₀aC k Q ⟨v⟩));rw[hg,jk]
   cast kR ((aB k (ao Q (cN t)) ((bF k _ _).comp (fF t).symm.toLinearMap)).comp (bE (cN t)))
  else if hvL:v.1=aa-1 then
   have jk:(⟨v⟩:aN aa ad)=vL:=bl _ _ (aX hvL)
   have kR:(P→ₗ[A](βL→₀aC k Q vL)) =(P→ₗ[A](γ (.proj v)→₀aR k ak al aQ tu (.proj v))):=by
    have hg : γ (.proj v)=βL:=by dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_pos hvL]
    change _=(P→ₗ[A](γ (.proj v)→₀aC k Q ⟨v⟩));rw[hg,jk]
   cast kR ((aB k (ao Q vL) ((bF k _ _).comp ((bF k _ _).comp eL.symm.toLinearMap))).comp (bE vL))
  else if hvR:v.1=aa+1 then
   have jk:(⟨v⟩:aN aa ad)=vR:=bl _ _ (aX hvR)
   have kR:(P→ₗ[A](βR→₀aC k Q vR)) =(P→ₗ[A](γ (.proj v)→₀aR k ak al aQ tu (.proj v))):=by
    have hg : γ (.proj v)=βR:=by dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_pos hvR]
    change _=(P→ₗ[A](γ (.proj v)→₀aC k Q ⟨v⟩));rw[hg,jk]
   cast kR ((aB k (ao Q vR) ((bF k _ _).comp ((bF k _ _).comp eR.symm.toLinearMap))).comp (bE vR))
  else
   have kR:(P→ₗ[A](ι ⟨v⟩→₀aC k Q ⟨v⟩)) =(P→ₗ[A](γ (.proj v)→₀aR k ak al aQ tu (.proj v))):=by
    have hg : γ (.proj v)=ι ⟨v⟩:=by
     dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_neg hvR]
    change _=(P→ₗ[A](γ (.proj v)→₀aC k Q ⟨v⟩));rw[hg]
   cast kR (LinearMap.proj (R:=A) (φ:=fun w=>ι w→₀aC k Q w) (⟨v⟩:aN aa ad))
 | .cS i=>
  if jP:i.1<aa-2 then
   let t:Fin (aa-2):=⟨i.1,jP⟩
   have kR:(P→ₗ[A](αMid t→₀a4 k Q (cN t))) =(P→ₗ[A](γ (.cS i)→₀aR k ak al aQ tu (.cS i))):=by
    have hg : γ (.cS i)=αMid t:=dif_pos jP;change _=(P→ₗ[A](γ (.cS i)→₀a4 k Q (cN t)));rw[hg]
   cast kR ((bB (αMid t) (ew (cN t))).comp ((aB k (ao Q (cN t))
     ((bZ k _ _).comp (fF t).symm.toLinearMap)).comp
     (bE (cN t))))
  else
   have jk:bd (i.1+1) (by omega)=vL:=
    ULift.ext _ _ (aX (by have:=i.2;dsimp [vL,bd];omega))
   have kR:(P→ₗ[A](αL→₀a4 k Q vL)) =(P→ₗ[A](γ (.cS i)→₀aR k ak al aQ tu (.cS i))):=by
    have hg : γ (.cS i)=αL:=dif_neg jP
    change _=(P→ₗ[A](γ (.cS i)→₀a4 k Q (bd (i.1+1) (by omega))))
    rw[hg,jk]
   cast kR ((bB αL (ew vL)).comp ((aB k (ao Q vL)
     ((bZ k _ _).comp eL.symm.toLinearMap)).comp (bE vL)))
 | .tM=>
  (bB s1 gr).comp ((aB k (ao Q cs) ((bZ k _ _).comp dK.symm.toLinearMap)).comp (bE cs))
 | .sQ=>
  (bB αR gn).comp ((aB k (ao Q vR) ((bZ k _ _).comp eR.symm.toLinearMap)).comp (bE vR))
 | .aM=>
  (bB sZ qAmL).comp ((aB k (ao Q vL) ((bZ k _ _).comp ((bF k _ _).comp eL.symm.toLinearMap))).comp
    (bE vL)) -
  (bB sZ qAmR).comp ((aB k (ao Q vR) ((bZ k _ _).comp ((bF k _ _).comp eR.symm.toLinearMap))).comp
    (bE vR))
private theorem kJ (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (tu : 1 ≤ ad) (ι : ChainVert.{u} aa ad → Type u)
 {s1 sP αL βL αR βR sZ : Type u} {αMid βMid : Fin (aa - 2) → Type u}
 (dK : ((s1 →₀ k) × (sP →₀ k)) ≃ₗ[k] (ι (bd 0 (by omega)) →₀ k)) (fF : ∀ t : Fin (aa - 2),
 ((αMid t →₀ k) × (βMid t →₀ k)) ≃ₗ[k] (ι (bd (t.1 + 1) (by omega)) →₀ k))
 (eL : ((αL →₀ k) × (sZ →₀ k) × (βL →₀ k)) ≃ₗ[k] (ι (bd (aa - 1) (by omega)) →₀ k))
 (eR : ((αR →₀ k) × (sZ →₀ k) × (βR →₀ k)) ≃ₗ[k] (ι (bd (aa + 1) (by omega)) →₀ k))
 (gr : (aC k (chainQuiver.{u} aa ad ak al) (bd 0 (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((bX.{u} aa ad ak al).m k : Type u)) (iq : bm gr)
 (ew : ∀ w, (aC k (chainQuiver.{u} aa ad ak al) w : Type u) →ₗ[ChainAlg k aa ad ak al]
 (a4 k (chainQuiver.{u} aa ad ak al) w : Type u)) (gg : ∀ w, bm (ew w))
 (gn : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cw.{u} aa ad ak al).m k : Type u)) (io : bm gn)
 (qAmL : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa - 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u))
 (qAmR : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u))
 (h9 : ∀ p : (ao (chainQuiver.{u} aa ad ak al) (bd (aa - 1) (by omega))).ix → k,
 qAmL p ⟨0⟩ = p (ai af) ∧ qAmL p ⟨1⟩ = p (aj ⟨.leftStep ⟨aa - 1, by omega⟩, rfl⟩) ∧
 qAmL p ⟨2⟩ = 0 ∧ qAmL p ⟨3⟩ = 0)
 (ia : ∀ p : (ao (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega))).ix → k,
 qAmR p ⟨0⟩ = 0 ∧ qAmR p ⟨1⟩ = p (aj ⟨.bridge, rfl⟩) ∧ qAmR p ⟨2⟩ = p (ai af) ∧
 qAmR p ⟨3⟩ = p (aj ⟨.rightStep ⟨0, tu⟩, bl _ _ (aX (by dsimp [chainQuiver, bd]))⟩)) : bm
 (LinearMap.pi (eW k aQ tu ι dK fF eL eR gr ew gn qAmL qAmR)):=by
 let Q:=chainQuiver.{u} aa ad ak al;let A:=ChainAlg k aa ad ak al
 let P:=∀ v:ChainVert.{u} aa ad,ι v→₀aC k Q v;let cs:ChainVert.{u} aa ad:=bd 0 (by omega)
 let cN:Fin (aa-2)→ChainVert.{u} aa ad:=fun t=>bd (t.1+1) (by omega)
 let vL:ChainVert.{u} aa ad:=bd (aa-1) (by omega)
 let vR:ChainVert.{u} aa ad:=bd (aa+1) (by omega)
 let γ:=eY s1 sP αL βL αR βR sZ αMid βMid ι;let ΦI:=eW k aQ tu ι dK fF eL eR gr ew gn qAmL qAmR
 classical
 intro g;obtain⟨rj,pq⟩:=dc s1 iq (g .tM);let p6:sP→₀aC k Q cs:=by
  let z:=g (.proj ⟨0,by omega⟩)
  dsimp only[γ,eY]at z;rw[if_pos rfl]at z;exact z
 obtain⟨p0,l5,lV⟩:=gb k (ao Q cs) dK rj p6
 have hγMid:∀ t:Fin (aa-2),γ (.proj ⟨t.1+1,by omega⟩)=βMid t:=fun t=>by
  dsimp only[γ,eY]
  rw[am (Nat.succ_ne_zero _),dif_pos (by have:=t.2;omega),
   dif_neg (by have:=t.2;omega)];rfl
 have kw:∀ t:Fin (aa-2),∃ pt : ι (cN t)→₀aC k Q (cN t),aB k (ao Q (cN t))
    ((bF k _ _).comp (fF t).symm.toLinearMap) pt =
    cast (ac (fun X=>X→₀aC k Q (cN t)) (hγMid t)) (g (.proj ⟨t.1+1,by omega⟩)) ∧
   bB (αMid t) (ew (cN t)) (aB k (ao Q (cN t)) ((bZ k _ _).comp (fF t).symm.toLinearMap) pt) =
    cast (ac (fun X=>X→₀a4 k Q (cN t)) (dif_pos t.2)) (g (.cS ⟨t.1,by omega⟩)):=fun t=>by
  let qt : βMid t→₀aC k Q (cN t):=cast (ac (fun X=>X→₀aC k Q (cN t)) (hγMid t))
    (g (.proj ⟨t.1+1,by omega⟩))
  let qq : αMid t→₀a4 k Q (cN t):=cast (ac (fun X=>X→₀a4 k Q (cN t)) (dif_pos t.2))
    (g (.cS ⟨t.1,by omega⟩))
  obtain⟨qY,n7⟩:=dc (αMid t) (gg (cN t)) qq;obtain⟨pt,h1,h2⟩:=gb k (ao Q (cN t)) (fF t) qY qt
  exact⟨pt,h2,(ac _ h1).trans n7⟩
 let pD : βL→₀aC k Q vL:=cast (ac (fun X=>X→₀aC k Q vL)
   (by dsimp only[γ,eY];rw[if_neg (by omega),dif_neg (by omega),if_pos rfl]))
   (g (.proj ⟨aa-1,by omega⟩))
 let qA : αL→₀a4 k Q vL:=cast (by
   have hg : γ (.cS ⟨aa-2,by omega⟩)=αL:=
    dif_neg (show ¬ (aa-2<aa-2) by omega)
   have hv:bd (aa-2+1) (by omega)=vL:=by
    have h1:aa-2+1=aa-1:=by omega
    exact bl _ _ (aX h1)
   exact a7 (fun X w=>X→₀a4 k Q w) hg hv)
   (g (.cS ⟨aa-2,by omega⟩))
 obtain⟨sE,pU⟩:=dc αL (gg vL) qA
 let p4 : βR→₀aC k Q vR:=cast (ac (fun X=>X→₀aC k Q vR)
   (by dsimp only[γ,eY];rw[am (by omega),dif_neg (by omega),am (by omega),
    aw rfl])) (g (.proj ⟨aa+1,by omega⟩))
 obtain⟨q3,py⟩:=dc αR io (g .sQ)
 have kN:bm (qAmL.comp (bZ A (aC k Q vL) (aC k Q vR)) - qAmR.comp (bF A (aC k Q vL) (aC k Q vR))):=
  jd k aQ tu (fun p=>qAmL p) (fun p=>qAmR p) h9 ia
 have tk:∃(nO:sZ→₀aC k Q vL) (ou:sZ→₀aC k Q vR),bB sZ qAmL nO-bB sZ qAmR ou=g .aM:=by
  obtain⟨fAm,lx⟩:=dc sZ kN (g .aM)
  exact⟨fAm.mapRange dt rfl,fAm.mapRange eH rfl,(bh fun j=>ay fun y=>by
    change qAmL (fAm j).1 y-qAmR (fAm j).2 y =(qAmL (fAm j).1-qAmR (fAm j).2) y;rfl).trans lx⟩
 obtain⟨nO,ou,lx⟩:=tk;obtain⟨pL,oO,os,oY⟩:=gc k (ao Q vL) eL sE nO pD
 obtain⟨pR,nV,nR,nL⟩:=gc k (ao Q vR) eR q3 ou p4
 have pG:∃ p:P,p cs=p0∧(∀ t,p (cN t)=bj (kw t)) ∧p vL=pL∧p vR=pR ∧
   (∀(n : ℕ) (hn:n<aa+ad+2) (hv0:n≠0) (g9 : ¬ n<aa-1) (hvL:n≠aa-1) (hvR:n≠aa+1),
    p ⟨⟨n,hn⟩⟩=cast (ac (fun X=>X→₀aC k Q ⟨⟨n,hn⟩⟩)
     (by dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_neg hvR]))
     (g (.proj ⟨n,hn⟩))):=by
  let p:P:=fun v=>if hv0:v.down.1=0 then
    cast (ac (fun w=>ι w→₀aC k Q w) (bl _ _ (aX hv0.symm))) p0
   else if g9:v.down.1<aa-1 then
    let t:Fin (aa-2):=⟨v.down.1-1,by omega⟩
    cast (ac (fun w=>ι w→₀aC k Q w) (bl _ _ (aX (show t.1+1=v.down.1 by dsimp [t];omega))))
     (bj (kw t))
   else if hvL:v.down.1=aa-1 then cast (ac (fun w=>ι w→₀aC k Q w) (bl _ _ (aX hvL.symm))) pL
   else if hvR:v.down.1=aa+1 then cast (ac (fun w=>ι w→₀aC k Q w) (bl _ _ (aX hvR.symm))) pR
   else cast (ac (fun X=>X→₀aC k Q v)
     (by dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_neg hvR]))
     (g (.proj v.down))
  refine⟨p,dif_pos rfl,fun t=>?_,?_,?_,fun n hn hv0 g9 hvL hvR=>?_⟩
  · dsimp only[p];rw[dif_neg (by dsimp [cN,bd];omega),
     dif_pos (by have:=t.2;dsimp [cN,bd];omega)];rfl
  · dsimp only[p];rw[dif_neg (by dsimp [vL,bd];omega),
     dif_neg (by dsimp [vL,bd];omega),dif_pos (show vL.down.1=aa-1 from rfl)];rfl
  · dsimp only[p];rw[dif_neg (by dsimp [vR,bd];omega),
     dif_neg (by dsimp [vR,bd];omega),dif_neg (by dsimp [vR,bd];omega),
     dif_pos (show vR.down.1=aa+1 from rfl)];rfl
  · dsimp only[p];rw[dif_neg hv0,dif_neg g9,dif_neg hvL,dif_neg hvR]
 obtain⟨p,o5,k5,hpL,hpR,lK⟩:=pG
 have m5:∀{td tf:Type u} {db dy:bf Q} (h:(P→ₗ[A](td→₀db.m k))=(P→ₗ[A](tf→₀dy.m k)))
   (hα : td=tf) (hC:db=dy) (f:P→ₗ[A](td→₀db.m k)),
   cast h f p≍f p:=by rintro _ _ _ _ h rfl rfl _;cases h;exact HEq.rfl
 refine⟨p,ay fun I=>?_⟩
 cases I with
 | tM=>
  have h1:aB k (ao Q cs) ((bZ k _ _).comp dK.symm.toLinearMap) (p cs)=rj:=by rw[o5,l5]
  exact(ac (bB s1 gr) h1).trans pq
 | sQ=>
  have h1:aB k (ao Q vR) ((bZ k _ _).comp eR.symm.toLinearMap) (p vR)=q3:=by rw[hpR,nV]
  exact(ac (bB αR gn) h1).trans py
 | aM=>
  have h1:bB sZ qAmL (aB k (ao Q vL)
    ((bZ k _ _).comp ((bF k _ _).comp eL.symm.toLinearMap)) (p vL)) =
    bB sZ qAmL nO:=by rw[hpL,os]
  have h2:bB sZ qAmR (aB k (ao Q vR)
    ((bZ k _ _).comp ((bF k _ _).comp eR.symm.toLinearMap)) (p vR)) =
    bB sZ qAmR ou:=by rw[hpR,nR]
  have h12:∀ j:sZ,(ΦI .aM p) j =(bB sZ qAmL nO-bB sZ qAmR ou) j:=fun j=>ay fun y=>a7 (· - ·)
    (aS (Finsupp.ext_iff.mp h1 j) y) (aS (Finsupp.ext_iff.mp h2 j) y)
  exact(bh h12).trans lx
 | cS i=>
  change ΦI (.cS i) p=g (.cS i);by_cases jP:i.1<aa-2
  · let t:Fin (aa-2):=⟨i.1,jP⟩
    have hL : ΦI (.cS i) p≍bB (αMid t) (ew (cN t)) (aB k (ao Q (cN t))
       ((bZ k _ _).comp (fF t).symm.toLinearMap) (p (cN t))):=by
     have nf : αMid t=γ (.cS i):=(show γ (.cS i)=αMid t from dif_pos jP).symm
     dsimp only[ΦI,eW];rw[dif_pos jP]
     exact m5 (db:=bN Q (cN t)) (dy:=bv ak al aQ tu (.cS i)) _ nf rfl _
    exact eq_of_heq (hL.trans (by
     rw[k5 t,(Exists.choose_spec (kw t)).2];exact cast_heq _ _))
  · have hi:i=⟨aa-2,by omega⟩:=aX (by dsimp;omega)
    have tc : ¬ ((⟨aa-2,by omega⟩:Fin (aa-1)).1<aa-2):=by dsimp;omega
    rw[hi];have hL : ΦI (.cS ⟨aa-2,by omega⟩) p≍qA:=by
     have nf : αL=γ (.cS ⟨aa-2,by omega⟩):=
      (show γ (.cS ⟨aa-2,by omega⟩)=αL from dif_neg tc).symm
     have hv:bN Q vL =bv ak al aQ tu (.cS ⟨aa-2,by omega⟩):=
      ac (bN Q) (bl _ _ (aX (show aa-1=aa-2+1 by omega)))
     dsimp only[ΦI,eW];rw[dif_neg tc]
     refine(m5 (db:=bN Q vL) (dy:=bv ak al aQ tu (.cS ⟨aa-2,by omega⟩))
      _ nf hv _).trans (heq_of_eq ?_)
     change bB αL (ew vL) (aB k (ao Q vL) _ (p vL))=qA;rw[hpL,oO,pU]
    exact eq_of_heq (hL.trans (cast_heq _ _))
 | proj v=>
  change ΦI (.proj v) p=g (.proj v);rcases v with⟨n,hn⟩
  by_cases hv0:n=0
  · have nf:sP=γ (.proj ⟨n,hn⟩):=by dsimp only[γ,eY];exact(aw hv0).symm
    have hL : ΦI (.proj ⟨n,hn⟩) p≍p6:=by
     dsimp only[ΦI,eW];rw[dif_pos hv0]
     refine(m5 (db:=ao Q cs) (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩)) _ nf
      (ac (ao Q) (bl _ _ (aX hv0.symm))) _).trans (heq_of_eq ?_)
     change aB k (ao Q cs) _ (p cs)=p6;rw[o5,lV]
    subst n;exact eq_of_heq hL
  · by_cases g9:n<aa-1
    · let t:Fin (aa-2):=⟨n-1,by omega⟩
      have pr : βMid t=γ (.proj ⟨n,hn⟩):=by
       dsimp only[γ,eY];rw[if_neg hv0,dif_pos g9,dif_neg (show ¬ aa=2 by omega)]
      have tj:cN t=⟨⟨n,hn⟩⟩:=bl _ _ (aX (show n-1+1=n by omega))
      have hL : ΦI (.proj ⟨n,hn⟩) p≍aB k (ao Q (cN t))
        ((bF k _ _).comp (fF t).symm.toLinearMap) (p (cN t)):=by
       dsimp only[ΦI,eW];rw[dif_neg hv0,dif_pos g9]
       exact m5 (db:=ao Q (cN t)) (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩)) _ pr (ac (ao Q) tj) _
      refine eq_of_heq (hL.trans ?_)
      rw[k5 t,(Exists.choose_spec (kw t)).1];have j6:(⟨t.1+1,by omega⟩:Fin (aa+ad+2))=⟨n,hn⟩:=
       aX (show n-1+1=n by omega)
      exact(cast_heq _ _).trans (congr_arg_heq (fun x=>g (.proj x)) j6)
    · by_cases hvL:n=aa-1
      · have pa : βL=γ (.proj ⟨n,hn⟩):=by
         dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_pos hvL]
        have hL : ΦI (.proj ⟨n,hn⟩) p≍pD:=by
         dsimp only[ΦI,eW];rw[dif_neg hv0,dif_neg g9,dif_pos hvL]
         refine(m5 (db:=ao Q vL) (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩))
          _ pa (ac (ao Q) (bl _ _ (aX hvL.symm))) _).trans
          (heq_of_eq ?_)
         change aB k (ao Q vL) _ (p vL)=pD;rw[hpL,oY]
        have j6:(⟨aa-1,by omega⟩:Fin (aa+ad+2))=⟨n,hn⟩:=aX hvL.symm
        exact eq_of_heq (hL.trans ((cast_heq _ _).trans (congr_arg_heq (fun x=>g (.proj x)) j6)))
      · by_cases hvR:n=aa+1
        · have pe : βR=γ (.proj ⟨n,hn⟩):=by
           dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_pos hvR]
          have hL : ΦI (.proj ⟨n,hn⟩) p≍p4:=by
           dsimp only[ΦI,eW];rw[dif_neg hv0,dif_neg g9,dif_neg hvL,dif_pos hvR]
           refine(m5 (db:=ao Q vR) (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩))
            _ pe (ac (ao Q) (bl _ _ (aX hvR.symm))) _).trans
            (heq_of_eq ?_)
           change aB k (ao Q vR) _ (p vR)=p4;rw[hpR,nL]
          have s7:(⟨aa+1,by omega⟩:Fin (aa+ad+2))=⟨n,hn⟩:=aX hvR.symm
          exact eq_of_heq (hL.trans ((cast_heq _ _).trans (congr_arg_heq (fun x=>g (.proj x)) s7)))
        · have rM : ι ⟨⟨n,hn⟩⟩=γ (.proj ⟨n,hn⟩):=by
           dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_neg hvR]
          have hL : ΦI (.proj ⟨n,hn⟩) p≍p ⟨⟨n,hn⟩⟩:=by
           dsimp only[ΦI,eW];rw[dif_neg hv0,dif_neg g9,dif_neg hvL,dif_neg hvR]
           exact m5 (db:=ao Q ⟨⟨n,hn⟩⟩) (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩)) _ rM rfl _
          exact eq_of_heq (hL.trans (by rw[lK n hn hv0 g9 hvL hvR];exact cast_heq _ _))
private theorem fl (k : Type u) [aY k] {aa ad ak al : ℕ}
 {w : ChainVert.{u} aa ad} {ι α : Type u} (φ : (ι →₀ k) →ₗ[k] (α →₀ k))
 (qS : (aC k (chainQuiver.{u} aa ad ak al) w : Type u)
 →ₗ[ChainAlg k aa ad ak al] (a4 k (chainQuiver.{u} aa ad ak al) w : Type u))
 (ph : ∀ x, qS x af = x (ai af)) (pw : ι →₀ aC k (chainQuiver.{u} aa ad ak al) w)
 (ht : aP k (ao (chainQuiver.{u} aa ad ak al) w) (ai af) pw = 0) : bB α qS (aB k _ φ pw)=0 :=
 bh fun a=>ay fun⟨⟩=>(ph _).trans ((bn k _ φ pw a _).trans (by rw[ht,map_zero];rfl))
private theorem dO (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) {ι β : Type u}
 (φ : (ι →₀ k) →ₗ[k] (β →₀ k)) (p : ι →₀ C.m k) (h : ∀ x : C.ix, φ (aP k C x p) = 0) :
 aB k C φ p=0 :=
 bh fun b=>ay fun x=>(bn k C φ p b x).trans (aS (ac DFunLike.coe (h x)) b)
private theorem js (k : Type u) [aY k] {aa ad ak al : ℕ} {tv s1 : Type u}
 (φ : (tv →₀ k) →ₗ[k] (s1 →₀ k))
 (qT : (aC k (chainQuiver.{u} aa ad ak al) (bd 0 (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((bX.{u} aa ad ak al).m k : Type u))
 (rk : ∀ x, qT x ⟨ai af⟩ = x (ai af) ∧ ∀ r : Fin ak, qT x ⟨aj r⟩ = x (aj ⟨.leftLoop r, rfl⟩))
 (p0 : tv →₀ aC k (chainQuiver.{u} aa ad ak al) (bd 0 (by omega))) (ht : aP k _ (ai af) p0 = 0)
 (hl : ∀ r : Fin ak, aP k _ (aj ⟨.leftLoop r, rfl⟩) p0 = 0) : bB s1 qT (aB k _ φ p0)=0 :=
 fj qT φ p0 fun _ ⟨y⟩ hf=>by
  rcases y with⟨⟩|r
  · exact(rk _).1.trans ((hf _).trans (by rw[ht,map_zero];rfl))
  · exact((rk _).2 r).trans ((hf _).trans (by rw[hl r,map_zero];rfl))
private theorem jq (k : Type u) [aY k] {aa ad ak al : ℕ} {ιR αR : Type u}
 (φ : (ιR →₀ k) →ₗ[k] (αR →₀ k))
 (qS : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cw.{u} aa ad ak al).m k : Type u))
 (iI : {a // (chainQuiver.{u} aa ad ak al).src a = bd (aa + 1) (by omega)})
 (ph : ∀ x, qS x ⟨0⟩ = x (ai af) ∧ qS x ⟨1⟩ = x (aj iI))
 (pR : ιR →₀ aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)))
 (ht : aP k _ (ai af) pR = 0) (hr : aP k _ (aj iI) pR = 0) : bB αR qS (aB k _ φ pR)=0:=by
 refine fj qS φ pR fun _ ⟨⟨n,hn⟩⟩ hf=>?_
 match n with
 | 0=>exact(ph _).1.trans ((hf _).trans (by rw[ht,map_zero];rfl))
 | 1=>exact(ph _).2.trans ((hf _).trans (by rw[hr,map_zero];rfl))
 | _+2=>omega
private theorem iY (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (tu : 1 ≤ ad) {ιL ιR sZ : Type u}
 (φL : (ιL →₀ k) →ₗ[k] (sZ →₀ k)) (φR : (ιR →₀ k) →ₗ[k] (sZ →₀ k))
 (qAmL : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa - 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u))
 (qAmR : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u))
 (iI : {a // (chainQuiver.{u} aa ad ak al).src a = bd (aa + 1) (by omega)})
 (o4 : ∀ x, qAmL x ⟨0⟩ = x (ai af) ∧ qAmL x ⟨1⟩ = x (aj ⟨.leftStep ⟨aa - 1, by omega⟩, rfl⟩) ∧
 qAmL x ⟨2⟩ = 0 ∧ qAmL x ⟨3⟩ = 0) (o7 : ∀ x, qAmR x ⟨0⟩ = 0 ∧ qAmR x ⟨1⟩ = x (aj ⟨.bridge, rfl⟩) ∧
 qAmR x ⟨2⟩ = x (ai af) ∧ qAmR x ⟨3⟩ = x (aj iI))
 (pL : ιL →₀ aC k (chainQuiver.{u} aa ad ak al) (bd (aa - 1) (by omega)))
 (pR : ιR →₀ aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)))
 (sz : aP k _ (ai af) pL = 0) (sn : aP k _ (ai af) pR = 0) (rU : aP k _ (aj iI) pR = 0)
 (heq : φL (aP k _ (aj ⟨.leftStep ⟨aa - 1, by omega⟩, rfl⟩) pL) =
 φR (aP k _ (aj ⟨.bridge, rfl⟩) pR)) : bB sZ qAmL
 (aB k (ao (chainQuiver.{u} aa ad ak al) (bd (aa-1) (by omega))) φL pL) - bB sZ qAmR
 (aB k (ao (chainQuiver.{u} aa ad ak al) (bd (aa+1) (by omega))) φR pR)=0 :=
 by
  refine fW qAmL qAmR φL φR pL pR fun c ⟨⟨n,hn⟩⟩ hfL hfR=>?_
  match n with
  | 0=>
   exact(a7 (· - ·) (o4 _).1 (o7 _).1).trans
    ((sub_zero _).trans ((hfL _).trans (by rw[sz,map_zero];rfl)))
  | 1=>
   exact(a7 (· - ·) (o4 _).2.1 (o7 _).2.1).trans ((a7 (· - ·) (hfL _) (hfR _)).trans
     (sub_eq_zero.mpr (aS (ac DFunLike.coe heq) c)))
  | 2=>
   exact(a7 (· - ·) (o4 _).2.2.1 (o7 _).2.2.1).trans
    ((zero_sub _).trans (neg_eq_zero.mpr ((hfR _).trans (by rw[sn,map_zero];rfl))))
  | 3=>
   exact(a7 (· - ·) (o4 _).2.2.2 (o7 _).2.2.2).trans
    ((zero_sub _).trans (neg_eq_zero.mpr ((hfR _).trans (by rw[rU,map_zero];rfl))))
  | _+4=>omega
private theorem je (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (tu : 1 ≤ ad) (ι : ChainVert.{u} aa ad → Type u)
 {s1 sP αL βL αR βR sZ : Type u} {αMid βMid : Fin (aa - 2) → Type u}
 (dK : ((s1 →₀ k) × (sP →₀ k)) ≃ₗ[k] (ι (bd 0 (by omega)) →₀ k)) (fF : ∀ t : Fin (aa - 2),
 ((αMid t →₀ k) × (βMid t →₀ k)) ≃ₗ[k] (ι (bd (t.1 + 1) (by omega)) →₀ k))
 (eL : ((αL →₀ k) × (sZ →₀ k) × (βL →₀ k)) ≃ₗ[k] (ι (bd (aa - 1) (by omega)) →₀ k))
 (eR : ((αR →₀ k) × (sZ →₀ k) × (βR →₀ k)) ≃ₗ[k] (ι (bd (aa + 1) (by omega)) →₀ k))
 (qT : (aC k (chainQuiver.{u} aa ad ak al) (bd 0 (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((bX.{u} aa ad ak al).m k : Type u))
 (r8 : ∀ w, (aC k (chainQuiver.{u} aa ad ak al) w : Type u)
 →ₗ[ChainAlg k aa ad ak al] (a4 k (chainQuiver.{u} aa ad ak al) w : Type u))
 (rE : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cw.{u} aa ad ak al).m k : Type u))
 (rN : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa - 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u))
 (sk : (aC k (chainQuiver.{u} aa ad ak al) (bd (aa + 1) (by omega)) : Type u)
 →ₗ[ChainAlg k aa ad ak al] ((cu.{u} aa ad ak al aQ tu).m k : Type u))
 (p : ∀ v : ChainVert.{u} aa ad, ι v →₀ aC k (chainQuiver.{u} aa ad ak al) v)
 (h0 : aB k _ ((bF k _ _).comp dK.symm.toLinearMap) (p (bd 0 (by omega))) = 0)
 (hM : ∀ t : Fin (aa - 2), aB k _ ((bF k _ _).comp (fF t).symm.toLinearMap)
 (p (bd (t.1 + 1) (by omega))) = 0) (hL : aB k _ ((bF k _ _).comp
 ((bF k _ _).comp eL.symm.toLinearMap)) (p (bd (aa - 1) (by omega))) = 0)
 (hR : aB k _ ((bF k _ _).comp
 ((bF k _ _).comp eR.symm.toLinearMap)) (p (bd (aa + 1) (by omega))) = 0)
 (hO : ∀ (n : ℕ) (hn : n < aa + ad + 2), n ≠ 0 → ¬ n < aa - 1 → n ≠ aa - 1 →
 n ≠ aa + 1 → p ⟨⟨n, hn⟩⟩ = 0) (v : Fin (aa + ad + 2)) :
 eW k aQ tu ι dK fF eL eR qT r8 rE rN sk (.proj v) p=0:=by
 let Q:=chainQuiver.{u} aa ad ak al;let A:=ChainAlg k aa ad ak al
 let P:=∀ w:ChainVert.{u} aa ad,ι w→₀aC k Q w;let γ:=eY s1 sP αL βL αR βR sZ αMid βMid ι
 have hZ:∀{td tf:Type u} {db dy:bf Q} (h:(P→ₗ[A](td→₀db.m k))=(P→ₗ[A](tf→₀dy.m k)))
   (_:td=tf) (_:db=dy) (f:P→ₗ[A](td→₀db.m k)),
   f p=0→cast h f p=0:=by rintro _ _ _ _ h rfl rfl _ hq;cases h;exact hq
 rcases v with⟨n,hn⟩;dsimp only[eW];by_cases hv0:n=0
 · subst hv0;rw[dif_pos rfl];exact hZ (db:=ao Q (bd 0 (by omega)))
    (dy:=bv ak al aQ tu (.proj ⟨0,hn⟩)) _ (aw rfl).symm rfl _ h0
 · rw[dif_neg hv0];by_cases g9:n<aa-1
   · let t:Fin (aa-2):=⟨n-1,by omega⟩
     rw[dif_pos g9];exact hZ (db:=ao Q (bd (t.1+1) (by omega)))
      (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩)) _
      (by dsimp only[γ,eY];rw[if_neg hv0,dif_pos g9,dif_neg (by omega)])
      (ac (ao Q) (bl _ _ (aX (show n-1+1=n by omega)))) _ (hM t)
   · rw[dif_neg g9];by_cases hvL:n=aa-1
     · subst hvL;rw[dif_pos rfl];exact hZ (db:=ao Q (bd (aa-1) (by omega)))
        (dy:=bv ak al aQ tu (.proj ⟨aa-1,hn⟩)) _
        (by dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_pos rfl]) rfl _ hL
     · rw[dif_neg hvL];by_cases hvR:n=aa+1
       · subst hvR;rw[dif_pos rfl];exact hZ (db:=ao Q (bd (aa+1) (by omega)))
          (dy:=bv ak al aQ tu (.proj ⟨aa+1,hn⟩)) _ (by
           dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_pos rfl])
          rfl _ hR
       · rw[dif_neg hvR];exact hZ (db:=ao Q ⟨⟨n,hn⟩⟩) (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩)) _ (by
           dsimp only[γ,eY];rw[if_neg hv0,dif_neg g9,if_neg hvL,if_neg hvR])
          rfl _ (hO n hn hv0 g9 hvL hvR)
private noncomputable def ik {R : Type u} [Ring R] {P X Y : Type u}
 [aD P] [Module R P] [aD X] [Module R X] [aD Y] [Module R Y]
 (Φ : P →ₗ[R] X) (π : P →ₗ[R] Y) (hΦ : bm Φ) (hπ : bm π)
 (gA : ∀ p, Φ p = 0 → p ∈ bD π) (ry : ∀ p, p ∈ bD π → Φ p = 0) : X≃ₗ[R]Y :=
 (LinearMap.quotKerEquivOfSurjective Φ hΦ).symm.trans
  ((Submodule.quotEquivOfEq _ _ (Submodule.ext fun p=>⟨gA p,ry p⟩)).trans
   (LinearMap.quotKerEquivOfSurjective π hπ))
private theorem gF {R : Type u} [Ring R] {P : Type u} [aD P]
 [Module R P] (hP : bP R P) {M : ModuleCat.{u} R} (π : P →ₗ[R] M)
 (gs : bm π) (hM : projectiveDimension M ≠ ⊤) : projectiveDimension (ap R (bD π)) ≠ ⊤ := by
 have _:c4 (ap R P):=@ModuleCat.projective_of_categoryTheory_projective _ _ _ hP
 rcases(projectiveDimension_ne_top_iff M).mp hM with⟨r,hr⟩
 cases r with
 | zero=>
  have _:c4 M:=projective_iff_hasProjectiveDimensionLT_one.mpr hr
  have _:Epi (ModuleCat.ofHom π):=(cR _).mpr gs
  obtain⟨s,hs⟩:=Projective.factors (𝟙 M) (ModuleCat.ofHom π);let rK:P→ₗ[R]bD π:=
   {toFun:=fun p=>⟨p-s.hom (π p),by
     change π (p-s.hom (π p))=0
     have m0 : π (s.hom (π p))=π p:=aS (ac (fun f:M⟶M=>(f.hom:M→M)) hs) (π p)
     rw[map_sub,m0,sub_self]⟩
    map_add':=fun eb d5=>aK (by
     change(eb+d5)-s.hom (π (eb+d5))=(eb-s.hom (π eb))+(d5-s.hom (π d5));rw[map_add,map_add];abel)
    map_smul':=fun c p=>aK (by
     change c•p-s.hom (π (c•p))=c•(p-s.hom (π p));rw[map_smul,map_smul,smul_sub])}
  have _:HasProjectiveDimensionLT (ap R P) 1:=
   projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  exact(projectiveDimension_ne_top_iff _).mpr ⟨0,(cF (bD π).subtype rK
   fun x=>aK (by change x.1-s.hom (π x.1)=x.1;rw[x.2,map_zero,sub_zero])
   ).hasProjectiveDimensionLT 1⟩
 | succ r'=>
  exact(projectiveDimension_ne_top_iff _).mpr ⟨r',(cD (bD π).subtype π d4 gs (fun x=>x.2)
   (fun p hp=>⟨⟨p,hp⟩,rfl⟩) r').mp hr⟩
private theorem fU (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al)
 (M : ModuleCat.{u} (ChainAlg k aa ad ak al)) (hM : projectiveDimension M ≠ ⊤) :
 ∃ γ : a1 aa ad→Type u,c8 ((∀ I,γ I→₀aR k ak al aQ aV I)≃ₗ[ChainAlg k aa ad ak al]M):=by
 let Q:=chainQuiver aa ad ak al;let A:=ChainAlg k aa ad ak al;have tu:1≤ad:=aV
 obtain⟨ι,π,gs,hE⟩:=fD k Q M;let P:=∀ v:aN aa ad,ι v→₀aC k Q v;let K:=bD π
 have lm:∀ v:aN aa ad,(v.down.1=0∨aa+1≤v.down.1) →∀ p:P,p∈K→aE k Q v•p=0:=
  gJ k (by omega) b3 b2 ι K (gF
   (@eq _ _ _ _ (fun v=>ι v→₀aC k Q v) _ _ fun v=>@cW _ _ (ι v) (aC k Q v) _ _ (b7 k Q v))
   π gs hM) hE
 let kSub:cc k (aU k Q P):=
  {carrier:={z|z.val∈K}
   add_mem':=K.add_mem
   zero_mem':=K.zero_mem
   smul_mem':=fun c _ hx=>K.smul_mem (aF k A c) hx}
 let cs:aN aa ad:=bd 0 (by omega)
 let cy:{a:cP aa ad ak al//Q.src a=cs}:=⟨.leftStep ⟨0,by omega⟩,rfl⟩
 let i7:cc k (ι cs→₀k):=kSub.comap (bO k ι cs cy);obtain⟨s1,sP,dK,k2⟩:=fZ k (ι cs→₀k) i7
 let cN:Fin (aa-2)→aN aa ad:=fun t=>bd (t.1+1) (by omega)
 let ke:∀ t:Fin (aa-2),{a:cP aa ad ak al//Q.src a=cN t}:=fun t=>⟨.leftStep ⟨t.1+1,by omega⟩,rfl⟩
 let nr:∀ t:Fin (aa-2),cc k (ι (cN t)→₀k):=fun t=>kSub.comap (bO k ι (cN t) (ke t))
 have l9:=fun t:Fin (aa-2)=>fZ k (ι (cN t)→₀k) (nr t);let αMid:Fin (aa-2)→Type u:=fun t=>bj (l9 t)
 let βMid:Fin (aa-2)→Type u:=fun t=>bj (a6 (l9 t))
 let fF:∀ t:Fin (aa-2),((αMid t→₀k)×(βMid t→₀k))≃ₗ[k](ι (cN t)→₀k):=fun t=>bj (a6 (a6 (l9 t)))
 have k7:∀(t:Fin (aa-2)) (q:(αMid t→₀k)×(βMid t→₀k)),fF t q∈nr t↔q.2=0:=fun t=>a6 (a6 (a6 (l9 t)))
 let vL:aN aa ad:=bd (aa-1) (by omega)
 let vR:aN aa ad:=bd (aa+1) (by omega)
 let aL:{a:cP aa ad ak al//Q.src a=vL}:=⟨.leftStep ⟨aa-1,by omega⟩,rfl⟩
 let ab:{a:cP aa ad ak al//Q.src a=vR}:=⟨.bridge,rfl⟩;let iI:{a:cP aa ad ak al//Q.src a=vR}:=
  ⟨.rightStep ⟨0,tu⟩,by apply bl;apply aX;dsimp [Q,chainQuiver,vR,bd]⟩
 let k8:((ι vL→₀k)×(ι vR→₀k))→ₗ[k]aU k Q P:=(bO k ι vL aL).comp (bZ _ _ _) +
   (bO k ι vR ab).comp (bF _ _ _)
 let q4:cc k ((ι vL→₀k)×(ι vR→₀k)):=kSub.comap k8
 obtain⟨αL,βL,αR,βR,sZ,eL,eR,m2⟩:=ij k (ι vL→₀k) (ι vR→₀k) q4
 let γ:=eY s1 sP αL βL αR βR sZ αMid βMid ι
 obtain⟨gr,ew,gn,qAmL,qAmR,jn,iq,ip,gg,jm,io,jf,iB,h9,ia⟩:=iw k aQ tu
 let ΦI:=eW k aQ tu ι dK fF eL eR gr ew gn qAmL qAmR
 let Φ : P→ₗ[A]∀ I,γ I→₀aR k ak al aQ tu I:=LinearMap.pi ΦI
 have iN:∀(t:Fin (aa-2)) (b:{a//Q.src a=cN t}),b=ke t:=by
  intro t ⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | leftStep i=>
   dsimp [Q,chainQuiver,cN,bd]at hv
   exact aK (ac ce (aX hv))
  | _=>dsimp [Q,chainQuiver,cN,bd]at hv;omega
 have iQ:∀ b:{a//Q.src a=cs},b=cy∨∃ r:Fin ak,b=⟨.leftLoop r,rfl⟩:=by
  rintro⟨b,hb⟩;have hv:=ac (fun v:aN aa ad=>v.down.1) hb
  cases b with
  | leftLoop r=>exact Or.inr ⟨r,rfl⟩
  | leftStep i=>
   dsimp [Q,chainQuiver,cs,bd]at hv
   exact Or.inl (aK (ac ce (aX hv)))
  | _=>dsimp [Q,chainQuiver,cs,bd]at hv;omega
 have f5:=fun{dV} (v:aN aa ad) a f ht ho=>
  gk (k:=k) (Q:=Q) (pc:=dV) (qN:=inferInstance) ι v a f ht ho
 have j9:∀{td tf:Type u} {db dy:bf Q} (h:(P→ₗ[A](td→₀db.m k))=(P→ₗ[A](tf→₀dy.m k)))
   (hα : td=tf) (hC:db=dy)
   (f:P→ₗ[A](td→₀db.m k)) (q:P),
   cast h f q=0→f q=0:=by
  rintro td _ db _ h rfl rfl f q hq;cases h;exact hq
 have kH:∀ p:P,p∈bD Φ→p∈K:=by
  intro p hp;have lF:∀ I,ΦI I p=0:=fun I=>aS hp I;clear hp Φ
  have ly:aB k (ao Q cs) ((bF k _ _).comp dK.symm.toLinearMap) (p cs)=0:=by
   have h:=lF (.proj ⟨0,by omega⟩)
   dsimp only[ΦI,eW]at h;rw[dif_pos rfl]at h
   exact j9 (db:=ao Q cs) (dy:=bv ak al aQ tu (.proj ⟨0,by omega⟩))
    _ (aw rfl).symm rfl _ p h
  have mr:Pi.single cs (p cs)∈K:=by
   have q0:∀ x,(dK.symm (aP k (ao Q cs) x (p cs))).2=0:=d7 _ (p cs) ly
   have kx:∀ x:(ao Q cs).ix,x≠aj cy →aP k (ao Q cs) x (p cs)=0:=fun x hx=>dK.symm.injective ((co
     (dQ gr _ (p cs) (lF .tM) x fun m hm=>by
      cases x with
      | inl u=>cases u;exact(jn m).1.symm.trans (aS hm ⟨ai af⟩)
      | inr b=>
       rcases iQ b with rfl|⟨r,rfl⟩
       · exact absurd rfl hx
       · exact((jn m).2 r).symm.trans (aS hm ⟨aj r⟩))
     (q0 x)).trans (bk dK.symm).symm)
   have gY:aP k (ao Q cs) (aj cy) (p cs)∈i7:=by
    have:=(k2 (dK.symm (aP k (ao Q cs) (aj cy) (p cs)))).mpr (q0 _)
    rwa[dK.apply_symm_apply]at this
   rw[f5 cs cy (p cs) (fun i=>aS (ac DFunLike.coe (kx (ai af) fun hc=>nomatch hc)) i)
    (fun i b hb=>aS (ac DFunLike.coe (kx _ fun hc=>hb (ct hc))) i)]
   exact gY
  have kU:∀ t:Fin (aa-2),Pi.single (cN t) (p (cN t))∈K:=fun t=>by
   have o8:∀ x,((fF t).symm (aP k (ao Q (cN t)) x (p (cN t)))).2 =0:=fun x=>by
    have h:=lF (.proj ⟨t.1+1,by omega⟩)
    have hv0 : ¬(t.1+1=0):=by omega
    have g9:t.1+1<aa-1:=by have:=t.2;omega
    dsimp only[ΦI,eW]at h;rw[dif_neg hv0,dif_pos g9]at h
    have hc:aB k (ao Q (cN t)) ((bF k _ _).comp (fF t).symm.toLinearMap) (p (cN t))=0:=
     j9 (db:=ao Q (cN t)) (dy:=bv ak al aQ tu (.proj ⟨t.1+1,by omega⟩)) _ (by
      dsimp only[γ,eY];rw[if_neg hv0,dif_pos g9,dif_neg (by have:=t.2;omega)])
      rfl _ p h
    exact d7 _ (p (cN t)) hc x
   have sC:((fF t).symm (aP k (ao Q (cN t)) (ai af) (p (cN t)))).1=0:=by
    have h:=lF (.cS ⟨t.1,by omega⟩)
    dsimp only[ΦI,eW]at h;rw[dif_pos t.2]at h
    have hc:=j9 (db:=bN Q (cN t)) (dy:=bv ak al aQ tu (.cS ⟨t.1,by omega⟩))
     _ (show γ (.cS ⟨t.1,by omega⟩)=αMid t from dif_pos t.2).symm rfl _ p h
    exact dQ (ew (cN t)) _ (p (cN t)) hc _ fun m hm=>(ip (cN t) m).symm.trans (aS hm af)
   have f7:aP k (ao Q (cN t)) (ai af) (p (cN t))=0:=
    (fF t).symm.injective ((co sC (o8 _)).trans (bk _).symm)
   have gY:aP k (ao Q (cN t)) (aj (ke t)) (p (cN t)) ∈nr t:=by
    have:=(k7 t ((fF t).symm (aP k (ao Q (cN t)) (aj (ke t)) (p (cN t))))).mpr (o8 _)
    rwa[(fF t).apply_symm_apply]at this
   rw[f5 (cN t) (ke t) (p (cN t)) (fun i=>aS (ac DFunLike.coe f7) i)
    (fun i b hb=>absurd (iN t b) hb)]
   exact gY
  have k9:Pi.single vL (p vL)+Pi.single vR (p vR)∈K:=by
   have hbL:∀ x,(eL.symm (aP k (ao Q vL) x (p vL))).2.2=0:=by
    have h:=lF (.proj ⟨aa-1,by omega⟩)
    dsimp only[ΦI,eW]at h;rw[dif_neg (by omega),dif_neg (by omega),dif_pos rfl]at h
    exact d7 _ (p vL) (j9 (db:=ao Q vL) (dy:=bv ak al aQ tu (.proj ⟨aa-1,by omega⟩)) _
     (by dsimp only[γ,eY];rw[if_neg (by omega),dif_neg (by omega),if_pos rfl])
     rfl _ p h)
   have kC:∀ x,(eR.symm (aP k (ao Q vR) x (p vR))).2.2=0:=by
    have h:=lF (.proj ⟨aa+1,by omega⟩)
    dsimp only[ΦI,eW]at h
    rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]at h
    exact d7 _ (p vR) (j9 (db:=ao Q vR) (dy:=bv ak al aQ tu (.proj ⟨aa+1,by omega⟩)) _
     (by dsimp only[γ,eY];rw[am (by omega),dif_neg (by omega),am (by omega),
      aw rfl]) rfl _ p h)
   obtain⟨qn,oL,po⟩:=gp qAmL qAmR _ _ (p vL) (p vR) (lF .aM)
   have qg:(eL.symm (aP k (ao Q vL) (ai af) (p vL))).2.1 =0:=qn _ fun fM fJ hm=>
    (sub_zero _).symm.trans ((a7 (· - ·) (h9 fM).1 (ia fJ).1).symm.trans (aS hm ⟨0⟩))
   have qk:(eR.symm (aP k (ao Q vR) (ai af) (p vR))).2.1 =
     0:=oL _ fun fM fJ hm=>neg_eq_zero.mp ((zero_sub _).symm.trans
    ((a7 (· - ·) (h9 fM).2.2.1 (ia fJ).2.2.1).symm.trans (aS hm ⟨2⟩)))
   have qR:(eR.symm (aP k (ao Q vR) (aj iI) (p vR))).2.1=0:=
    oL _ fun fM fJ hm=>neg_eq_zero.mp ((zero_sub _).symm.trans
     ((a7 (· - ·) (h9 fM).2.2.2 (ia fJ).2.2.2).symm.trans (aS hm ⟨3⟩)))
   have qX:(eL.symm (aP k (ao Q vL) (aj aL) (p vL))).2.1 =
     (eR.symm (aP k (ao Q vR) (aj ab) (p vR))).2.1:=
    po _ _ fun fM fJ hm=>sub_eq_zero.mp
     ((a7 (· - ·) (h9 fM).2.1 (ia fJ).2.1).symm.trans (aS hm ⟨1⟩))
   have pZ:(eL.symm (aP k (ao Q vL) (ai af) (p vL))).1 =0:=by
    have h:=lF (.cS ⟨aa-2,by omega⟩)
    have tc : ¬ ((⟨aa-2,by omega⟩:Fin (aa-1)).1<aa-2):=by dsimp;omega
    dsimp only[ΦI,eW]at h;rw[dif_neg tc]at h
    have hv:bN Q vL =bv ak al aQ tu (.cS ⟨aa-2,by omega⟩):=
     ac (bN Q) (bl _ _ (aX (show aa-1=aa-2+1 by omega)))
    have nf : αL=γ (.cS ⟨aa-2,by omega⟩):=
     (show γ (.cS ⟨aa-2,by omega⟩)=αL from dif_neg tc).symm
    have h1:=j9 (db:=bN Q vL) (dy:=bv ak al aQ tu (.cS ⟨aa-2,by omega⟩))
     _ nf hv _ p h
    exact dQ (ew vL) _ (p vL) h1 _ fun m hm=>(ip vL m).symm.trans (aS hm af)
   have haR0:(eR.symm (aP k (ao Q vR) (ai af) (p vR))).1=0 ∧
     (eR.symm (aP k (ao Q vR) (aj iI) (p vR))).1=0:=
    ⟨dQ gn _ (p vR) (lF .sQ) _ fun m hm=>(jm m).1.symm.trans (aS hm ⟨0⟩),
     dQ gn _ (p vR) (lF .sQ) _ fun m hm=>(jm m).2.symm.trans (aS hm ⟨1⟩)⟩
   have ob:aP k (ao Q vL) (ai af) (p vL)=0:=
    eL.symm.injective ((co pZ (co qg (hbL _))).trans (bk _).symm)
   have oE:aP k (ao Q vR) (ai af) (p vR)=0:=
    eR.symm.injective ((co haR0.1 (co qk (kC _))).trans (bk _).symm)
   have qI:aP k (ao Q vR) (aj iI) (p vR)=0:=
    eR.symm.injective ((co haR0.2 (co qR (kC _))).trans (bk _).symm)
   have gY:(aP k (ao Q vL) (aj aL) (p vL),aP k (ao Q vR) (aj ab) (p vR))∈q4:=by
    have:=(m2 (eL.symm _) (eR.symm _)).mpr ⟨hbL _,kC _,qX⟩
    rwa[eL.apply_symm_apply,eR.apply_symm_apply]at this
   rw[f5 vL aL (p vL) (fun i=>aS (ac DFunLike.coe ob) i) (fun i b hb=>absurd (jf b) hb),
    f5 vR ab (p vR) (fun i=>aS (ac DFunLike.coe oE) i) (fun i b hb=>by
      rcases iB b with rfl|rfl
      · exact absurd rfl hb
      · exact aS (ac DFunLike.coe qI) i)]
   exact gY
  have nT:∀ v:aN aa ad,v.down.1=aa∨aa+2≤v.down.1→p v=0:=by
   intro⟨⟨n,hn⟩⟩ hv;dsimp at hv;have h:=lF (.proj ⟨n,hn⟩);have h1 : ¬ (n=0):=by omega
   have h2 : ¬ (n<aa-1):=by omega
   have h3 : ¬ (n=aa-1):=by omega
   have h4 : ¬ (n=aa+1):=by omega
   dsimp only[ΦI,eW]at h;rw[dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h4]at h
   exact j9 (db:=ao Q ⟨⟨n,hn⟩⟩) (dy:=bv ak al aQ tu (.proj ⟨n,hn⟩)) _
    (by dsimp only[γ,eY];rw[if_neg h1,dif_neg h2,if_neg h3,if_neg h4]) rfl _ p h
  have od:=i2 aQ p fun v g0 gm gL gR=>nT v (by omega)
  rw[od];exact K.add_mem (K.add_mem mr (Submodule.sum_mem K fun t _=>kU t)) k9
 have mm:∀ p:P,p∈K→p∈bD Φ:=by
  clear f5;intro p hp;have f7:∀ v,aP k (ao Q v) (ai af) (p v)=0:=fun v=>bh fun i=>hE p hp v i
  have jz:∀(v:aN aa ad) (b:{a//Q.src a=v}),((Q.tgt b.1).down.1=0∨aa+1≤(Q.tgt b.1).down.1) →
    aP k (ao Q v) (aj b) (p v)=0:=by
   intro v b o8;refine bh fun i=>?_
   have hz:=aS (ac (fun f : ι v→₀_=>f i) (aS (lm (Q.tgt b.1) o8 p hp) v)) (aj b)
   change(aE k Q (Q.tgt b.1)•p v i) (aj b)=0 at hz
   exact(aw (rfl:Q.tgt b.1=Q.tgt b.1)).symm.trans
    (((ao Q v).vs k (Q.tgt b.1) (p v i) (aj b)).symm.trans hz)
  have lY:(dK.symm (aP k (ao Q cs) (aj cy) (p cs))).2=0:=by
   refine(k2 _).mp ?_;rw[dK.apply_symm_apply];change(bO k ι cs cy _).val∈K
   rw[eC k ι cs (bd 1 (by omega)) cy rfl
    (fun hc=>Nat.zero_ne_one (ac (fun z:aN aa ad=>z.down.1) hc))
    (fun b hb=>by
     rcases iQ b with rfl|⟨r,rfl⟩
     · rfl
     · exact absurd (ac (fun z:aN aa ad=>z.down.1) hb) Nat.zero_ne_one)
    (fun v hv ⟨b,hb⟩ hc=>hv (by
     have ht:=ac (fun z:aN aa ad=>z.down.1) hc
     cases b with
     | leftStep j=>
      change j.1+1=1 at ht;exact hb.symm.trans (bl _ _ (aX (show j.1=0 by omega)))
     | leftLoop _=>exact absurd ht Nat.zero_ne_one
     | bridge=>change aa=1 at ht;omega
     | rightStep j=>change aa+j.1+2=1 at ht;omega
     | rightLoop _=>change aa+ad+1=1 at ht;omega))
    p (hE p hp)]
   exact K.smul_mem _ hp
  have kX:∀ t:Fin (aa-2),((fF t).symm (aP k (ao Q (cN t)) (aj (ke t)) (p (cN t)))).2=0:=fun t=>by
   refine(k7 t _).mp ?_;rw[(fF t).apply_symm_apply];let wt:aN aa ad:=bd (t.1+2) (by omega)
   change(bO k ι (cN t) (ke t) _).val∈K;rw[eC k ι (cN t) wt (ke t) rfl (fun hc=>by
     have:=ac (fun z:aN aa ad=>z.down.1) hc
     change t.1+1=t.1+2 at this;omega)
    (fun b _=>iN t b)
    (fun v hv ⟨b,hb⟩ hc=>hv (by
     have ht:=ac (fun z:aN aa ad=>z.down.1) hc
     cases b with
     | leftStep j=>
      change j.1+1=t.1+2 at ht;exact hb.symm.trans (bl _ _ (aX (show j.1=t.1+1 by omega)))
     | _=>dsimp [Q,chainQuiver,wt,bd]at ht;omega))
    p (hE p hp)]
   exact K.smul_mem _ hp
  have hHLR_mem :(eL.symm (aP k (ao Q vL) (aj aL) (p vL))).2.2=0 ∧
     (eR.symm (aP k (ao Q vR) (aj ab) (p vR))).2.2=0 ∧
     (eL.symm (aP k (ao Q vL) (aj aL) (p vL))).2.1 =
      (eR.symm (aP k (ao Q vR) (aj ab) (p vR))).2.1:=by
   refine(m2 _ _).mp ?_;rw[eL.apply_symm_apply,eR.apply_symm_apply]
   let wk:aN aa ad:=bd aa (by omega)
   have h1:aE k Q wk•p∈K:=K.smul_mem _ hp
   have heq:(k8 (aP k (ao Q vL) (aj aL) (p vL),aP k (ao Q vR) (aj ab) (p vR))).val=aE k Q wk•p:=
    gH k aQ tu ι jf iB p (hE p hp)
   change(k8 _).val∈K;rwa[heq]
  clear j9 kH lm k2 k7 m2 gs;refine ay fun I=>?_
  change ΦI I p=0
  cases I with
  | tM=>
   exact js k ((bZ k _ _).comp dK.symm.toLinearMap) gr jn
    (p cs) (f7 cs) fun r=>jz cs ⟨.leftLoop r,rfl⟩ (Or.inl rfl)
  | sQ=>
   exact jq k ((bZ k _ _).comp eR.symm.toLinearMap) gn iI jm
    (p vR) (f7 vR) (jz vR iI (Or.inr (show aa+1≤aa+0+2 by omega)))
  | aM=>
   exact iY k aQ tu ((bZ k (sZ→₀k) (βL→₀k)).comp
     ((bF k (αL→₀k) ((sZ→₀k)×(βL→₀k))).comp eL.symm.toLinearMap))
    ((bZ k (sZ→₀k) (βR→₀k)).comp ((bF k (αR→₀k) ((sZ→₀k)×(βR→₀k))).comp eR.symm.toLinearMap))
    qAmL qAmR iI h9 ia (p vL) (p vR) (f7 vL) (f7 vR)
    (jz vR iI (Or.inr (show aa+1≤aa+0+2 by omega))) hHLR_mem.2.2
  | cS i=>
   have nS:∀{td tf:Type u} {db dy:bf Q} (h:(P→ₗ[A](td→₀db.m k))=(P→ₗ[A](tf→₀dy.m k)))
     (_:td=tf) (_:db=dy) (f:P→ₗ[A](td→₀db.m k)),
     f p=0→cast h f p=0:=by rintro _ _ _ _ h rfl rfl _ hq;cases h;exact hq
   dsimp only[ΦI,eW];by_cases jP:i.1<aa-2
   · let t:Fin (aa-2):=⟨i.1,jP⟩;rw[dif_pos jP]
     exact nS (db:=bN Q (cN t)) (dy:=bv ak al aQ tu (.cS i)) _
      (by dsimp only[eY];rw[dif_pos jP]) rfl _
      (fl k _ (ew (cN t)) (ip (cN t)) _ (f7 _))
   · rw[dif_neg jP]
     exact nS (db:=bN Q vL) (dy:=bv ak al aQ tu (.cS i)) _ (by dsimp only[eY];rw[dif_neg jP])
      (ac (bN Q) (bl _ _ (aX (show aa-1=i.1+1 by omega)))) _
      (fl k _ (ew vL) (ip vL) _ (f7 _))
  | proj v=>
   exact je k aQ tu ι dK fF eL eR gr ew gn qAmL qAmR p (dO k (ao Q cs) _ (p cs) fun x=>by
     rcases x with⟨⟩|b'
     · rw[f7,map_zero]
     · rcases iQ b' with rfl|⟨r,rfl⟩
       · exact lY
       · rw[jz cs ⟨.leftLoop r,rfl⟩ (Or.inl rfl),map_zero])
    (fun t=>dO k (ao Q (cN t)) _ (p (cN t)) fun x=>by
     rcases x with⟨⟩|b'
     · rw[f7,map_zero]
     · rw[iN t b'];exact kX t)
    (dO k (ao Q vL) _ (p vL) fun x=>by
     rcases x with⟨⟩|b'
     · rw[f7,map_zero]
     · rw[jf b'];exact hHLR_mem.1)
    (dO k (ao Q vR) _ (p vR) fun x=>by
     rcases x with⟨⟩|b'
     · rw[f7,map_zero]
     · rcases iB b' with rfl|rfl
       · exact hHLR_mem.2.1
       · rw[jz vR iI (Or.inr (show aa+1≤aa+0+2 by omega)),map_zero])
    (fun n hn _ _ _ _=>bh fun i=>ay fun x=>by
     rcases x with⟨⟩|⟨b',hb'⟩
     · exact hE p hp ⟨⟨n,hn⟩⟩ i
     · refine aS (ac DFunLike.coe (jz ⟨⟨n,hn⟩⟩ ⟨b',hb'⟩ ?_)) i
       have hs:=ac (fun z:aN aa ad=>z.down.1) hb'
       cases b'<;>(dsimp [Q,chainQuiver]at hs ⊢;omega)) v
 exact⟨γ,⟨ik Φ π (kJ k aQ tu ι dK fF eL eR gr iq ew gg gn io qAmL qAmR h9 ia) gs kH mm⟩⟩
private noncomputable def dd (k : Type u) [aY k] {V E : Type u} (Q : aA V E)
 {M N : Type u} [aD M] [Module (ae k Q) M] [aD N] [Module (ae k Q) N]
 (e : M ≃ₗ[ae k Q] N) : aU k Q M ≃ₗ[k] aU k Q N where
 toFun x:=⟨e x.val⟩
 invFun y:=⟨e.symm y.val⟩
 map_add' x y:=aU.ext (bS e x.val y.val)
 map_smul' c x:=aU.ext (cd e (aF k (ae k Q) c) x.val)
 left_inv x:=aU.ext (e.symm_apply_apply x.val)
 right_inv y:=aU.ext (e.apply_symm_apply y.val)
private theorem cH (k : Type u) [aY k] {V E : Type u} (Q : aA V E)
 (M : Type u) [aD M] [Module (ae k Q) M] :
 algebraFinrank k (ae k Q) M=Module.finrank k (aU k Q M):=by
 let _:Module k M:=Module.compHom M (aF k (ae k Q));let e:M≃ₗ[k]aU k Q M:=
  {toFun:=fun m=>⟨m⟩,invFun:=fun x=>x.val,
   map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 exact a8 e
private theorem dz (k : Type u) [aY k] {V E : Type u} [aH V]
 (Q : aA V E) (v : V) {M N : Type u} [aD M] [Module (ae k Q) M]
 [aD N] [Module (ae k Q) N] (e : M ≃ₗ[ae k Q] N) :
 Module.finrank k (bb k Q v M)=Module.finrank k (bb k Q v N) :=
 a8
  {toFun:=fun x=>⟨⟨e x.1.val⟩,(cd e _ x.1.val).symm.trans (ac e x.2)⟩
   invFun:=fun y=>⟨⟨e.symm y.1.val⟩,(cd e.symm _ y.1.val).symm.trans (ac e.symm y.2)⟩
   map_add':=fun x y=>aK (aU.ext (bS e x.1.val y.1.val))
   map_smul':=fun _ x=>aK (aU.ext (cd e _ x.1.val))
   left_inv:=fun x=>aK (aU.ext (e.symm_apply_apply x.1.val))
   right_inv:=fun y=>aK (aU.ext (e.apply_symm_apply y.1.val))}
private theorem gi (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) (a : E) {M N : Type u} [aD M] [Module (ae k Q) M]
 [aD N] [Module (ae k Q) N] (e : M ≃ₗ[ae k Q] N) :
 (bK k Q a M).map (dd k Q e).toLinearMap=bK k Q a N:=by
 ext y;refine⟨?_,?_⟩
 · rintro⟨x,⟨m,hm⟩,rfl⟩;exact⟨e m,(cd e _ m).symm.trans (ac e hm)⟩
 · rintro⟨n,hn⟩
   exact⟨⟨e.symm y.val⟩,⟨e.symm n,(cd e.symm _ n).symm.trans (ac e.symm hn)⟩,
    aU.ext (e.apply_symm_apply y.val)⟩
private theorem fz (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) (a : E) {M N : Type u} [aD M] [Module (ae k Q) M]
 [aD N] [Module (ae k Q) N] (e : M ≃ₗ[ae k Q] N) :
 Module.finrank k (bK k Q a M)=Module.finrank k (bK k Q a N):=by
 rw[← gi k Q a e];exact a8 ((dd k Q e).submoduleMap (bK k Q a M))
private theorem gK (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) (a b : E) {M N : Type u} [aD M] [Module (ae k Q) M]
 [aD N] [Module (ae k Q) N] (e : M ≃ₗ[ae k Q] N) : Module.finrank k ↥(bK k Q a M⊔bK k Q b M) =
 Module.finrank k ↥(bK k Q a N⊔bK k Q b N):=by
 have hm:(bK k Q a M⊔bK k Q b M).map (dd k Q e).toLinearMap =bK k Q a N⊔bK k Q b N:=by
  rw[Submodule.map_sup,gi,gi]
 rw[← hm];exact a8 ((dd k Q e).submoduleMap (bK k Q a M⊔bK k Q b M))
private theorem eD (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V] (Q : aA V E) (M : Type u) [aD M]
 [Module (ae k Q) M] [Module.Finite k (aU k Q M)] :
 Module.finrank k (aU k Q M) = ∑ v:V,Module.finrank k (bb k Q v M):=by
 let e:aU k Q M≃ₗ[k]∀ v:V,bb k Q v M:=
  {toFun:=fun x v=>⟨⟨aE k Q v•x.val⟩,by
    change aE k Q v•(aE k Q v•x.val)=aE k Q v•x.val;rw[← mul_smul,a9,if_pos rfl]⟩
   invFun:=fun f=>∑ v:V,(f v).1
   map_add':=fun x y=>ay fun v=>aK (aU.ext (b1 _ x.val y.val))
   map_smul':=fun c x=>ay fun v=>aK (aU.ext (by
    change aE k Q v•(aF k (ae k Q) c•x.val) =aF k (ae k Q) c•(aE k Q v•x.val)
    rw[← mul_smul,← mul_smul,Algebra.commutes]))
   left_inv:=fun x=>aU.ext (by
    have hs:(∑ v:V,(⟨aE k Q v•x.val⟩:aU k Q M)).val =∑ v:V,aE k Q v•x.val:=map_sum (d1 k Q M) _ c3
    rw[hs,← Finset.sum_smul,gt,one_smul])
   right_inv:=fun f=>ay fun v=>aK (aU.ext (by
    have hs:(∑ w:V,(f w).1).val=∑ w:V,(f w).1.val:=map_sum (d1 k Q M) _ c3
    change aE k Q v•(∑ w:V,(f w).1).val=(f v).1.val;rw[hs,Finset.smul_sum]
    refine(az v (fun w _ hw=>?_) (fun h=>absurd (aI v) h)).trans (f v).2
    have rt:aE k Q w•(f w).1.val=(f w).1.val:=(f w).2
    rw[← rt,← mul_smul,a9,if_neg hw.symm,zero_smul]))}
 exact(a8 e).trans (Module.finrank_pi_fintype k)
private theorem dA (k : Type u) [aY k] {V E : Type u} [aH V]
 (Q : aA V E) (v : V) {ι : Type} [a5 ι] (F : ι → Type u)
 [∀ i, aD (F i)] [∀ i, Module (ae k Q) (F i)] [∀ i, Module.Finite k (aU k Q (F i))] :
 Module.finrank k (bb k Q v (∀ i,F i)) =∑ i : ι,Module.finrank k (bb k Q v (F i)):=by
 let e:bb k Q v (∀ i,F i)≃ₗ[k]∀ i,bb k Q v (F i):=
  {toFun:=fun x i=>⟨⟨x.1.val i⟩,aS x.2 i⟩,invFun:=fun f=>⟨⟨fun i=>(f i).1.val⟩,ay fun i=>(f i).2⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 exact(a8 e).trans (Module.finrank_pi_fintype k)
private theorem cq (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) (a : E) {ι : Type} [a5 ι] (F : ι → Type u)
 [∀ i, aD (F i)] [∀ i, Module (ae k Q) (F i)] [∀ i, Module.Finite k (aU k Q (F i))] :
 Module.finrank k (bK k Q a (∀ i,F i)) =∑ i : ι,Module.finrank k (bK k Q a (F i)):=by
 let e:bK k Q a (∀ i,F i)≃ₗ[k]∀ i,bK k Q a (F i):=
  {toFun:=fun x i=>⟨⟨x.1.val i⟩,by
    rcases x.2 with⟨m,hm⟩;exact⟨m i,aS hm i⟩⟩
   invFun:=fun f=>⟨⟨fun i=>(f i).1.val⟩,⟨fun i=>bj (f i).2,ay fun i=>a6 (f i).2⟩⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 exact(a8 e).trans (Module.finrank_pi_fintype k)
private theorem ga (k : Type u) [aY k] {V E : Type u} [aH E]
 (Q : aA V E) (a b : E) {ι : Type} [a5 ι] (F : ι → Type u)
 [∀ i, aD (F i)] [∀ i, Module (ae k Q) (F i)] [∀ i, Module.Finite k (aU k Q (F i))] :
 Module.finrank k ↥(bK k Q a (∀ i,F i)⊔bK k Q b (∀ i,F i)) =
 ∑ i : ι,Module.finrank k ↥(bK k Q a (F i)⊔bK k Q b (F i)):=by
 have gY:∀(z:aU k Q (∀ i,F i)),z∈bK k Q a (∀ i,F i)⊔bK k Q b (∀ i,F i) ↔
    ∀ i,(⟨z.val i⟩:aU k Q (F i))∈bK k Q a (F i)⊔bK k Q b (F i):=by
  intro z;refine⟨fun hz i=>?_,fun hz=>?_⟩
  · rcases Submodule.mem_sup.mp hz with⟨u,⟨ma,hma⟩,w,⟨mb,hmb⟩,huw⟩
    refine Submodule.mem_sup.mpr ⟨⟨u.val i⟩,⟨ma i,aS hma i⟩,
     ⟨w.val i⟩,⟨mb i,aS hmb i⟩,aU.ext (aS (ac aU.val huw) i)⟩
  · have m0:∀ i,∃(ma mb:F i),aW k Q a•ma+aW k Q b•mb=z.val i:=fun i=>by
     rcases Submodule.mem_sup.mp (hz i) with⟨u,⟨ma,hma⟩,w,⟨mb,hmb⟩,huw⟩
     exact⟨ma,mb,(a7 (· + ·) hma hmb).trans (ac aU.val huw)⟩
    refine Submodule.mem_sup.mpr ⟨⟨fun i=>aW k Q a•bj (m0 i)⟩,⟨fun i=>bj (m0 i),rfl⟩,
     ⟨fun i=>aW k Q b•bj (a6 (m0 i))⟩,
     ⟨fun i=>bj (a6 (m0 i)),rfl⟩,
     aU.ext (ay fun i=>a6 (a6 (m0 i)))⟩
 let e : ↥(bK k Q a (∀ i,F i)⊔bK k Q b (∀ i,F i))≃ₗ[k] ∀ i,↥(bK k Q a (F i)⊔bK k Q b (F i)):=
  {toFun:=fun x i=>⟨⟨x.1.val i⟩,(gY x.1).mp x.2 i⟩
   invFun:=fun f=>⟨⟨fun i=>(f i).1.val⟩,(gY _).mpr fun i=>(f i).2⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 exact(a8 e).trans (Module.finrank_pi_fintype k)
private noncomputable def ja (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (C : bf Q) : aU k Q (C.m k) ≃ₗ[k] (C.ix → k) where
 toFun x:=x.val
 invFun f:=⟨f⟩
 map_add' _ _:=rfl
 map_smul' c x:=ay fun i=>aS (b4 (ae k Q) c x.val) i
 left_inv _:=rfl
 right_inv _:=rfl
private instance jo (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) :
 Module.Finite k (aU k Q (C.m k)):=by
 let _:=C.fin;exact ca (ja k C).symm
private theorem gU (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) :
 Module.Finite (ae k Q) (C.m k):=by
 let _:=C.fin;let _:=C.dec;classical
 refine⟨⟨Finset.univ.image (fun i:C.ix=>(Pi.single i 1:C.ix→k)),eq_top_iff.mpr fun f _=>?_⟩⟩
 have hf:f=∑ i:C.ix,algebraMap k (ae k Q) (f i)•(Pi.single i 1:C.ix→k):=ay fun j=>by
   have hs:(∑ i:C.ix,aF k (ae k Q) (f i)•(Pi.single i 1:C.ix→k)) j =
     ∑ i:C.ix,(f i)*(Pi.single (M:=fun _:C.ix=>k) i 1 j):=by
    rw[Finset.sum_apply];exact aJ rfl fun i _=>aS (b4 (ae k Q) (f i) (Pi.single i 1)) j
   rw[hs,az j (fun i _ hi=>by rw[Pi.single_eq_of_ne hi.symm,mul_zero])
    (fun h=>absurd (aI j) h),aG,bQ]
 rw[hf]
 exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _
  (Submodule.subset_span (Finset.mem_image_of_mem _ (aI i)))
private theorem dk (k : Type u) [aY k] {V E : Type u} [aH V]
 [a5 E] {Q : aA V E} (C : bf Q) (v : V) : let _:=C.fin;Module.finrank k (bb k Q v (C.m k)) =
 Fintype.card {i:C.ix//C.dg i=v}:=by
 let _:=C.fin;let e:bb k Q v (C.m k)≃ₗ[k]({i:C.ix//C.dg i=v}→k):=
  {toFun:=fun x i=>x.1.val i.1
   invFun:=fun g=>⟨⟨fun i=>if h:C.dg i=v then g ⟨i,h⟩ else 0⟩,ay fun i=>(C.vs k v _ i).trans (by
     by_cases h:C.dg i=v
     · exact aw h
     · rw[if_neg h];change(0:k)=if h:C.dg i=v then g ⟨i,h⟩ else 0;rw[dif_neg h])⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun c x=>ay fun i=>aS (b4 (ae k Q) c x.1.val) i.1
   left_inv:=fun x=>aK (aU.ext (ay fun i=>by
    change(if h:C.dg i=v then x.1.val i else 0)=x.1.val i;by_cases h:C.dg i=v
    · exact dif_pos h
    · rw[dif_neg h];exact((aS x.2 i).symm.trans ((C.vs k v x.1.val i).trans (am h))).symm))
   right_inv:=fun g=>ay fun i=>dif_pos i.2}
 exact(a8 e).trans (Module.finrank_pi k)
private theorem fT {k : Type u} [aY k] {X : Type u} [aD X]
 [Module k X] (S : cc k X) (v : X) (hv0 : v ≠ 0) (mP : v ∈ S)
 (jL : ∀ x ∈ S, ∃ c : k, c • v = x) : Module.finrank k S = 1 := by
 let e:k≃ₗ[k]S:=
  {toFun:=fun c=>⟨c•v,S.smul_mem c mP⟩,invFun:=fun x=>bj (jL x.1 x.2)
   map_add':=fun a b=>aK (da a b v)
   map_smul':=fun a b=>aK (bq a b v)
   left_inv:=fun c=>by
    have hc:bj (jL (c•v) (S.smul_mem c mP))•v=c•v:=a6 (jL (c•v) (S.smul_mem c mP));by_contra hne
    exact hv0 ((smul_eq_zero.mp (sub_smul _ c v ▸ sub_eq_zero.mpr hc)).resolve_left
     (sub_ne_zero.mpr hne))
   right_inv:=fun x=>aK (a6 (jL x.1 x.2))}
 exact(a8 e.symm).trans (Module.finrank_self k)
private theorem bT (k : Type u) [aY k] {V E : Type u} [a5 E] [aH E] {Q : aA V E} (C : bf Q) (a : E)
 (h0 : ∀ x : C.ix, C.sp a x = none) : Module.finrank k (bK k Q a (C.m k))=0:=by
 let _:=C.fin;have lR:bK k Q a (C.m k)=⊥:=eq_bot_iff.mpr fun z ⟨m,hm⟩=>
  (Submodule.mem_bot k).mpr (aU.ext (hm.symm.trans (ay fun y=>(C.as k a m y).trans (aq fun x _=>by
    rw[h0 x];exact am fun hc=>nomatch hc))))
 rw[lR];exact finrank_bot k _
private theorem ej (k : Type u) [aY k] {V E : Type u} [a5 E]
 [aH E] {Q : aA V E} (C : bf Q) (a : E) (bx dG : C.ix)
 (hst : C.sp a bx = some dG) (nZ : ∀ x y, C.sp a x = some y → y = dG) :
 Module.finrank k (bK k Q a (C.m k))=1:=by
 let _:=C.fin;let _:=C.dec;let v:aU k Q (C.m k):=⟨Pi.single dG 1⟩;have hv0:v≠0:=fun hc=>dl (by
  have h:=aS (ac aU.val hc) dG;exact(Pi.single_eq_same (M:=fun _:C.ix=>k) dG (1:k)).symm.trans h)
 have mP:v∈bK k Q a (C.m k):=⟨Pi.single bx 1,ay fun y=>by
  refine(C.as k a (Pi.single bx 1) y).trans ?_
  refine(az bx (fun x _ hx=>?_) (fun h=>absurd (aI bx) h)).trans ?_
  · rw[Pi.single_eq_of_ne (M:=fun _:C.ix=>k) hx];split_ifs<;>rfl
  · rw[hst,Pi.single_eq_same (M:=fun _:C.ix=>k) bx];by_cases hy:y=dG
    · rw[hy];exact(aw rfl).trans (Pi.single_eq_same (M:=fun _:C.ix=>k) dG 1).symm
    · exact(am fun hc=>hy (bg hc).symm).trans (Pi.single_eq_of_ne (M:=fun _:C.ix=>k) hy 1).symm⟩
 refine fT _ v hv0 mP fun z ⟨m,hm⟩=>⟨z.val dG,aU.ext (ay fun y=>?_)⟩
 have hL:(z.val dG•v).val y=z.val dG*(Pi.single (M:=fun _:C.ix=>k) dG 1 y):=
  aS (b4 (ae k Q) (z.val dG) v.val) y
 rw[hL];by_cases hy:y=dG
 · rw[hy,Pi.single_eq_same,mul_one]
 · have pB:(aW k Q a•m) y=z.val y:=aS hm y;rw[Pi.single_eq_of_ne hy,mul_zero,← pB]
   exact((C.as k a m y).trans (aq fun x _=>am fun hc=>hy (nZ x y hc))).symm
private theorem ec (k : Type u) [aY k] {V E : Type u} [a5 E]
 [aH E] {Q : aA V E} (C : bf Q) (a b : E) (ha : ∀ x, C.sp a x = none) (hb : ∀ x, C.sp b x = none) :
 Module.finrank k ↥(bK k Q a (C.m k)⊔bK k Q b (C.m k))=0:=by
 let _:=C.fin
 have hsub:∀ c:E,(∀ x,C.sp c x=none)→bK k Q c (C.m k)=⊥:=fun c hc=>eq_bot_iff.mpr fun z ⟨m,hm⟩=>
   (Submodule.mem_bot k).mpr (aU.ext (hm.symm.trans (ay fun y=>
    (C.as k c m y).trans (aq fun x _=>by rw[hc x];exact am fun h=>nomatch h))))
 rw[hsub a ha,hsub b hb,bot_sup_eq];exact finrank_bot k _
private theorem eO (k : Type u) [aY k] {V E : Type u} [a5 E]
 [aH E] {Q : aA V E} (C : bf Q) (a b : E) (dG : C.ix)
 (hex : (∃ bx, C.sp a bx = some dG) ∨ (∃ bx, C.sp b bx = some dG))
 (ha : ∀ x y, C.sp a x = some y → y = dG) (hb : ∀ x y, C.sp b x = some y → y = dG) :
 Module.finrank k ↥(bK k Q a (C.m k)⊔bK k Q b (C.m k))=1:=by
 let _:=C.fin;let _:=C.dec;let v:aU k Q (C.m k):=⟨Pi.single dG 1⟩;have hv0:v≠0:=fun hc=>dl (by
  have h:=aS (ac aU.val hc) dG;exact(Pi.single_eq_same (M:=fun _:C.ix=>k) dG (1:k)).symm.trans h)
 have q5:∀ c bx,C.sp c bx=some dG→v∈bK k Q c (C.m k):=fun c bx hst=>
  ⟨Pi.single bx 1,ay fun y=>(C.as k c (Pi.single bx 1) y).trans ((az bx (fun x _ hx=>by
     rw[Pi.single_eq_of_ne (M:=fun _:C.ix=>k) hx];split_ifs<;>rfl)
    (fun h=>absurd (aI bx) h)).trans (by
     rw[hst,Pi.single_eq_same (M:=fun _:C.ix=>k) bx];by_cases hy:y=dG
     · rw[hy];exact(aw rfl).trans (Pi.single_eq_same (M:=fun _:C.ix=>k) dG 1).symm
     · exact(am fun hc=>hy (bg hc).symm).trans (Pi.single_eq_of_ne (M:=fun _:C.ix=>k) hy 1).symm))⟩
 have mP:v∈bK k Q a (C.m k)⊔bK k Q b (C.m k):=by
  rcases hex with⟨bx,j7⟩|⟨bx,j7⟩
  · exact Submodule.mem_sup_left (q5 a bx j7)
  · exact Submodule.mem_sup_right (q5 b bx j7)
 refine fT _ v hv0 mP fun z hz=>⟨z.val dG,aU.ext (ay fun y=>?_)⟩
 have hL:(z.val dG•v).val y=z.val dG*(Pi.single (M:=fun _:C.ix=>k) dG 1 y):=
  aS (b4 (ae k Q) (z.val dG) v.val) y
 rw[hL];by_cases hy:y=dG
 · rw[hy,Pi.single_eq_same,mul_one]
 · rw[Pi.single_eq_of_ne hy,mul_zero];rcases Submodule.mem_sup.mp hz with⟨u,⟨ma,hma⟩,w,⟨mb,hmb⟩,huw⟩
   have qZ:u.val y=0:=(show(aW k Q a•ma) y=u.val y from aS hma y).symm.trans ((C.as k a ma y).trans
     (aq fun x _=>am fun hc=>hy (ha x y hc)))
   have hw0:w.val y=0:=(show(aW k Q b•mb) y=w.val y from aS hmb y).symm.trans ((C.as k b mb y).trans
     (aq fun x _=>am fun hc=>hy (hb x y hc)))
   exact((aS (ac aU.val huw) y).symm.trans ((a7 (· + ·) qZ hw0).trans (a3 0))).symm
private def aO {aa ad : ℕ} (ak al : ℕ) (I : a1 aa ad) (v : Fin (aa + ad + 2)) : ℕ :=
 match I with
 | .proj w=>
  if v.1=0 then(if w.1=0 then 1+ak else 0)
  else if v.1=aa+ad+1 then (if w.1=aa+ad+1 then 1+al else if w.1=aa+ad then 1 else 0)
  else if v.1=aa then (if w.1=aa∨w.1=aa-1∨w.1=aa+1 then 1 else 0)
  else if v.1=aa+1 then(if w.1=aa+1 then 1 else 0)
  else if v.1=w.1∨v.1=w.1+1 then 1 else 0
 | .cS i=>if v.1=i.1+1 then 1 else 0
 | .tM=>if v.1=0 then 1+ak else 0
 | .sQ=>if v.1=aa+1∨v.1=aa+2 then 1 else 0
 | .aM=>if v.1=aa-1∨v.1=aa∨v.1=aa+1∨v.1=aa+2 then 1 else 0
private theorem dY (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (I : a1 aa ad) (v : Fin (aa + ad + 2)) :
 Module.finrank k (bb k (chainQuiver aa ad ak al) ⟨v⟩ (aR k ak al aQ aV I)) =aO ak al I v:=by
 let Q:=chainQuiver.{u} aa ad ak al;let C:=bv.{u} ak al aQ aV I;let _:=C.fin;let _:=C.dec
 have iO:∀(α : Type u) [a5 α],fp α→Fintype.card α=0:=fun α _ _=>Fintype.card_eq_zero
 have iM:∀(α : Type u) [a5 α] (a : α),(∀ b,b=a)→Fintype.card α=1:=
  fun α _ a ha=>@Fintype.card_unique α ⟨⟨a⟩,ha⟩ _
 rw[dk k C ⟨v⟩]
 have hvEq:∀{m n : ℕ} {hm:m<aa+ad+2} {hn:n<aa+ad+2},((⟨⟨m,hm⟩⟩:aN aa ad)=⟨⟨n,hn⟩⟩)↔m=n:=
  ⟨fun h=>ac (fun z:aN aa ad=>z.down.1) h,fun h=>bl _ _ (aX h)⟩
 cases I with
 | proj w=>
  dsimp only[C,bv,aO];let S:={i:(ao Q ⟨w⟩).ix//(ao Q ⟨w⟩).dg i=⟨v⟩}
  let A0:={a:ChainArr.{u} aa ad ak al//Q.src a=⟨w⟩∧Q.tgt a=⟨v⟩}
  have hsplit:Fintype.card S=(if w.1=v.1 then 1 else 0)+Fintype.card A0:=by
   classical
   let e:S≃{u:PUnit.{u+1}//w.1=v.1}⊕A0:=
    {toFun:=fun⟨x,hx⟩=>match x with
      | Sum.inl u=>ai ⟨u,hvEq.mp hx⟩
      | Sum.inr ⟨a,hs⟩=>aj ⟨a,hs,hx⟩
     invFun:=fun z=>match z with
      | Sum.inl ⟨u,h⟩=>⟨ai u,hvEq.mpr h⟩
      | Sum.inr ⟨a,hs,ht⟩=>⟨aj ⟨a,hs⟩,ht⟩
     left_inv:=fun⟨x,_⟩=>by cases x<;>rfl
     right_inv:=fun z=>by rcases z with⟨_,_⟩|⟨_,_,_⟩<;>rfl}
   rw[Fintype.card_congr e,Fintype.card_sum];congr 1;by_cases h:w.1=v.1
   · rw[if_pos h];exact iM _ ⟨af,h⟩ fun⟨⟨⟩,_⟩=>rfl
   · rw[if_neg h];exact iO _ ⟨fun⟨_,h'⟩=>h h'⟩
  change Fintype.card S=_;rw[hsplit]
  have hst:∀{a:ChainArr.{u} aa ad ak al},Q.src a=⟨w⟩→Q.tgt a=⟨v⟩ →
    match a with
    | .leftLoop _=>0=w.1∧0=v.1
    | .leftStep i=>i.1=w.1∧i.1+1=v.1∧i.1<aa
    | .bridge=>aa+1=w.1∧aa=v.1
    | .rightStep j=>aa+j.1+1=w.1∧aa+j.1+2=v.1∧j.1<ad
    | .rightLoop _=>aa+ad+1=w.1∧aa+ad+1=v.1:=fun{a} hs ht=>by
   cases a with
   | leftLoop _|bridge|rightLoop _=>exact⟨hvEq.mp hs,hvEq.mp ht⟩
   | leftStep i=>exact⟨hvEq.mp hs,hvEq.mp ht,i.2⟩
   | rightStep j=>exact⟨hvEq.mp hs,hvEq.mp ht,j.2⟩
  have kt:(¬(w.1=0∧v.1=0))→(¬(w.1<aa∧v.1=w.1+1)) →
    (¬(w.1=aa+1∧v.1=aa))→(¬(aa+1≤w.1∧w.1≤aa+ad∧v.1=w.1+1)) →
    (¬(w.1=aa+ad+1∧v.1=aa+ad+1))→Fintype.card A0=0:=
   fun g1 g2 g3 g4 g5=>iO _ ⟨fun⟨a,hs,ht⟩=>by have h:=hst hs ht;cases a<;>(dsimp only at h;omega)⟩
  have mG:∀(a:ChainArr.{u} aa ad ak al) (hs:Q.src a=⟨w⟩) (ht:Q.tgt a=⟨v⟩),
    (∀ b,Q.src b=⟨w⟩→Q.tgt b=⟨v⟩→b=a)→Fintype.card A0=1:=
   fun a hs ht hu=>iM _ ⟨a,hs,ht⟩ fun⟨b,bs,bt⟩=>aK (hu b bs bt)
  by_cases hv0:v.1=0
  · rw[if_pos hv0];by_cases hw0:w.1=0
    · rw[if_pos hw0,if_pos (hw0.trans hv0.symm)];let eL:A0≃Fin ak:=
       {toFun:=fun⟨a,hs,ht⟩=>match a,hs,ht with
         | .leftLoop r,_,_=>r
         | .leftStep _,_,ht=>absurd (hvEq.mp ht) (by omega)
         | .bridge,hs,_|.rightStep _,hs,_|.rightLoop _,hs,_=>
          absurd (hvEq.mp hs) (by omega)
        invFun:=fun r=>⟨.leftLoop r,hvEq.mpr hw0.symm,hvEq.mpr hv0.symm⟩
        left_inv:=fun⟨a,hs,ht⟩=>by
         have h:=hst hs ht
         cases a with|leftLoop _=>rfl|_=>dsimp only at h;omega
        right_inv:=fun _=>rfl}
      exact ac (1 + ·) ((Fintype.card_congr eL).trans (bM ak))
    · rw[if_neg hw0,if_neg (by omega),zero_add]
      exact kt (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw[if_neg hv0];by_cases hvN:v.1=aa+ad+1
    · rw[if_pos hvN];by_cases hwN:w.1=aa+ad+1
      · rw[if_pos hwN,if_pos (hwN.trans hvN.symm)];let eR:A0≃Fin al:=
         {toFun:=fun⟨a,hs,_⟩=>match a,hs with
           | .rightLoop r,_=>r
           | .leftLoop _,hs|.leftStep _,hs|.bridge,hs|.rightStep _,hs=>
            absurd (hvEq.mp hs) (by omega)
          invFun:=fun r=>⟨.rightLoop r,hvEq.mpr hwN.symm,hvEq.mpr hvN.symm⟩
          left_inv:=fun⟨a,hs,ht⟩=>by
           have h:=hst hs ht
           cases a with|rightLoop _=>rfl|_=>dsimp only at h;omega
          right_inv:=fun _=>rfl}
        exact ac (1 + ·) ((Fintype.card_congr eR).trans (bM al))
      · rw[if_neg hwN,if_neg (by omega),zero_add]
        by_cases rc:w.1=aa+ad
        · rw[if_pos rc];exact mG (.rightStep ⟨ad-1,by omega⟩)
           (hvEq.mpr (show aa+(ad-1)+1=w.1 by omega))
           (hvEq.mpr (show aa+(ad-1)+2=v.1 by omega))
           fun b bs bt=>by
            have h:=hst bs bt
            cases b with
            | rightStep j=>
             dsimp only at h;exact ac dh (aX (show j.1=ad-1 by omega))
            | _=>dsimp only at h;omega
        · rw[if_neg rc];exact kt (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw[if_neg hvN];by_cases hvd:v.1=aa
      · rw[if_pos hvd];by_cases hwd:w.1=aa
        · rw[aw (Or.inl hwd),aw (hwd.trans hvd.symm),
           kt (by omega) (by omega) (by omega) (by omega) (by omega)]
        · rw[if_neg (show w.1≠v.1 by omega),zero_add]
          by_cases hwL:w.1=aa-1
          · rw[if_pos (Or.inr (Or.inl hwL))]
            exact mG (.leftStep ⟨aa-1,by omega⟩) (hvEq.mpr hwL.symm)
             (hvEq.mpr (show aa-1+1=v.1 by omega)) fun b bs bt=>by
              have h:=hst bs bt
              cases b with
              | leftStep i=>
               dsimp only at h;exact ac ce (aX (show i.1=aa-1 by omega))
              | _=>dsimp only at h;omega
          · by_cases hwR:w.1=aa+1
            · rw[if_pos (Or.inr (Or.inr hwR))]
              exact mG .bridge (hvEq.mpr hwR.symm) (hvEq.mpr hvd.symm) fun b bs bt=>by
               have h:=hst bs bt
               cases b with|bridge=>rfl|_=>dsimp only at h;omega
            · rw[if_neg (by omega)]
              exact kt (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw[if_neg hvd];by_cases hvs:v.1=aa+1
        · rw[if_pos hvs,kt (by omega) (by omega) (by omega) (by omega) (by omega),add_zero]
          by_cases hws:w.1=aa+1
          · rw[if_pos (hws.trans hvs.symm),if_pos hws]
          · rw[if_neg (by omega),if_neg hws]
        · rw[if_neg hvs];by_cases hvw:v.1=w.1
          · rw[aw (Or.inl hvw),aw hvw.symm,
             kt (by omega) (by omega) (by omega) (by omega) (by omega)]
          · rw[if_neg (Ne.symm hvw),zero_add];by_cases hv1:v.1=w.1+1
            · rw[if_pos (Or.inr hv1)];by_cases sd:w.1<aa
              · exact mG (.leftStep ⟨w.1,sd⟩) rfl (hvEq.mpr hv1.symm) fun b bs bt=>by
                 have h:=hst bs bt
                 cases b with
                 | leftStep i=>dsimp only at h;exact ac ce (aX h.1)
                 | _=>dsimp only at h;omega
              · exact mG (.rightStep ⟨w.1-aa-1,by omega⟩)
                 (hvEq.mpr (show aa+(w.1-aa-1)+1=w.1 by omega))
                 (hvEq.mpr (show aa+(w.1-aa-1)+2=v.1 by omega))
                 fun b bs bt=>by
                  have h:=hst bs bt
                  cases b with
                  | rightStep j=>
                   dsimp only at h;exact ac dh (aX (show j.1=w.1-aa-1 by omega))
                  | _=>dsimp only at h;omega
            · rw[if_neg (by omega)]
              exact kt (by omega) (by omega) (by omega) (by omega) (by omega)
 | cS i=>
  dsimp only[C,bv,bN,aO,bd];by_cases h:v.1=i.1+1
  · rw[if_pos h];exact iM _ ⟨af,hvEq.mpr h.symm⟩ fun⟨⟨⟩,_⟩=>rfl
  · rw[if_neg h];exact iO _ ⟨fun⟨⟨⟩,hx⟩=>h (hvEq.mp hx).symm⟩
 | tM=>
  dsimp only[C,bv,bX,aO,bd];by_cases h:v.1=0
  · rw[if_pos h]
    let eqv:{i:ULift.{u} (PUnit.{1}⊕Fin ak)//(bd 0 (by omega):aN aa ad)=⟨v⟩} ≃
      PUnit.{1}⊕Fin ak:=
     {toFun:=fun⟨⟨x⟩,_⟩=>x,invFun:=fun x=>⟨⟨x⟩,hvEq.mpr h.symm⟩,left_inv:=fun⟨⟨_⟩,_⟩=>rfl
      right_inv:=fun _=>rfl}
    exact(Fintype.card_congr eqv).trans
      ((@Fintype.card_sum PUnit.{1} _ _ _).trans (ac (1 + ·) (bM _)))
  · rw[if_neg h];exact iO _ ⟨fun⟨_,hx⟩=>h (hvEq.mp hx).symm⟩
 | sQ=>
  dsimp only[C,bv,cw,aO];by_cases h1:v.1=aa+1
  · rw[if_pos (Or.inl h1)];refine iM _ ⟨⟨0⟩,hvEq.mpr h1.symm⟩ fun⟨⟨⟨n,hn⟩⟩,hx⟩=>?_
    match n with
    | 0=>rfl
    | 1=>exfalso;have:=hvEq.mp hx;omega
    | _+2=>omega
  · by_cases h2:v.1=aa+2
    · rw[if_pos (Or.inr h2)];refine iM _ ⟨⟨⟨1,by omega⟩⟩,hvEq.mpr (by omega)⟩ fun⟨⟨⟨n,hn⟩⟩,hx⟩=>?_
      match n with
      | 0=>exfalso;have:=hvEq.mp hx;omega
      | 1=>rfl
      | _+2=>omega
    · rw[if_neg (by omega)]
      refine iO _ ⟨fun⟨⟨⟨n,hn⟩⟩,hx⟩=>?_⟩
      match n with
      | 0 | 1=>have:=hvEq.mp hx;omega
      | _+2=>omega
 | aM=>
  dsimp only[C,bv,cu,aO]
  have kF:∀(t:Fin 4),(match t.1 with | 0=>aa-1 | 1=>aa | 2=>aa+1|_=>aa+2)=v.1 →
    Fintype.card {i:(cu aa ad ak al aQ aV).ix//(cu aa ad ak al aQ aV).dg i=⟨v⟩}=1:=fun t ht=>by
   have qM:(cu aa ad ak al aQ aV).dg ⟨t⟩=⟨v⟩:=by
    rcases t with⟨n,hn⟩
    match n with
    | 0 | 1 | 2=>exact hvEq.mpr ht
    | m+3=>(have:m=0:=by omega);subst m;exact hvEq.mpr ht
   refine iM _ ⟨⟨t⟩,qM⟩ fun⟨⟨⟨n,hn⟩⟩,hx⟩=>?_
   apply aK;apply bl;apply aX
   rcases t with⟨tn,htn⟩
   have hne:∀(a b : ℕ),a<4→b<4→a≠b →
     (if a=0 then aa-1 else if a=1 then aa else if a=2 then aa+1 else aa+2) ≠
      (if b=0 then aa-1 else if b=1 then aa else if b=2 then aa+1 else aa+2):=by
    intro a b _ _ _;have:=aQ;split_ifs<;>omega
   have hx':(if n=0 then aa-1 else if n=1 then aa else if n=2 then aa+1 else aa+2)= v.1:=by
    match n with | 0 | 1 | 2|_+3=>exact hvEq.mp hx
   have ht':(if tn=0 then aa-1 else if tn=1 then aa else if tn=2 then aa+1 else aa+2)=v.1:=by
    dsimp only at ht;match tn with | 0 | 1 | 2|_+3=>exact ht
   by_contra j6;exact hne n tn hn htn j6 (hx'.trans ht'.symm)
  by_cases h0:v.1=aa-1
  · rw[if_pos (Or.inl h0)];exact kF 0 h0.symm
  · by_cases h1:v.1=aa
    · rw[if_pos (Or.inr (Or.inl h1))];exact kF 1 h1.symm
    · by_cases h2:v.1=aa+1
      · rw[if_pos (Or.inr (Or.inr (Or.inl h2)))];exact kF 2 h2.symm
      · by_cases h3:v.1=aa+2
        · rw[if_pos (Or.inr (Or.inr (Or.inr h3)))];exact kF 3 h3.symm
        · rw[if_neg (by omega)]
          refine iO _ ⟨fun⟨⟨⟨n,hn⟩⟩,hx⟩=>?_⟩
          have hx':=hvEq.mp hx;match n with
          | 0 | 1 | 2 | 3=>dsimp [cu,bd]at hx';omega
          | _+4=>omega
private theorem cY (k : Type u) [aY k] {V E : Type u} [aH V]
 [a5 E] [aH E] (Q : aA V E) (w : V) (a : E) :
 Module.finrank k (bK k Q a (aC k Q w))=if Q.src a=w then 1 else 0:=by
 by_cases h:Q.src a=w
 · rw[if_pos h];refine ej k (ao Q w) a (ai af) (aj ⟨a,h⟩) (dif_pos h) fun x y hst=>?_
   cases x with
   | inl u=>
    have h':(if h:Q.src a=w then some (aj ⟨a,h⟩:(ao Q w).ix) else none) =some y:=hst
    rw[dif_pos h]at h';exact(bg h').symm
   | inr _=>cases hst
 · rw[if_neg h];refine bT k (ao Q w) a fun x=>?_
   cases x with
   | inl u=>exact dif_neg h
   | inr _=>rfl
private theorem cZ (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) (I : a1 aa ad) :
 let Q:=chainQuiver aa ad ak al;let M:=aR k ak al aQ aV I
 let aL:ChainArr.{u} aa ad ak al:=.leftStep ⟨aa-1,by omega⟩
 (∀ i:Fin aa,Module.finrank k (bK k Q (.leftStep i) M) =
 (if I=.proj ⟨i.1,by omega⟩ then 1 else 0) +(if i.1=aa-1∧I=.aM then 1 else 0)) ∧
 Module.finrank k (bK k Q .bridge M) =
 (if I=.proj ⟨aa+1,by omega⟩ then 1 else 0)+(if I=.aM then 1 else 0) ∧
 Module.finrank k ↥(bK k Q aL M⊔bK k Q .bridge M) =(if I=.proj ⟨aa-1,by omega⟩ then 1 else 0) +
 (if I=.proj ⟨aa+1,by omega⟩ then 1 else 0)+(if I=.aM then 1 else 0) ∧
 Module.finrank k (bK k Q (.leftLoop ⟨0,b3⟩) M) =
 (if I=.proj ⟨0,by omega⟩ then 1 else 0)+(if I=.tM then 1 else 0) ∧
 Module.finrank k (bK k Q (.rightLoop ⟨0,b2⟩) M) =(if I=.proj ⟨aa+ad+1,by omega⟩ then 1 else 0) ∧
 (∀ j:Fin ad,1≤j.1→Module.finrank k (bK k Q (.rightStep j) M) =
 (if I=.proj ⟨aa+1+j.1,by omega⟩ then 1 else 0)):=by
 intro Q M aL
 have hpeq:∀{w:Fin (aa+ad+2)} {n : ℕ} {hn:n<aa+ad+2},((bd n hn:aN aa ad)=⟨w⟩)↔w.1=n:=
  ⟨fun h=>(ac (fun z:aN aa ad=>z.down.1) h).symm,fun h=>bl _ _ (aX h.symm)⟩
 have hpi:∀{w:Fin (aa+ad+2)} {n : ℕ} {hn:n<aa+ad+2},
   (a1.proj (aa:=aa) (ad:=ad) w=.proj ⟨n,hn⟩)↔w.1=n:=
  ⟨fun h=>by cases h;rfl,fun h=>ac a1.proj (aX h)⟩
 cases I with
 | proj w=>
  refine⟨fun i=>?_,?_,?_,?_,?_,fun j _=>?_⟩
  · refine(cY k Q ⟨w⟩ (.leftStep i)).trans ?_
    rw[if_neg (fun h:i.1=aa-1∧a1.proj w=.aM=>nomatch h.2),add_zero]
    exact if_congr (hpeq.trans hpi.symm) rfl rfl
  · refine(cY k Q ⟨w⟩ .bridge).trans ?_
    rw[if_neg (fun h:a1.proj w=.aM=>nomatch h),add_zero]
    exact if_congr (hpeq.trans hpi.symm) rfl rfl
  · have hsL:(Q.src aL=⟨w⟩)↔w.1=aa-1:=hpeq;have hsB:(Q.src .bridge=⟨w⟩)↔w.1=aa+1:=hpeq
    simp only[hpi,if_neg (show ¬ a1.proj w=.aM from fun h=>nomatch h),add_zero]
    by_cases hwL:w.1=aa-1
    · rw[if_pos hwL,if_neg (by omega),add_zero]
      have hs:Q.src aL=⟨w⟩:=hsL.mpr hwL;have sA:Q.src .bridge≠⟨w⟩:=fun hc=>by have:=hsB.mp hc;omega
      refine eO k (ao Q ⟨w⟩) aL .bridge (aj ⟨aL,hs⟩)
       (Or.inl ⟨ai af,dif_pos hs⟩) (fun x y h=>?_) (fun x y h=>?_)
      · cases x with
        | inl _=>
         have h':(if h:Q.src aL=⟨w⟩ then some (aj ⟨aL,h⟩:(ao Q ⟨w⟩).ix) else none)=some y:=h
         rw[dif_pos hs]at h';exact(bg h').symm
        | inr _=>cases h
      · cases x with
        | inl _=>
         have h':(if h:Q.src .bridge=⟨w⟩ then
           some (aj ⟨.bridge,h⟩:(ao Q ⟨w⟩).ix) else none)=some y:=h
         rw[dif_neg sA]at h';cases h'
        | inr _=>cases h
    · rw[if_neg hwL,zero_add];have m6:Q.src aL≠⟨w⟩:=fun hc=>hwL (hsL.mp hc);by_cases oZ:w.1=aa+1
      · rw[if_pos oZ];have hs:Q.src .bridge=⟨w⟩:=hsB.mpr oZ
        refine eO k (ao Q ⟨w⟩) aL .bridge (aj ⟨.bridge,hs⟩)
         (Or.inr ⟨ai af,dif_pos hs⟩) (fun x y h=>?_) (fun x y h=>?_)
        · cases x with
          | inl _=>
           have h':(if h:Q.src aL=⟨w⟩ then some (aj ⟨aL,h⟩:(ao Q ⟨w⟩).ix) else none)=some y:=h
           rw[dif_neg m6]at h';cases h'
          | inr _=>cases h
        · cases x with
          | inl _=>
           have h':(if h:Q.src .bridge=⟨w⟩ then
             some (aj ⟨.bridge,h⟩:(ao Q ⟨w⟩).ix) else none)=some y:=h
           rw[dif_pos hs]at h';exact(bg h').symm
          | inr _=>cases h
      · rw[if_neg oZ];have rG:Q.src .bridge≠⟨w⟩:=fun hc=>oZ (hsB.mp hc)
        refine ec k (ao Q ⟨w⟩) aL .bridge (fun x=>?_) (fun x=>?_)
        · cases x with|inl _=>exact dif_neg m6|inr _=>rfl
        · cases x with|inl _=>exact dif_neg rG|inr _=>rfl
  · refine(cY k Q ⟨w⟩ (.leftLoop ⟨0,b3⟩)).trans ?_
    rw[if_neg (fun h:a1.proj w=.tM=>nomatch h),add_zero]
    exact if_congr (hpeq.trans hpi.symm) rfl rfl
  · exact(cY k Q ⟨w⟩ (.rightLoop ⟨0,b2⟩)).trans (if_congr (hpeq.trans hpi.symm) rfl rfl)
  · exact(cY k Q ⟨w⟩ (.rightStep j)).trans
     (if_congr (hpeq.trans ((show w.1=aa+j.1+1↔w.1=aa+1+j.1 by omega).trans
      hpi.symm)) rfl rfl)
 | cS s=>
  let Cs:=bN Q (bd (s.1+1) (by omega))
  have hz:∀ a,Module.finrank k (bK k Q a (Cs.m k))=0:=fun a=>bT k Cs a (fun _=>rfl)
  refine⟨fun _=>(hz _).trans (by simp only[reduceCtorEq,if_false,and_false]),
   (hz _).trans (by simp only[reduceCtorEq,if_false]),
   (ec k Cs _ _ (fun _=>rfl) (fun _=>rfl)).trans (by simp only[reduceCtorEq,if_false]),
   (hz _).trans (by simp only[reduceCtorEq,if_false]),
   (hz _).trans (by simp only[reduceCtorEq,if_false]),
   fun _ _=>(hz _).trans (by simp only[reduceCtorEq,if_false])⟩
 | tM=>
  let Ct:=bX.{u} aa ad ak al
  have m6:∀(a:ChainArr.{u} aa ad ak al),(∀ r,a≠.leftLoop r) →
    Module.finrank k (bK k Q a (Ct.m k))=0:=
   fun a ha=>bT k Ct a fun⟨y⟩=>by
    cases a with
    | leftLoop r=>exact absurd rfl (ha r)
    | leftStep _|bridge|rightStep _|rightLoop _=>cases y<;>rfl
  refine⟨fun i=>(m6 (.leftStep i) fun _ h=>by cases h).trans
     (by simp only[reduceCtorEq,if_false,and_false]),
   (m6 .bridge fun _ h=>by cases h).trans (by simp only[reduceCtorEq,if_false]),
   (ec k Ct aL .bridge (fun⟨y⟩=>by cases y<;>rfl)
    (fun⟨y⟩=>by cases y<;>rfl)).trans (by simp only[reduceCtorEq,if_false]),
   (ej k Ct (.leftLoop ⟨0,b3⟩) ⟨ai af⟩ ⟨aj ⟨0,b3⟩⟩ rfl (by
     rintro⟨x⟩ y h;cases x with
     | inl _=>exact(bg h).symm
     | inr _=>cases h)).trans (by simp only[reduceCtorEq,if_false,if_true,zero_add]),
   (m6 (.rightLoop ⟨0,b2⟩) fun _ h=>by cases h).trans
    (by simp only[reduceCtorEq,if_false]),
   fun j _=>(m6 (.rightStep j) fun _ h=>by cases h).trans
    (by simp only[reduceCtorEq,if_false])⟩
 | sQ=>
  let Cq:=cw.{u} aa ad ak al
  have iy:∀(a:ChainArr.{u} aa ad ak al),
    (∀ j:Fin ad,j.1=0→a≠.rightStep j)→∀ x:Cq.ix,Cq.sp a x=none:=by
   intro a ha ⟨⟨n,hn⟩⟩;by_cases h0:n=0
   · subst h0
     cases a with
     | rightStep j=>
      dsimp only[Cq,cw];exact am (by rintro⟨hj,_⟩;exact ha j hj rfl)
     | leftLoop _|leftStep _|bridge|rightLoop _=>rfl
   · have h1:n=1:=by omega
     subst h1
     cases a with
     | rightStep j=>exact am (by rintro⟨_,h⟩;cases h)
     | leftLoop _|leftStep _|bridge|rightLoop _=>rfl
  refine⟨fun i=>(bT k Cq (.leftStep i) (iy _ fun _ _ h=>by cases h)).trans
     (by simp only[reduceCtorEq,if_false,and_false]),
   (bT k Cq .bridge (iy _ fun _ _ h=>by cases h)).trans
    (by simp only[reduceCtorEq,if_false]),
   (ec k Cq aL .bridge (iy _ fun _ _ h=>by dsimp only[aL]at h;cases h)
    (iy _ fun _ _ h=>by cases h)).trans (by simp only[reduceCtorEq,if_false]),
   (bT k Cq (.leftLoop ⟨0,b3⟩) (iy _ fun _ _ h=>by cases h)).trans
    (by simp only[reduceCtorEq,if_false]),
   (bT k Cq (.rightLoop ⟨0,b2⟩) (iy _ fun _ _ h=>by cases h)).trans
    (by simp only[reduceCtorEq,if_false]),
   fun j hj=>(bT k Cq (.rightStep j) (iy _ fun j' hj' h=>by
    have:=ChainArr.rightStep.inj h;subst this;omega)).trans
    (by simp only[reduceCtorEq,if_false])⟩
 | aM=>
  let C:=cu aa ad ak al aQ aV;have nX:∀ x y,C.sp aL x=some y→y=⟨1⟩:=by
   rintro⟨⟨n,_⟩⟩ y h;match n with
   | 0=>
    have h':(if aa-1=aa-1 then some (⟨1⟩:C.ix) else none)=some y:=h
    rw[if_pos rfl]at h';exact(bg h').symm
   | 1 | 2|_+3=>cases h
  have rp:∀ x y,C.sp .bridge x=some y→y=⟨1⟩:=by
   rintro⟨⟨n,_⟩⟩ y h;match n with
   | 2=>exact(bg h).symm
   | 0 | 1|_+3=>cases h
  refine⟨fun i=>?_,?_,?_,?_,?_,fun j hj=>?_⟩
  · simp only[reduceCtorEq,if_false,zero_add,and_true];by_cases hi:i.1=aa-1
    · rw[if_pos hi];have heq:ChainArr.leftStep.{u} i=aL:=ac ce (aX hi);rw[heq]
      exact ej k C aL ⟨0⟩ ⟨1⟩ (if_pos (e:=none) (rfl:aa-1=aa-1)) nX
    · rw[if_neg hi];refine bT k C (.leftStep i) fun⟨⟨n,_⟩⟩=>?_
      match n with | 0=>exact if_neg (e:=none) hi | 1 | 2|_+3=>rfl
  · exact ej k C .bridge ⟨2⟩ ⟨1⟩ rfl rp
  · exact eO k C aL .bridge ⟨1⟩ (Or.inr ⟨⟨2⟩,rfl⟩) nX rp
  · refine bT k C _ fun⟨⟨n,_⟩⟩=>?_
    match n with | 0 | 1 | 2|_+3=>rfl
  · refine bT k C _ fun⟨⟨n,_⟩⟩=>?_
    match n with | 0 | 1 | 2|_+3=>rfl
  · refine bT k C (.rightStep j) fun⟨⟨n,_⟩⟩=>?_
    match n with | 2=>exact if_neg (e:=none) (by omega) | 0 | 1|_+3=>rfl
private noncomputable def ee (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) (I : a1 aa ad)
 (M : Type u) [aD M] [Module (ChainAlg k aa ad ak al) M] : ℕ :=
 let Q:=chainQuiver aa ad ak al
 let dv:∀(n : ℕ),n<aa+ad+2→ℕ:=fun n hn=>Module.finrank k (bb k Q ⟨⟨n,hn⟩⟩ M)
 let ar:ChainArr.{u} aa ad ak al→ℕ:=fun a=>Module.finrank k (bK k Q a M)
 let aL:ChainArr.{u} aa ad ak al:=.leftStep ⟨aa-1,by omega⟩
 let lQ : ℕ:=Module.finrank k ↥(bK k Q aL M⊔bK k Q .bridge M);match I with
 | .proj v=>
  if h1:v.1<aa-1 then ar (.leftStep ⟨v.1,by omega⟩)
  else if v.1=aa-1 then lQ-ar .bridge
  else if v.1=aa then dv aa (by omega)-lQ
  else if v.1=aa+1 then lQ-ar aL
  else if h2:v.1<aa+ad+1 then ar (.rightStep ⟨v.1-(aa+1),by omega⟩)
  else ar (.rightLoop ⟨0,b2⟩)
 | .cS i=>
  dv (i.1+1) (by omega)-ar (.leftStep ⟨i.1,by omega⟩) -
   ar (.leftStep ⟨i.1+1,by omega⟩)
 | .tM=>ar (.leftLoop ⟨0,b3⟩)-ar (.leftStep ⟨0,by omega⟩)
 | .sQ=>dv (aa+1) (by omega)-ar .bridge
 | .aM=>ar aL+ar .bridge-lQ
private theorem eI (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) (I : a1 aa ad)
 {M N : Type u} [aD M] [Module (ChainAlg k aa ad ak al) M]
 [aD N] [Module (ChainAlg k aa ad ak al) N] (e : M ≃ₗ[ChainAlg k aa ad ak al] N) :
 ee k aQ aV b3 b2 I M=ee k aQ aV b3 b2 I N:=by
 let Q:=chainQuiver aa ad ak al
 have nD:∀ v:aN aa ad,Module.finrank k (bb k Q v M) =
   Module.finrank k (bb k Q v N):=fun v=>dz k Q v e
 have nC:∀ a,Module.finrank k (bK k Q a M)=Module.finrank k (bK k Q a N):=fun a=>fz k Q a e
 have mB:∀ a b,Module.finrank k ↥(bK k Q a M⊔bK k Q b M) =
   Module.finrank k ↥(bK k Q a N⊔bK k Q b N):=
  fun a b=>gK k Q a b e
 unfold ee;simp only[Q]at nD nC mB
 cases I with
 | proj _=>simp only[nD,nC,mB]
 | cS _=>simp only[nD,nC]
 | tM=>simp only[nC]
 | sQ=>simp only[nD,nC]
 | aM=>simp only[nC,mB]
private theorem eQ (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) (c : a1 aa ad → ℕ) (I : a1 aa ad) :
 ee k aQ aV b3 b2 I (∀ J:a1 aa ad,Fin (c J)→aR k ak al aQ aV J)=c I:=by
 let Q:=chainQuiver aa ad ak al;let M:=∀ J:a1 aa ad,Fin (c J)→aR k ak al aQ aV J
 let aL:ChainArr.{u} aa ad ak al:=.leftStep ⟨aa-1,by omega⟩
 have _:∀ J,Module.Finite k (aU k Q (Fin (c J)→aR k ak al aQ aV J)):=fun J=>by
   let e:(Fin (c J)→aU k Q (aR k ak al aQ aV J))≃ₗ[k] aU k Q (Fin (c J)→aR k ak al aQ aV J):=
    {toFun:=fun f=>⟨fun r=>(f r).val⟩,invFun:=fun x r=>⟨x.val r⟩,
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
   exact ca e
 have f6:∀ K:a1 aa ad,(∑ J:a1 aa ad,c J*(if J=K then 1 else 0))=c K:=fun K=>by
  rw[Finset.sum_eq_single K (fun J _ h=>by rw[if_neg h,mul_zero])
   (fun h=>absurd (aI K) h),aw rfl,bQ]
 have nD:∀ v:Fin (aa+ad+2),Module.finrank k (bb k Q ⟨v⟩ M)=∑ J,c J*aO ak al J v:=fun v=>by
  rw[dA];refine aJ rfl fun J _=>?_
  rw[dA,cU,Finset.card_univ,bM,smul_eq_mul,dY]
 have kM:∀ i:Fin aa,Module.finrank k (bK k Q (.leftStep i) M) =
   c (.proj ⟨i.1,by omega⟩)+if i.1=aa-1 then c .aM else 0:=fun i=>by
  rw[cq]
  have hs:(∑ J:a1 aa ad,Module.finrank k (bK k Q (.leftStep i) (Fin (c J)→aR k ak al aQ aV J))) =
    (∑ J,c J*if J=.proj ⟨i.1,by omega⟩ then 1 else 0) +
    (∑ J,c J*if i.1=aa-1∧J=.aM then 1 else 0):=by
   rw[← Finset.sum_add_distrib];refine aJ rfl fun J _=>?_
   rw[cq,cU,Finset.card_univ,bM,smul_eq_mul,(cZ k aQ aV b3 b2 J).1 i,mul_add]
  rw[hs,f6];by_cases hi:i.1=aa-1
  · simp only[hi,true_and,if_true];rw[f6]
  · simp only[hi,false_and,if_false,mul_zero,Finset.sum_const_zero]
 have nh:Module.finrank k (bK k Q .bridge M) =c (.proj ⟨aa+1,by omega⟩)+c .aM:=by
  rw[cq]
  trans (∑ J,c J*if J=.proj ⟨aa+1,by omega⟩ then 1 else 0) +
   (∑ J,c J*if J=.aM then 1 else 0)
  · rw[← Finset.sum_add_distrib];refine aJ rfl fun J _=>?_
    rw[cq,cU,Finset.card_univ,bM,smul_eq_mul,(cZ k aQ aV b3 b2 J).2.1,mul_add]
  · rw[f6,f6]
 have mB:Module.finrank k ↥(bK k Q aL M⊔bK k Q .bridge M) =
   c (.proj ⟨aa-1,by omega⟩)+c (.proj ⟨aa+1,by omega⟩)+c .aM:=by
  rw[ga]
  trans ((∑ J,c J*if J=.proj ⟨aa-1,by omega⟩ then 1 else 0) +
   (∑ J,c J*if J=.proj ⟨aa+1,by omega⟩ then 1 else 0)) +
   (∑ J,c J*if J=.aM then 1 else 0)
  · rw[← Finset.sum_add_distrib,← Finset.sum_add_distrib];refine aJ rfl fun J _=>?_
    rw[ga,cU,Finset.card_univ,bM,smul_eq_mul,(cZ k aQ aV b3 b2 J).2.2.1,mul_add,mul_add]
  · rw[f6,f6,f6]
 have n4:Module.finrank k (bK k Q (.leftLoop ⟨0,b3⟩) M) =c (.proj ⟨0,by omega⟩)+c .tM:=by
  rw[cq]
  trans (∑ J,c J*if J=.proj ⟨0,by omega⟩ then 1 else 0) +
   (∑ J,c J*if J=.tM then 1 else 0)
  · rw[← Finset.sum_add_distrib];refine aJ rfl fun J _=>?_
    rw[cq,cU,Finset.card_univ,bM,smul_eq_mul,(cZ k aQ aV b3 b2 J).2.2.2.1,mul_add]
  · rw[f6,f6]
 have nN:Module.finrank k (bK k Q (.rightLoop ⟨0,b2⟩) M) =c (.proj ⟨aa+ad+1,by omega⟩):=by
  rw[cq];refine(aJ rfl fun J _=>?_).trans (f6 _)
  rw[cq,cU,Finset.card_univ,bM,smul_eq_mul,(cZ k aQ aV b3 b2 J).2.2.2.2.1]
 have pn:∀ j:Fin ad,1≤j.1→Module.finrank k (bK k Q (.rightStep j) M) =
   c (.proj ⟨aa+1+j.1,by omega⟩):=fun j hj=>by
  rw[cq];refine(aJ rfl fun J _=>?_).trans (f6 _)
  rw[cq,cU,Finset.card_univ,bM,smul_eq_mul,(cZ k aQ aV b3 b2 J).2.2.2.2.2 j hj]
 have kh:∀(v:Fin (aa+ad+2)) (f:a1 aa ad→ℕ),(∀ J,aO ak al J v=f J) →
   Module.finrank k (bb k Q ⟨v⟩ M)=∑ J,c J*f J:=fun v f hf=>
  (nD v).trans (aJ rfl fun J _=>ac (c J * ·) (hf J))
 cases I with
 | proj v=>
  dsimp only[ee];by_cases h1:v.1<aa-1
  · rw[dif_pos h1,kM,if_neg (by dsimp;omega),add_zero]
  · rw[dif_neg h1];by_cases h2:v.1=aa-1
    · rw[if_pos h2,mB,nh];have heq:c (.proj ⟨aa-1,by omega⟩)=c (.proj v):=
       ac (fun u=>c (.proj u)) (aX h2.symm)
      omega
    · rw[if_neg h2];by_cases h3:v.1=aa
      · rw[if_pos h3,mB]
        have kk:Module.finrank k (bb k Q ⟨⟨aa,by omega⟩⟩ M) =
          c (.proj ⟨aa,by omega⟩)+c (.proj ⟨aa-1,by omega⟩) +
           c (.proj ⟨aa+1,by omega⟩)+c .aM:=by
         refine(kh ⟨aa,by omega⟩ (fun J=>
          (if J=.proj ⟨aa,by omega⟩ then 1 else 0) +
          (if J=.proj ⟨aa-1,by omega⟩ then 1 else 0) +
          (if J=.proj ⟨aa+1,by omega⟩ then 1 else 0) +
          (if J=.aM then 1 else 0)) fun J=>?_).trans ?_
         · cases J with
           | proj w=>
            dsimp only[aO];rw[if_neg (by have:=aQ;omega),if_neg (by have:=aV;omega),if_pos rfl]
            have hA:(a1.proj (aa:=aa) (ad:=ad) w=.proj ⟨aa,by omega⟩) ↔
              w.1=aa:=⟨fun h=>by cases h;rfl,fun h=>ac _ (aX h)⟩
            have hB:(a1.proj (aa:=aa) (ad:=ad) w=.proj ⟨aa-1,by omega⟩) ↔
              w.1=aa-1:=⟨fun h=>by cases h;rfl,fun h=>ac _ (aX h)⟩
            have hC:(a1.proj (aa:=aa) (ad:=ad) w=.proj ⟨aa+1,by omega⟩) ↔
              w.1=aa+1:=⟨fun h=>by cases h;rfl,fun h=>ac _ (aX h)⟩
            rw[if_neg (fun h:a1.proj w=.aM=>nomatch h),add_zero];simp only[hA,hB,hC]
            by_cases p1:w.1=aa
            · rw[if_pos (Or.inl p1),if_pos p1,if_neg (by omega),if_neg (by omega)]
            · by_cases p2:w.1=aa-1
              · rw[if_pos (Or.inr (Or.inl p2)),if_neg p1,if_pos p2,if_neg (by omega)]
              · by_cases p3:w.1=aa+1
                · rw[if_pos (Or.inr (Or.inr p3)),if_neg p1,if_neg p2,if_pos p3]
                · rw[if_neg (by rintro(h|h|h);exacts [p1 h,p2 h,p3 h]),
                   am p1,am p2,am p3]
           | cS i=>
            dsimp only[aO];rw[if_neg (by have:=i.2;omega)];rfl
           | tM=>dsimp only[aO];rw[if_neg (by have:=aQ;omega)];rfl
           | sQ=>dsimp only[aO];rw[if_neg (by omega)];rfl
           | aM=>dsimp only[aO];rw[if_pos (Or.inr (Or.inl rfl))];rfl
         · simp only[mul_add,Finset.sum_add_distrib,f6]
        rw[kk];have heq:c (.proj ⟨aa,by omega⟩)=c (.proj v):=
         ac (fun u=>c (.proj u)) (aX h3.symm)
        omega
      · rw[if_neg h3];by_cases h4:v.1=aa+1
        · rw[if_pos h4,mB,kM];simp only[if_true];have heq:c (.proj ⟨aa+1,by omega⟩)=c (.proj v):=
           ac (fun u=>c (.proj u)) (aX h4.symm)
          omega
        · rw[if_neg h4];by_cases h5:v.1<aa+ad+1
          · rw[dif_pos h5,pn _ (by dsimp;omega)]
            exact ac (fun u=>c (.proj u)) (aX (by dsimp;omega))
          · rw[dif_neg h5,nN];exact ac (fun u=>c (.proj u)) (aX (by have:=v.2;dsimp;omega))
 | cS i=>
  dsimp only[ee];rw[kM,kM,if_neg (by have:=i.2;dsimp;omega),add_zero]
  have pV:Module.finrank k (bb k Q ⟨⟨i.1+1,by omega⟩⟩ M) =
    c (.proj ⟨i.1,by omega⟩)+c (.proj ⟨i.1+1,by omega⟩)+c (.cS i) +
     if i.1+1=aa-1 then c .aM else 0:=by
   refine(kh ⟨i.1+1,by omega⟩ (fun J=>
    (if J=.proj ⟨i.1,by omega⟩ then 1 else 0) +
    (if J=.proj ⟨i.1+1,by omega⟩ then 1 else 0) +
    (if J=.cS i then 1 else 0) +
    (if i.1+1=aa-1∧J=.aM then 1 else 0)) fun J=>?_).trans ?_
   · have pQ:=i.2
     cases J with
     | proj w=>
      dsimp only[aO];rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      have hA:(a1.proj (aa:=aa) (ad:=ad) w=.proj ⟨i.1,by omega⟩) ↔
        w.1=i.1:=⟨fun h=>Fin.mk.inj (a1.proj.inj h),fun h=>ac _ (aX h)⟩
      have hB:(a1.proj (aa:=aa) (ad:=ad) w=.proj ⟨i.1+1,by omega⟩) ↔
        w.1=i.1+1:=⟨fun h=>Fin.mk.inj (a1.proj.inj h),fun h=>ac _ (aX h)⟩
      simp only[hA,hB,reduceCtorEq,if_false,and_false,add_zero];by_cases p1:w.1=i.1
      · rw[if_pos p1,if_neg (show ¬ w.1=i.1+1 by omega),if_pos (Or.inr (by rw[p1]))]
      · rw[if_neg p1];by_cases p2:w.1=i.1+1
        · rw[if_pos p2,if_pos (Or.inl p2.symm)]
        · rw[if_neg p2,if_neg (by omega)]
     | cS s=>
      dsimp only[aO];have hS:(a1.cS (aa:=aa) (ad:=ad) s=.cS i) ↔i.1+1=s.1+1:=
       ⟨fun h=>ac (fun z:Fin (aa-1)=>z.1+1) (a1.cS.inj h).symm,fun h=>ac _ (aX (by omega))⟩
      simp only[reduceCtorEq,if_false,and_false,hS,zero_add,add_zero]
     | tM=>
      dsimp only[aO];rw[if_neg (by omega)]
      simp only[reduceCtorEq,if_false,and_false]
     | sQ=>
      dsimp only[aO];rw[if_neg (by omega)]
      simp only[reduceCtorEq,if_false,and_false]
     | aM=>
      dsimp only[aO];simp only[reduceCtorEq,if_false,and_true,zero_add];by_cases p:i.1+1=aa-1
      · rw[if_pos (Or.inl p),if_pos p]
      · rw[if_neg (by omega),if_neg p]
   · simp only[mul_add,Finset.sum_add_distrib,f6];by_cases p:i.1+1=aa-1
     · simp only[p,true_and,if_true];rw[f6]
     · simp only[p,false_and,if_false,mul_zero,Finset.sum_const_zero]
  rw[pV];dsimp only;by_cases hp:i.1+1=aa-1<;>simp only[hp,if_true,if_false]<;>omega
 | tM=>
  dsimp only[ee];rw[n4,kM];dsimp only;rw[if_neg (by have:=aQ;omega),add_zero];omega
 | sQ=>
  dsimp only[ee];rw[nh]
  have pK:Module.finrank k (bb k Q ⟨⟨aa+1,by omega⟩⟩ M) =
    c (.proj ⟨aa+1,by omega⟩)+c .sQ+c .aM:=by
   refine(kh ⟨aa+1,by omega⟩ (fun J=>
    (if J=.proj ⟨aa+1,by omega⟩ then 1 else 0) +
    (if J=.sQ then 1 else 0) +
    (if J=.aM then 1 else 0)) fun J=>?_).trans ?_
   · cases J with
     | proj w=>
      dsimp only[aO]
      rw[am (by omega),am (by have:=aV;omega),
       am (by omega),aw rfl]
      have hA:(a1.proj (aa:=aa) (ad:=ad) w=.proj ⟨aa+1,by omega⟩) ↔
        w.1=aa+1:=⟨fun h=>by cases h;rfl,fun h=>ac _ (aX h)⟩
      simp only[hA,reduceCtorEq,if_false,add_zero]
     | cS i=>dsimp only[aO];rw[if_neg (by have:=i.2;omega)];rfl
     | tM=>dsimp only[aO];rw[if_neg (by omega)];rfl
     | sQ=>dsimp only[aO];rw[if_pos (Or.inl rfl)];rfl
     | aM=>dsimp only[aO];rw[if_pos (Or.inr (Or.inr (Or.inl rfl)))];rfl
   · simp only[mul_add,Finset.sum_add_distrib,f6]
  rw[pK];omega
 | aM=>
  dsimp only[ee];rw[kM,nh,mB];simp only[if_true];omega
private theorem eA (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) (I J : a1 aa ad) :
 ee k aQ aV b3 b2 I (aR k ak al aQ aV J) =if I=J then 1 else 0:=by
 let c:a1 aa ad→ℕ:=fun K=>if K=J then 1 else 0
 have jO:∀{K},K≠J→Fin (c K)→False:=fun{K} h r=>Nat.not_lt_zero r.1 ((if_neg h:c K=0) ▸ r.2)
 let fn:aR k ak al aQ aV J →∀ K,Fin (c K)→aR k ak al aQ aV K:=
  fun m K r=>if h:K=J then h ▸ m else False.elim (jO h r)
 let e:aR k ak al aQ aV J≃ₗ[ChainAlg k aa ad ak al] ∀ K,Fin (c K)→aR k ak al aQ aV K:=
  {toFun:=fn,invFun:=fun f=>f J ⟨0,by change 0 < if J=J then 1 else 0;rw[if_pos rfl];omega⟩
   map_add':=fun fM fJ=>ay fun K=>ay fun r=>by
    by_cases h:K=J
    · subst h;have hu:∀ m,fn m K r=m:=fun _=>dif_pos rfl;change fn (fM+fJ) K r=fn fM K r+fn fJ K r
      rw[hu,hu,hu]
    · exact False.elim (jO h r)
   map_smul':=fun a m=>ay fun K=>ay fun r=>by
    by_cases h:K=J
    · subst h;have hu:∀ x,fn x K r=x:=fun _=>dif_pos rfl;change fn (a•m) K r=a•fn m K r;rw[hu,hu]
    · exact False.elim (jO h r)
   left_inv:=fun _=>dif_pos rfl
   right_inv:=fun f=>ay fun K=>ay fun r=>by
    by_cases h:K=J
    · subst h;dsimp only[fn];rw[dif_pos rfl];exact ac (f K) (aX (by
       have hr:r.1<1:=(if_pos rfl:c K=1) ▸ r.2;dsimp;omega))
    · exact False.elim (jO h r)}
 exact(eI k aQ aV b3 b2 I e).trans (eQ k aQ aV b3 b2 c I)
private theorem gS (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al) {I J : a1 aa ad} (hne : I ≠ J) :
 IsEmpty (aR k ak al aQ aV I≅aR k ak al aQ aV J) :=
 ⟨fun iso=>by
  have h:=eI k aQ aV b3 b2 I iso.toLinearEquiv;rw[eA,eA,if_pos rfl,if_neg hne]at h
  exact dl h⟩
private theorem fm (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al)
 (M : ModuleCat.{u} (ChainAlg k aa ad ak al))
 (hind : IsIndecomposable M) (gz : projectiveDimension M ≠ ⊤) :
 ∃ I:a1 aa ad,c8 (M≅aR k ak al aQ aV I):=by
 classical
 let A:=ChainAlg k aa ad ak al;let F:=aR k ak al aQ aV;obtain⟨γ,⟨e⟩⟩:=fU k aQ aV b3 b2 M gz
 have hex:∃(I:a1 aa ad) (er : γ I),True:=by
  by_contra kt
  refine hind.1 ((bi M).mpr ⟨fun x y=>e.symm.injective ?_⟩)
  exact ay fun I=>bh fun er=>False.elim (kt ⟨I,er,trivial⟩)
 rcases hex with⟨I₀,er,_⟩
 let Rest:=∀ J:a1 aa ad,{j : γ J//¬ (∃ h:J=I₀,h ▸ j=er)}→₀F J
 have lg:∀(J:a1 aa ad) (r:{u : γ J//¬ (∃ h:J=I₀,h ▸ u=er)}→₀F J) (j : γ J),
   (r.sum fun u m=>Finsupp.single u.1 m) j =
    if hj : ¬ (∃ h:J=I₀,h ▸ j=er) then r ⟨j,hj⟩ else 0:=fun J r j=>by
  rw[Finsupp.sum,Finsupp.finsetSum_apply];by_cases hj : ¬ (∃ h:J=I₀,h ▸ j=er)
  · rw[dif_pos hj];let uj:{u : γ J//¬ (∃ h:J=I₀,h ▸ u=er)}:=⟨j,hj⟩
    refine(az uj ?_ ?_).trans Finsupp.single_eq_same
    · intro u _ hu;exact Finsupp.single_eq_of_ne fun hc=>hu (aK hc.symm)
    · intro h;rw[Finsupp.notMem_support_iff.mp h,Finsupp.single_zero];rfl
  · rw[dif_neg hj];exact aq fun u _=>Finsupp.single_eq_of_ne fun hc=>u.2 (hc.symm ▸ not_not.mp hj)
 let split:(∀ J,γ J→₀F J)≃ₗ[A]F I₀×Rest:=
  {toFun:=fun g=>
    (g I₀ er,fun J=>Finsupp.comapDomain Subtype.val (g J) Subtype.val_injective.injOn)
   invFun:=fun p J=>(if h:J=I₀ then h ▸ Finsupp.single er p.1 else 0) +
     (p.2 J).sum fun u m=>Finsupp.single u.1 m
   map_add':=fun _ _=>co rfl (ay fun _=>bh fun _=>rfl)
   map_smul':=fun _ _=>co rfl (ay fun _=>bh fun _=>rfl)
   left_inv:=fun g=>ay fun J=>bh fun j=>by
    change((if h:J=I₀ then h ▸ Finsupp.single er (g I₀ er) else 0) +
     (Finsupp.comapDomain Subtype.val (g J) Subtype.val_injective.injOn).sum
      fun u m=>Finsupp.single u.1 m) j=g J j
    rw[Finsupp.add_apply,lg];by_cases h:J=I₀
    · subst h;rw[dif_pos rfl];by_cases hj:j=er
      · subst hj;rw[Finsupp.single_eq_same,dif_neg (fun hc=>hc ⟨rfl,rfl⟩),add_zero]
      · rw[Finsupp.single_eq_of_ne hj,dif_pos (by rintro⟨hw,h⟩;cases hw;exact hj h),bI];rfl
    · rw[dif_neg h,Finsupp.zero_apply,dif_pos (by rintro⟨hc,_⟩;exact h hc),zero_add];rfl
   right_inv:=fun⟨x,r⟩=>co (by
      change((if h:I₀=I₀ then h ▸ Finsupp.single er x else 0) +
        (r I₀).sum fun u m=>Finsupp.single u.1 m) er=x
      rw[Finsupp.add_apply,dif_pos rfl,Finsupp.single_eq_same,lg,dif_neg (fun hc=>hc ⟨rfl,rfl⟩),a3])
    (ay fun J=>bh fun u=>by
     change((if h:J=I₀ then h ▸ Finsupp.single er x else 0) +
      (r J).sum fun w m=>Finsupp.single w.1 m) u.1=r J u
     rw[Finsupp.add_apply,lg,dif_pos u.2];by_cases h:J=I₀
     · subst h;rw[dif_pos rfl,Finsupp.single_eq_of_ne (fun hc=>u.2 ⟨rfl,hc⟩),bI]
     · rw[dif_neg h,Finsupp.zero_apply,zero_add])}
 let mq:M≅biprod (F I₀) (ap A Rest):=
  (e.symm.trans split).toModuleIso.trans (biprodIsoProd (F I₀) (ap A Rest)).symm
 rcases hind.2 _ _ ⟨mq⟩ with hF0|hR0
 · exact absurd hF0 (de k aQ aV I₀).1
 · have _:ds Rest:=(bi (ap A Rest)).mp hR0;let p1:(F I₀×Rest)≃ₗ[A]F I₀:=
    {toFun:=dt,invFun:=fun x=>(x,0),
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
     left_inv:=fun⟨x,r⟩=>co rfl (br 0 r),
     right_inv:=fun _=>rfl}
   exact⟨I₀,⟨(e.symm.trans (split.trans p1)).toModuleIso⟩⟩
private theorem ez (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al)
 (M : Type u) [aD M] [Module (ChainAlg k aa ad ak al) M]
 (gz : projectiveDimension (ap (ChainAlg k aa ad ak al) M) ≠ ⊤)
 (nY : Module.Finite k (aU k (chainQuiver aa ad ak al) M)) : ∃ c:a1 aa ad → ℕ,
 c8 ((∀ I,Fin (c I)→aR k ak al aQ aV I)≃ₗ[ChainAlg k aa ad ak al]M):=by
 classical
 let Q:=chainQuiver aa ad ak al;let A:=ChainAlg k aa ad ak al;let F:=aR k ak al aQ aV
 obtain⟨γ,⟨e⟩⟩:=fU k aQ aV b3 b2 (ap A M) gz;have _:Module.Finite k (aU k Q M):=nY
 have hγfin:∀ I:a1 aa ad,Finite (γ I):=fun I=>by
  have hne:∃ ku:F I,ku≠0:=by
   by_contra h
   exact(de k aQ aV I).1 ((bi (F I)).mpr ⟨fun x y=>sub_eq_zero.mp (not_not.mp fun hc=>h ⟨x-y,hc⟩)⟩)
  rcases hne with⟨ku,oK⟩
  let v : γ I→aU k Q M:=fun i=>⟨e (Pi.single I (Finsupp.single i ku))⟩
  have hli:LinearIndependent k v:=by
   rw[linearIndependent_iff'];intro s g hsum i hi
   have kT:∑ j∈s,aF k A (g j) •(Pi.single (M:=fun J=>γ J→₀F J) I (Finsupp.single j ku))=0:=by
    refine e.injective ?_
    have h1:=ac aU.val hsum
    have h2:(∑ j∈s,g j•v j).val=∑ j∈s,(g j•v j).val:=map_sum (d1 k Q M) _ s;rw[h2]at h1
    refine((map_sum e _ s).trans ((aJ rfl fun j _=>
     cd e (aF k A (g j)) _).trans h1)).trans (bk e).symm
   have h1:=ac (fun f:∀ J,γ J→₀F J=>f I i) kT
   have h2:(∑ j∈s,aF k A (g j) •Pi.single (M:=fun J=>γ J→₀F J) I (Finsupp.single j ku)) I i =
     algebraMap k A (g i)•ku:=by
    rw[Finset.sum_apply,Finsupp.finsetSum_apply]
    refine(az i (fun j _ hj=>?_) (fun h=>absurd hi h)).trans ?_
    · simp only[Pi.smul_apply,aG,Finsupp.smul_single,Finsupp.single_eq_of_ne hj.symm]
    · simp only[Pi.smul_apply,Pi.single_eq_same,Finsupp.smul_single,Finsupp.single_eq_same]
   rw[h2]at h1
   by_contra hgi
   have oG:(g i)⁻¹ * g i=1:=inv_mul_cancel₀ hgi
   have hm:aF k A (g i)⁻¹•(aF k A (g i)•ku) =
     algebraMap k A (g i)⁻¹•(0:F I):=ac (aF k A (g i)⁻¹ • ·) h1
   rw[smul_zero,← mul_smul,← map_mul,oG,map_one,one_smul]at hm
   exact oK hm
  exact hli.finite
 have qz:∀ I,c8 (a5 (γ I)):=fun I=>@nonempty_fintype (γ I) (hγfin I)
 let ft:∀ I,a5 (γ I):=fun I=>(qz I).some;let c:a1 aa ad→ℕ:=fun I=>@Fintype.card (γ I) (ft I)
 let σ : ∀ I,Fin (c I)≃γ I:=fun I=>(@Fintype.equivFin (γ I) (ft I)).symm
 let ep:(∀ I,Fin (c I)→F I)≃ₗ[A](∀ I,γ I→₀F I):=
  {toFun:=fun f I=>@Finsupp.equivFunOnFinite (γ I) (F I) _ (@Finite.of_fintype _ (ft I)) |>.symm
     (fun j=>f I ((σ I).symm j))
   invFun:=fun g I r=>g I (σ I r)
   map_add':=fun _ _=>ay fun I=>bh fun _=>rfl
   map_smul':=fun _ _=>ay fun I=>bh fun _=>rfl
   left_inv:=fun f=>ay fun I=>ay fun r=>ac (f I) ((σ I).symm_apply_apply r)
   right_inv:=fun g=>ay fun I=>bh fun j=>ac (g I) ((σ I).apply_symm_apply j)}
 exact⟨c,⟨ep.trans e⟩⟩
private theorem ea (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 1 ≤ ad) (b3 : 1 ≤ ak) (b2 : 1 ≤ al)
 (M N N' : Type u) [aD M] [Module (ChainAlg k aa ad ak al) M]
 [aD N] [Module (ChainAlg k aa ad ak al) N] [aD N'] [Module (ChainAlg k aa ad ak al) N']
 (k4 : IsBasicModule (ap (ChainAlg k aa ad ak al) M))
 (gz : projectiveDimension (ap (ChainAlg k aa ad ak al) M) ≠ ⊤)
 (hsplit : (N × N') ≃ₗ[ChainAlg k aa ad ak al] M) : ∃ μ : a1 aa ad → ℕ, (∀ I,μ I≤1) ∧
 c8 ((∀ I,Fin (μ I)→aR k ak al aQ aV I)≃ₗ[ChainAlg k aa ad ak al]N) ∧(∀ v:Fin (aa+ad+2),
 Module.finrank k (bb k (chainQuiver aa ad ak al) ⟨v⟩ N) =∑ I,μ I*aO ak al I v) ∧
 Module.finrank k (aU k (chainQuiver aa ad ak al) N) =
 ∑ v:Fin (aa+ad+2),Module.finrank k (bb k (chainQuiver aa ad ak al) ⟨v⟩ N) ∧
 (projectiveDimension (ap (ChainAlg k aa ad ak al) N)=(aa : ℕ) ↔μ .tM=1):=by
 classical
 let Q:=chainQuiver aa ad ak al;let A:=ChainAlg k aa ad ak al;let F:=aR k ak al aQ aV
 obtain⟨n,S,kI,m1,⟨eS⟩⟩:=(es (ap A M)).mp k4;have oH:∀ r:Fin n,∃ I,c8 (S r≅F I):=fun r=>by
  let ret:Retract (S r) (ap A M):=cF (eS.symm.toLinearMap.comp (cp A (fun t=>(S t:Type u)) r))
    ((bE r).comp eS.toLinearMap)
    (fun x=>by simp)
  exact fm k aQ aV b3 b2 (S r) (kI r) fun ht=>gz (top_unique (ht ▸ ret.projectiveDimension_le))
 let ix:Fin n→a1 aa ad:=fun r=>bj (oH r);let iF:∀ r,S r≅F (ix r):=fun r=>(a6 (oH r)).some
 have i5:cl ix:=fun ki kq h=>by
  by_contra hne
  exact(m1 ki kq hne).false ((iF ki).trans ((eqToIso (ac F h)).trans (iF kq).symm))
 let cM:a1 aa ad→ℕ:=fun I=>if ∃ r,ix r=I then 1 else 0
 have n1:∀ I,cM I≤1:=fun I=>by dsimp [cM];split_ifs<;>omega
 have lT:∀{I},¬ (∃ r,ix r=I)→Fin (cM I)→False:=fun{I} h t=>
  Nat.not_lt_zero t.1 ((if_neg h:cM I=0) ▸ t.2)
 have lb:∀{I J:a1 aa ad} (pf:I=J) (x y:F I),cast (ac (fun K=>(F K:Type u)) pf) (x+y) =
    cast (ac (fun K=>(F K:Type u)) pf) x +cast (ac (fun K=>(F K:Type u)) pf) y:=by
  intro I J pf x y;subst pf;rfl
 have kP:∀{I J:a1 aa ad} (pf:I=J) (a:A) (x:F I),cast (ac (fun K=>(F K:Type u)) pf) (a•x) =
    a•cast (ac (fun K=>(F K:Type u)) pf) x:=by
  intro I J pf a x;subst pf;rfl
 have ks:∀ r:Fin n,0<cM (ix r):=fun r=>by
  change 0 < if ∃ r',ix r'=ix r then 1 else 0;rw[if_pos ⟨r,rfl⟩];omega
 let jv:(∀ r:Fin n,S r)→(∀ I,Fin (cM I)→F I):=fun g I t=>if h:∃ r,ix r=I then
   cast (ac (fun J=>(F J:Type u)) (a6 h)) ((iF (bj h)).hom (g (bj h)))
  else False.elim (lT h t)
 let rb:(∀ r:Fin n,S r)≃ₗ[A](∀ I,Fin (cM I)→F I):=
  {toFun:=jv,invFun:=fun f r=>(iF r).inv (f (ix r) ⟨0,ks r⟩)
   map_add':=fun dn dx=>ay fun I=>ay fun t=>by
    by_cases h:∃ r,ix r=I
    · have hu:∀ g,jv g I t =cast (ac (fun J=>(F J:Type u)) (a6 h))
         ((iF (bj h)).hom (g (bj h))):=fun _=>dif_pos h
      change jv (dn+dx) I t=jv dn I t+jv dx I t
      rw[hu,hu,hu];change cast _ ((iF _).hom (dn _+dx _))=_;rw[map_add];exact lb (a6 h) _ _
    · exact False.elim (lT h t)
   map_smul':=fun a g=>ay fun I=>ay fun t=>by
    by_cases h:∃ r,ix r=I
    · have hu:∀ g',jv g' I t =cast (ac (fun J=>(F J:Type u)) (a6 h))
         ((iF (bj h)).hom (g' (bj h))):=fun _=>dif_pos h
      change jv (a•g) I t=a•jv g I t;rw[hu,hu];change cast _ ((iF _).hom (a•g _))=_
      rw[map_smul];exact kP (a6 h) a _
    · exact False.elim (lT h t)
   left_inv:=fun g=>ay fun r=>by
    have hex:∃ r',ix r'=ix r:=⟨r,rfl⟩;dsimp only[jv];rw[dif_pos hex]
    have ic:∀(r':Fin n) (pf:ix r'=ix r),r'=r →
      (iF r).inv (cast (ac (fun J=>(F J:Type u)) pf) ((iF r').hom (g r'))) =g r:=by
     rintro r' pf rfl;cases pf
     exact ac (fun φ : S r'⟶S r'=>φ.hom (g r')) (iF r').hom_inv_id
    exact ic _ (a6 hex) (i5 (a6 hex))
   right_inv:=fun f=>ay fun I=>ay fun t=>by
    by_cases h:∃ r,ix r=I
    · dsimp only[jv];rw[dif_pos h]
      have ic:∀(r':Fin n) (pf:ix r'=I) (t':Fin (cM I)),cast (ac (fun J=>(F J:Type u)) pf)
         ((iF r').hom ((iF r').inv (f (ix r') ⟨0,ks r'⟩)))=f I t':=by
       rintro r' rfl t';have ht':t'=⟨0,ks r'⟩:=aX (by
        have h1:cM (ix r')=1:=aw ⟨r',rfl⟩;have hr:=t'.2;dsimp;omega)
       rw[ht'];exact ac (fun φ : F (ix r')⟶F (ix r')=>φ.hom _) (iF r').inv_hom_id
      exact ic _ (a6 h) t
    · exact False.elim (lT h t)}
 have np:∀ I,ee k aQ aV b3 b2 I M=cM I:=fun I=>(eI k aQ aV b3 b2 I (eS.trans rb)).trans
   (eQ k aQ aV b3 b2 cM I)
 have _:Module.Finite k (aU k Q (∀ I,Fin (cM I)→F I)):=by
  let eqv:(∀ I,Fin (cM I)→aU k Q (F I))≃ₗ[k]aU k Q (∀ I,Fin (cM I)→F I):=
   {toFun:=fun f=>⟨fun I t=>(f I t).val⟩,invFun:=fun x I t=>⟨x.val I t⟩,
    map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  exact ca eqv
 have _:Module.Finite k (aU k Q M):=ca (dd k Q (eS.trans rb).symm)
 have oX:Module.Finite k (aU k Q N):=Module.Finite.of_surjective
   ({toFun:=fun x=>⟨(hsplit.symm x.val).1⟩,
     map_add':=fun x y=>aU.ext (ac dt (bS hsplit.symm x.val y.val)),
     map_smul':=fun c x=>aU.ext (ac dt (cd hsplit.symm (aF k A c) x.val))} :
    aU k Q M→ₗ[k]aU k Q N)
   fun y=>⟨⟨hsplit (y.val,0)⟩,aU.ext (ac dt (hsplit.symm_apply_apply _))⟩
 have n0:Module.Finite k (aU k Q N'):=Module.Finite.of_surjective
   ({toFun:=fun x=>⟨(hsplit.symm x.val).2⟩,
     map_add':=fun x y=>aU.ext (ac eH (bS hsplit.symm x.val y.val)),
     map_smul':=fun c x=>aU.ext (ac eH (cd hsplit.symm (aF k A c) x.val))} :
    aU k Q M→ₗ[k]aU k Q N')
   fun y=>⟨⟨hsplit (0,y.val)⟩,aU.ext (ac eH (hsplit.symm_apply_apply _))⟩
 have mF:projectiveDimension (ap A N)≠⊤:=fun ht=>by
  let ret:Retract (ap A N) (ap A M):=cF (hsplit.toLinearMap.comp (LinearMap.inl A N N'))
    ((bZ A N N').comp hsplit.symm.toLinearMap) (fun x=>by simp)
  exact gz (top_unique (ht ▸ ret.projectiveDimension_le))
 have mO:projectiveDimension (ap A N')≠⊤:=fun ht=>by
  let ret:Retract (ap A N') (ap A M):=cF (hsplit.toLinearMap.comp (LinearMap.inr A N N'))
    ((bF A N N').comp hsplit.symm.toLinearMap) (fun x=>by simp)
  exact gz (top_unique (ht ▸ ret.projectiveDimension_le))
 obtain⟨μ,⟨eN⟩⟩:=ez k aQ aV b3 b2 N mF oX;obtain⟨μ',⟨eN'⟩⟩:=ez k aQ aV b3 b2 N' mO n0
 let pH:(∀ I,Fin (μ I+μ' I)→F I)≃ₗ[A]M:=(
   {toFun:=fun f=>
     (eN (fun I r=>f I ⟨r.1,by omega⟩),eN' (fun I r=>f I ⟨μ I+r.1,by omega⟩))
    invFun:=fun p I t=>if ht:t.1<μ I then eN.symm p.1 I ⟨t.1,ht⟩
    else eN'.symm p.2 I ⟨t.1 - μ I,by omega⟩
    map_add':=fun fs fr=>co (bS eN _ _) (bS eN' _ _)
    map_smul':=fun a f=>co (cd eN a _) (cd eN' a _)
    left_inv:=fun f=>ay fun I=>ay fun t=>by
     dsimp only;rw[eN.symm_apply_apply,eN'.symm_apply_apply];by_cases ht:t.1 < μ I
     · rw[dif_pos ht]
     · rw[dif_neg ht];exact ac (f I) (aX (by dsimp;omega))
    right_inv:=fun⟨x,y⟩=>co ((ac eN (ay fun I=>ay fun r=>dif_pos r.2)).trans
     (eN.apply_symm_apply x))
     ((ac eN' (ay fun I=>ay fun r=>(dif_neg (by dsimp;omega)).trans
      (ac (eN'.symm y I) (aX (by dsimp;omega))))).trans
     (eN'.apply_symm_apply y))} :
   (∀ I,Fin (μ I+μ' I)→F I)≃ₗ[A]N×N').trans hsplit
 have hμle:∀ I,μ I≤1:=fun I=>by
  have h1:=(eQ k aQ aV b3 b2 (fun J=>μ J+μ' J) I).symm.trans
   ((eI k aQ aV b3 b2 I pH).trans (np I))
  have:=n1 I;omega
 have _:Module.Finite k (aU k Q N):=oX
 have _:∀ J,Module.Finite k (aU k Q (Fin (μ J)→F J)):=fun J=>by
  let eqv:(Fin (μ J)→aU k Q (F J))≃ₗ[k]aU k Q (Fin (μ J)→F J):=
   {toFun:=fun f=>⟨fun r=>(f r).val⟩,invFun:=fun x r=>⟨x.val r⟩,
    map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  exact ca eqv
 have hvd:∀ v:Fin (aa+ad+2),Module.finrank k (bb k Q ⟨v⟩ N)=∑ I,μ I*aO ak al I v:=fun v=>by
  rw[← dz k Q ⟨v⟩ eN,dA];refine aJ rfl fun J _=>?_
  rw[dA,cU,Finset.card_univ,bM,smul_eq_mul,dY]
 have nc:Module.finrank k (aU k Q N) =∑ v:Fin (aa+ad+2),Module.finrank k (bb k Q ⟨v⟩ N):=by
  rw[eD k Q N];exact Fintype.sum_equiv Equiv.ulift _ _ fun _=>rfl
 have kn:projectiveDimension (ap A N)=(aa : ℕ)↔μ .tM=1:=by
  have⟨gW,jF,_⟩:=fv k aQ aV b3 b2
  refine⟨fun h=>?_,fun h=>?_⟩
  · by_contra hne
    have h0 : μ .tM=0:=by have:=hμle .tM;omega
    have hJ:∀ J:ULift.{u} (a1 aa ad),
      HasProjectiveDimensionLT (ap A (ULift.{u} (Fin (μ J.down))→F J.down)) aa:=
     fun⟨J⟩=>dP (fun _:ULift.{u} (Fin (μ J))=>(F J:Type u)) aa fun⟨r⟩=>by
       by_cases q6:J=.tM
       · subst q6;exact False.elim (by have:=r.2;omega)
       · have h1:HasProjectiveDimensionLT (F J) (aa-1+1):=
          (projectiveDimension_le_iff (F J) (aa-1)).mp (jF J q6)
         have hd:aa-1+1=aa:=by omega
         rwa[hd]at h1
    have pY:=dP (fun J:ULift.{u} (a1 aa ad)=>ULift.{u} (Fin (μ J.down))→F J.down) aa hJ
    let eUl1:(∀ J:ULift.{u} (a1 aa ad),ULift.{u} (Fin (μ J.down))→F J.down)
      ≃ₗ[A](∀ J,Fin (μ J)→F J):=
     {toFun:=fun f J r=>f ⟨J⟩ ⟨r⟩,invFun:=fun g J r=>g J.down r.down,
      map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    let eUl:=eUl1.trans eN;have rs:HasProjectiveDimensionLT (ap A N) aa:=
     hasProjectiveDimensionLT_of_iso eUl.toModuleIso aa
    have n5:projectiveDimension (ap A N)≤((aa-1 : ℕ):dF ℕ∞):=by
     rw[projectiveDimension_le_iff];have hd:aa-1+1=aa:=by omega
     change HasProjectiveDimensionLT (ap A N) (aa-1+1);rwa[hd]
    rw[h]at n5
    have r9:aa≤aa-1:=ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp n5);omega
  · refine le_antisymm ?_ ?_
    · rw[← (chainAlg_finitisticDimension k (by omega) aV b3 b2).2.1]
      exact le_sSup ⟨ap A N,mF,rfl⟩
    · let r0:Fin (μ .tM):=⟨0,by omega⟩
      let ret:Retract (F .tM) (ap A N):=cF
        (eN.toLinearMap.comp ((cp A (fun J=>Fin (μ J)→F J) .tM).comp
         (cp A (fun _:Fin (μ .tM)=>(F .tM:Type u)) r0)))
        ((bE r0).comp ((bE .tM).comp eN.symm.toLinearMap))
        (fun x=>by simp)
      rw[← gW];exact ret.projectiveDimension_le
 exact⟨μ,hμle,⟨eN⟩,hvd,nc,kn⟩

/-- Complete classification of indecomposable left modules of finite projective dimension over
`ChainAlg k d₁ d₂ q₁ q₂` for `2 ≤ d₁`, `1 ≤ d₂`, `1 ≤ q₁`, and `1 ≤ q₂`: there are `2 * d₁ + d₂ + 4`
pairwise non-isomorphic indecomposable finite left modules of finite projective dimension, a unique
class attains projective dimension `d₁`, every other class has projective dimension at most
`d₁ - 1`, and every indecomposable left module of finite projective dimension (of arbitrary
cardinality) is isomorphic to one of them. -/
theorem chainAlg_finPd_classification (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 1 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    ∃ (Ind : Fin (2 * d₁ + d₂ + 4) → ModuleCat.{u} (ChainAlg k d₁ d₂ q₁ q₂))
      (iMax : Fin (2 * d₁ + d₂ + 4)),
      (∀ i, Module.Finite (ChainAlg k d₁ d₂ q₁ q₂) (Ind i)) ∧
      (∀ i, IsIndecomposable (Ind i)) ∧
      (∀ i j, i ≠ j → IsEmpty (Ind i ≅ Ind j)) ∧
      projectiveDimension (Ind iMax) = (d₁ : ℕ) ∧
      (∀ i, i ≠ iMax → projectiveDimension (Ind i) ≤ ((d₁ - 1 : ℕ) : WithBot ℕ∞)) ∧
      (∀ M : ModuleCat.{u} (ChainAlg k d₁ d₂ q₁ q₂),
        IsIndecomposable M → projectiveDimension M ≠ ⊤ → ∃ i, Nonempty (M ≅ Ind i)) := by
 let σ:=i4 (aa:=d₁) (ad:=d₂) hd₁
 have⟨gW,jF,_⟩:=fv k hd₁ hd₂ hq₁ hq₂
 refine⟨fun i=>aR k q₁ q₂ hd₁ hd₂ (σ.symm i),σ .tM,fun i=>gU k (bv q₁ q₂ hd₁ hd₂ (σ.symm i)),
  fun i=>de k hd₁ hd₂ (σ.symm i),
  fun i j jD=>gS k hd₁ hd₂ hq₁ hq₂ (σ.symm.injective.ne jD),
  by dsimp only;rw[σ.symm_apply_apply];exact gW,
  fun i hi=>jF (σ.symm i) fun hc=>hi ((ac σ hc).symm.trans (σ.apply_symm_apply i)).symm,
  fun M hM gz=>?_⟩
 obtain⟨I,⟨iso⟩⟩:=fm k hd₁ hd₂ hq₁ hq₂ M hM gz
 exact⟨σ I,⟨iso.trans (eqToIso (by dsimp only;rw[σ.symm_apply_apply]))⟩⟩

/-! ## Section 5: Four-Parameter Realisation Dichotomy, Minimal Witness, and Corner Rigidity -/

private noncomputable def d9 (k : Type u) [aY k] {VL EL VR ER : Type u} [a5 EL] [a5 ER]
 {QL : aA VL EL} {QR : aA VR ER} (CL : bf QL) (CR : bf QR) (hidx : CR.ix = CL.ix)
 (kE : ∀ (a : EL) (x y : CL.ix), CL.sp a x = some y →
 CR.dg (cast hidx.symm x) = CR.dg (cast hidx.symm y))
 (kG : ∀ (b : ER) (x y : CR.ix), CR.sp b x = some y → CL.dg (cast hidx x) = CL.dg (cast hidx y))
 (ib : ∀ (a : EL) (b : ER) (x : CL.ix),
 ((CR.sp b (cast hidx.symm x)).map (cast hidx)).bind (CL.sp a) =
 ((CL.sp a x).map (cast hidx.symm)).bind (fun y => (CR.sp b y).map (cast hidx))) :
 b5 k (ae k QL) (ae k QR):=by
 cases CL with
 | @mk ix fL dL degL stepL srcL tgtL sqL=>
  cases CR with
  | @mk idxR fR dR degR stepR srcR tgtR sqR=>
   dsimp only at hidx;cases hidx
   have hf:fR=fL:=br _ _;cases hf
   have qQ:dR=dL:=br _ _;cases qQ
   let CL':bf QL:=@bf.mk _ _ QL ix fL dL degL stepL srcL tgtL sqL
   let CR':bf QR:=@bf.mk _ _ QR ix fL dL degR stepR srcR tgtR sqR
   let mL:Module (ae k QL) (ix→k):=bf.toModule k CL'
   let mR:Module (ae k QR) (ix→k):=bf.toModule k CR'
   exact
    {carrier:=ix→k
     ag:=inferInstance
     mK:=inferInstance
     mL:=mL
     tL:=@IsScalarTower.mk k (ae k QL) (ix→k) _ mL.toSMul _ fun c r m=>ay fun y=>by
       let _:=fL
       change(c*r.vert (degL y))*m y+∑ a:EL,∑ x:ix,
         @ite k (stepL a x=some y) (@Option.instDecidableEq _ dL _ _) ((c*r.arr a)*m x) 0 =
        c*(r.vert (degL y)*m y+∑ a:EL,∑ x:ix,
         @ite k (stepL a x=some y) (@Option.instDecidableEq _ dL _ _) (r.arr a*m x) 0)
       simp_rw[mul_add,Finset.mul_sum,mul_ite,mul_zero,mul_assoc]
     mR:=mR
     tR:=@IsScalarTower.mk k (ae k QR) (ix→k) _ mR.toSMul _ fun c r m=>ay fun y=>by
       let _:=fL
       change(c*r.vert (degR y))*m y+∑ b:ER,∑ x:ix,
         @ite k (stepR b x=some y) (@Option.instDecidableEq _ dL _ _) ((c*r.arr b)*m x) 0 =
        c*(r.vert (degR y)*m y+∑ b:ER,∑ x:ix,
         @ite k (stepR b x=some y) (@Option.instDecidableEq _ dL _ _) (r.arr b*m x) 0)
       simp_rw[mul_add,Finset.mul_sum,mul_ite,mul_zero,mul_assoc]
     smul_comm:=fun r s m=>ay fun z=>by
      let _:=fL
      have lW:∀(o1 o2:ix→Option ix) (c:k) (x:ix),
        (∑ y:ix,@ite k (o2 y=some z) (@Option.instDecidableEq _ dL _ _)
         (@ite k (o1 x=some y) (@Option.instDecidableEq _ dL _ _) c 0) 0) =
        @ite k ((o1 x).bind o2=some z) (@Option.instDecidableEq _ dL _ _) c 0:=by
       intro o1 o2 c x
       cases hx:o1 x with
       | none=>
        exact(aq fun y _=>by
         have hne:(none:Option ix)≠some y:=fun hc=>nomatch hc
         rw[if_neg hne,ite_self]).trans (am fun hc=>nomatch hc).symm
       | some y0=>
        refine(az y0 (fun y _ hy=>?_) (fun h=>absurd (aI y0) h)).trans ?_
        · have hne:(some y0:Option ix)≠some y:=fun hc=>hy (bg hc).symm;rw[if_neg hne,ite_self]
        · rw[if_pos rfl];rfl
      have ts:=lW
      change r.vert (degL z)*(s.vert (degR z)*m z+∑ b:ER,∑ x:ix,
        @ite k (stepR b x=some z) (@Option.instDecidableEq _ dL _ _) (s.arr b*m x) 0) +
       ∑ a:EL,∑ y:ix,@ite k (stepL a y=some z) (@Option.instDecidableEq _ dL _ _)
        (r.arr a*(s.vert (degR y)*m y+∑ b:ER,∑ x:ix,
         @ite k (stepR b x=some y) (@Option.instDecidableEq _ dL _ _) (s.arr b*m x) 0))
        0 =
       s.vert (degR z)*(r.vert (degL z)*m z+∑ a:EL,∑ x:ix,
        @ite k (stepL a x=some z) (@Option.instDecidableEq _ dL _ _) (r.arr a*m x) 0) +
       ∑ b:ER,∑ y:ix,@ite k (stepR b y=some z) (@Option.instDecidableEq _ dL _ _)
        (s.arr b*(r.vert (degL y)*m y+∑ a:EL,∑ x:ix,
         @ite k (stepL a x=some y) (@Option.instDecidableEq _ dL _ _) (r.arr a*m x) 0))
        0
      have h1:∀ a y,@ite k (stepL a y=some z) (@Option.instDecidableEq _ dL _ _)
        (r.arr a*(s.vert (degR y)*m y)) 0 =
       s.vert (degR z) * @ite k (stepL a y=some z) (@Option.instDecidableEq _ dL _ _)
        (r.arr a*m y) 0:=fun a y=>by
       by_cases h:stepL a y=some z
       · have hd:degR y=degR z:=kE a y z h;rw[if_pos h,if_pos h,hd];ring
       · rw[if_neg h,if_neg h,mul_zero]
      have h2:∀ b y,@ite k (stepR b y=some z) (@Option.instDecidableEq _ dL _ _)
        (s.arr b*(r.vert (degL y)*m y)) 0 =
       r.vert (degL z) * @ite k (stepR b y=some z) (@Option.instDecidableEq _ dL _ _)
        (s.arr b*m y) 0:=fun b y=>by
       by_cases h:stepR b y=some z
       · have hd:degL y=degL z:=kG b y z h;rw[if_pos h,if_pos h,hd];ring
       · rw[if_neg h,if_neg h,mul_zero]
      have h3:(∑ a:EL,∑ y:ix, @ite k (stepL a y=some z) (@Option.instDecidableEq _ dL _ _)
         (r.arr a*∑ b:ER,∑ x:ix, @ite k (stepR b x=some y) (@Option.instDecidableEq _ dL _ _)
           (s.arr b*m x) 0) 0) =
       ∑ b:ER,∑ y:ix, @ite k (stepR b y=some z) (@Option.instDecidableEq _ dL _ _)
         (s.arr b*∑ a:EL,∑ x:ix, @ite k (stepL a x=some y) (@Option.instDecidableEq _ dL _ _)
           (r.arr a*m x) 0) 0:=by
       have oQ:∀{α : Type u} (P:Prop) [d:Decidable P] (u:fo α) (f : α→k),
         @ite k P d (∑ i∈u,f i) 0=∑ i∈u,@ite k P d (f i) 0:=fun P _ u f=>by
        by_cases h:P<;>simp [h]
       have hL:∀ a,(∑ y:ix, @ite k (stepL a y=some z) (@Option.instDecidableEq _ dL _ _)
          (r.arr a*∑ b:ER,∑ x:ix, @ite k (stepR b x=some y) (@Option.instDecidableEq _ dL _ _)
            (s.arr b*m x) 0) 0) =
        ∑ b:ER,∑ x:ix, @ite k ((stepR b x).bind (stepL a)=some z) (@Option.instDecidableEq _ dL _ _)
          (r.arr a*(s.arr b*m x)) 0:=fun a=>by
        simp_rw[Finset.mul_sum,oQ];rw[Finset.sum_comm];refine aJ rfl fun b _=>?_
        rw[Finset.sum_comm];refine aJ rfl fun x _=>?_
        simp_rw[mul_ite,mul_zero];exact lW (stepR b) (stepL a) _ x
       have hR:∀ b,(∑ y:ix, @ite k (stepR b y=some z) (@Option.instDecidableEq _ dL _ _)
          (s.arr b*∑ a:EL,∑ x:ix, @ite k (stepL a x=some y) (@Option.instDecidableEq _ dL _ _)
            (r.arr a*m x) 0) 0) =
        ∑ a:EL,∑ x:ix, @ite k ((stepL a x).bind (stepR b)=some z) (@Option.instDecidableEq _ dL _ _)
          (r.arr a*(s.arr b*m x)) 0:=fun b=>by
        simp_rw[Finset.mul_sum,oQ];rw[Finset.sum_comm];refine aJ rfl fun a _=>?_
        rw[Finset.sum_comm];refine aJ rfl fun x _=>?_
        simp_rw[mul_ite,mul_zero];refine(ts (stepL a) (stepR b) _ x).trans ?_
        by_cases hb:(stepL a x).bind (stepR b)=some z
        · rw[if_pos hb,if_pos hb];ring
        · rw[if_neg hb,if_neg hb]
       simp_rw[hL,hR];rw[Finset.sum_comm]
       refine aJ rfl fun b _=>aJ rfl fun a _=>aJ rfl fun x _=>?_
       have hc:((stepR b x).map id).bind (stepL a) =
         ((stepL a x).map id).bind (fun y=>(stepR b y).map id):=ib a b x
       have hm:∀ o:Option ix,o.map id=o:=fun o=>by cases o<;>rfl
       have rY:(fun y:ix=>(stepR b y).map id)=stepR b:=ay fun y=>hm _;rw[hm,hm,rY]at hc
       rw[hc]
      simp_rw[mul_add,ite_add_zero,Finset.sum_add_distrib,h1,h2,← Finset.mul_sum];rw[h3];ring}
private noncomputable def dZ (k : Type u) [aY k] {VL EL VR ER : Type u} [a5 EL] [a5 ER]
 {QL : aA VL EL} {QR : aA VR ER} (CL : bf QL) (CR : bf QR) (hidx : CR.ix = CL.ix)
 (kE : ∀ a x y, CL.sp a x = some y → CR.dg (cast hidx.symm x) = CR.dg (cast hidx.symm y))
 (kG : ∀ b x y, CR.sp b x = some y → CL.dg (cast hidx x) = CL.dg (cast hidx y))
 (ib : ∀ a b x, ((CR.sp b (cast hidx.symm x)).map (cast hidx)).bind (CL.sp a) =
 ((CL.sp a x).map (cast hidx.symm)).bind (fun y => (CR.sp b y).map (cast hidx)))
 (eR : (ae k QL)ᵐᵒᵖ ≃ₐ[k] ae k QR) : let S:=d9 k CL CR hidx kE kG ib
 (bo k (ae k QL) (S.m eR)≅CL.m k) ×(bc k (ae k QL) (S.m eR) ≅(aZ eR.toRingHom).obj (CR.m k)):=by
 cases CL with
 | @mk ix fL dL degL stepL srcL tgtL sqL=>
  cases CR with
  | @mk idxR fR dR degR stepR srcR tgtR sqR=>
   dsimp only at hidx;cases hidx
   have hf:fR=fL:=br _ _;cases hf
   have qQ:dR=dL:=br _ _;cases qQ
   let CL':bf QL:=@bf.mk _ _ QL ix fL dL degL stepL srcL tgtL sqL
   let CR':bf QR:=@bf.mk _ _ QR ix fL dL degR stepR srcR tgtR sqR
   let _:Module (ae k QL) (CL'.m k):=bf.toModule k CL'
   let _:Module (ae k QR) (CR'.m k):=bf.toModule k CR';let S:=d9 k CL' CR' rfl kE kG ib
   exact(S.leftIsoOf (M:=CL'.m k) eR rfl (fun _ _=>rfl) (fun _ _=>rfl),
    (S.ri eR).trans ((aZ eR.toRingHom).mapIso
     (S.rightModIsoOf (N:=CR'.m k) rfl (fun _ _=>rfl) (fun _ _=>by rfl))))
private theorem dp (k : Type u) [aY k] {V E : Type u} [a5 E] {Q : aA V E} (C : bf Q) :
 algebraFinrank k (ae k Q) (C.m k)=Fintype.card C.ix:=by
 let _:=C.fin;rw[cH k Q (C.m k)];let e:aU k Q (C.m k)≃ₗ[k](C.ix→k):=
  {toFun:=fun x=>x.val,invFun:=fun f=>⟨f⟩,
   map_add':=fun _ _=>rfl,map_smul':=fun c x=>ay fun y=>by
    change c*x.val y+∑ a:E,∑ z:C.ix,(if C.sp a z=some y then(0:k)*x.val z else 0)=c*x.val y;simp,
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 exact(a8 e).trans (Module.finrank_fintype_fun_eq_card k)
private theorem d3 (k : Type u) [aY k] {V E : Type u}
 {Q : aA V E} {M N : ModuleCat.{u} (ae k Q)} (iso : M ≅ N) :
 algebraFinrank k (ae k Q) M=algebraFinrank k (ae k Q) N:=by
 rw[cH k Q M,cH k Q N];exact a8 (dd k Q iso.toLinearEquiv)
private theorem fd {k A : Type u} [aY k] [Ring A] [Algebra k A] (W : ModuleCat.{u} (av k A (b6 A)))
 (hL : IsIndecomposable (bo k A W)) : IsIndecomposable W := by
 let F:=restrictScalars (ax:A→+* av k A (b6 A))
 refine⟨fun h0=>hL.1 (F.map_isZero h0),fun Y Z ⟨iso⟩=>?_⟩
 have o9:F.obj (biprod Y Z)≅biprod (F.obj Y) (F.obj Z):=
  {hom:=biprod.lift (F.map biprod.fst) (F.map biprod.snd)
   inv:=biprod.desc (F.map biprod.inl) (F.map biprod.inr)
   hom_inv_id:=by rw[biprod.lift_desc,← F.map_comp,← F.map_comp,← F.map_add,biprod.total,F.map_id]
   inv_hom_id:=by apply biprod.hom_ext'<;>apply biprod.hom_ext<;>simp [← F.map_comp]}
 rcases hL.2 (F.obj Y) (F.obj Z) ⟨(F.mapIso iso).trans o9⟩ with hY|hZ
 · exact Or.inl ((bi Y).mpr ((bi (F.obj Y)).mp hY))
 · exact Or.inr ((bi Z).mpr ((bi (F.obj Z)).mp hZ))
private theorem gI (k : Type u) [aY k] {aa ad q : ℕ} (aQ : 1 ≤ aa) (aV : 1 ≤ ad) (hq : 1 ≤ q) :
 ∃ W:ModuleCat.{u} (av k (ChainAlg k aa ad q q) (ChainAlg k aa ad q q)ᵐᵒᵖ),
 IsDirectRealisingBimodule k (ChainAlg k aa ad q q) W ∧
 algebraFinrank k (ChainAlg k aa ad q q) (bo k _ W)=1+q:=by
 let CL:=bX.{u} aa ad q q;let CR:=bX.{u} ad aa q q;let eR:=aT k aa ad q q
 have lN:∀ a (x y:CL.ix),CL.sp a x=some y→CR.dg x=CR.dg y:=fun _ _ _ _=>rfl
 have ml:∀ b (x y:CR.ix),CR.sp b x=some y→CL.dg x=CL.dg y:=fun _ _ _ _=>rfl
 have kp:∀ a b (x:CL.ix),((CR.sp b x).map id).bind (CL.sp a) =
    ((CL.sp a x).map id).bind (fun y=>(CR.sp b y).map id):=by
  intro a b ⟨x⟩;cases x<;>cases a<;>cases b<;>rfl
 let S:=d9 k CL CR rfl lN ml kp;let W:=S.m eR;obtain⟨iL,iR⟩:=dZ k CL CR rfl lN ml kp eR
 have rh:IsIndecomposable (bo k (ChainAlg k aa ad q q) W):=
  let⟨h0,hd⟩:=cx k aa ad q q
  ⟨fun hz=>h0 (IsZero.of_iso hz iL.symm),fun Y Z ⟨iso⟩=>hd Y Z ⟨iL.symm.trans iso⟩⟩
 have sB:IsIndecomposable (CR.m k):=cx k ad aa q q
 obtain⟨hfL,_,hfR,_⟩:=chainAlg_finitisticDimension k aQ aV hq hq
 refine⟨W,⟨fd W rh,fC rh,bV iR.symm (cL eR.toRingEquiv _ (fC sB)),
  (projectiveDimension_eq_of_iso iL).trans ((dN k aQ hq hq).trans hfL.symm),
  (projectiveDimension_eq_of_iso iR).trans ((cC eR.toRingEquiv _).trans
    ((dN k aV hq hq).trans hfR.symm))⟩,
  (d3 k iL).trans ((dp k CL).trans ?_)⟩
 change Fintype.card (ULift.{u} (PUnit.{1}⊕Fin q))=1+q
 rw[Fintype.card_ulift,Fintype.card_sum,Fintype.card_unique,Fintype.card_fin]
private noncomputable def cf (k : Type u) [aY k] (aa ad ak al : ℕ) :
 ChainAlg k aa ad ak al →ₐ[k] (ChainAlg k ad aa al ak)ᵐᵒᵖ where
 toFun a:=cQ (aT k aa ad ak al (cQ a))
 map_one':=ac cQ (aT k aa ad ak al).map_one
 map_mul' _ _:=ac cQ ((aT k aa ad ak al).map_mul _ _)
 map_zero':=ac cQ (aT k aa ad ak al).map_zero
 map_add' _ _:=ac cQ ((aT k aa ad ak al).map_add _ _)
 commutes' c:=ac cQ ((aT k aa ad ak al).commutes c)
private noncomputable def gD (k : Type u) [aY k] (aa ad ak al : ℕ) :
 av k (ChainAlg k aa ad ak al) (ChainAlg k aa ad ak al)ᵐᵒᵖ →ₐ[k]
 TensorProduct k (ChainAlg k ad aa al ak) (ChainAlg k ad aa al ak)ᵐᵒᵖ :=
 Algebra.TensorProduct.algHomOfLinearMapTensorProduct (TensorProduct.lift
   {toFun:=fun a=>
     {toFun:=fun b=>aT k aa ad ak al b⊗ₜ[k]cf k aa ad ak al a
      map_add':=fun f8 gl=>by rw[map_add,TensorProduct.add_tmul]
      map_smul':=fun c b=>by rw[map_smul,TensorProduct.smul_tmul'];rfl}
    map_add':=fun dw eg=>cg fun b=>by
     change aT k aa ad ak al b⊗ₜ[k]cf k aa ad ak al (dw+eg) =
      aT k aa ad ak al b⊗ₜ[k]cf k aa ad ak al dw +aT k aa ad ak al b⊗ₜ[k]cf k aa ad ak al eg
     rw[map_add,TensorProduct.tmul_add]
    map_smul':=fun c a=>cg fun b=>by
     change aT k aa ad ak al b⊗ₜ[k]cf k aa ad ak al (c•a) =
      c•(aT k aa ad ak al b⊗ₜ[k]cf k aa ad ak al a)
     rw[map_smul,TensorProduct.tmul_smul]})
  (fun dw eg f8 gl=>by
   simp only[TensorProduct.lift.tmul,LinearMap.coe_mk,AddHom.coe_mk,map_mul,
    Algebra.TensorProduct.tmul_mul_tmul])
  (by
    change aT k aa ad ak al 1⊗ₜ[k]cf k aa ad ak al 1=1
    rw[map_one,map_one];rfl)
private theorem hH (k : Type u) [aY k] (aa ad ak al : ℕ) (a : ChainAlg k aa ad ak al) :
 aT k ad aa al ak (cf k aa ad ak al a)=a :=
 b9 (ay fun v=>ac a.vert (df aa ad v)) (ay fun b=>ac a.arr (dq aa ad ak al b))
private noncomputable def gd (k : Type u) [aY k] (aa ad ak al : ℕ) :
 av k (ChainAlg k aa ad ak al) (ChainAlg k aa ad ak al)ᵐᵒᵖ ≃ₐ[k]
 TensorProduct k (ChainAlg k ad aa al ak) (ChainAlg k ad aa al ak)ᵐᵒᵖ :=
 AlgEquiv.ofAlgHom (gD k aa ad ak al) (gD k ad aa al ak) (Algebra.TensorProduct.ext
   (AlgHom.ext fun b=>by
    change aT k aa ad ak al (cf k ad aa al ak b)⊗ₜ[k] cf k aa ad ak al (aT k ad aa al ak 1)=b⊗ₜ[k]1
    rw[hH,map_one,map_one])
   (AlgHom.ext fun a=>by
    change aT k aa ad ak al (cf k ad aa al ak 1)⊗ₜ[k] cf k aa ad ak al (aT k ad aa al ak a)=1⊗ₜ[k]a
    rw[map_one,map_one]
    refine ac (1⊗ₜ[k] ·) (et (b9 (ay fun v=>ac a.unop.vert (df ad aa v))
     (ay fun c=>ac a.unop.arr (dq ad aa al ak c))))))
  (Algebra.TensorProduct.ext (AlgHom.ext fun a=>by
    change aT k ad aa al ak (cf k aa ad ak al a)⊗ₜ[k] cf k ad aa al ak (aT k aa ad ak al 1)=a⊗ₜ[k]1
    rw[hH,map_one,map_one])
   (AlgHom.ext fun b=>by
    change aT k ad aa al ak (cf k aa ad ak al 1)⊗ₜ[k] cf k ad aa al ak (aT k aa ad ak al b)=1⊗ₜ[k]b
    rw[map_one,map_one]
    refine ac (1⊗ₜ[k] ·) (et (b9 (ay fun v=>ac b.unop.vert (df aa ad v))
     (ay fun c=>ac b.unop.arr (dq aa ad ak al c))))))
private noncomputable def fi (k : Type u) [aY k] (aa ad ak al : ℕ) (W : ModuleCat.{u}
 (av k (ChainAlg k aa ad ak al) (ChainAlg k aa ad ak al)ᵐᵒᵖ)) : ModuleCat.{u}
 (av k (ChainAlg k ad aa al ak) (ChainAlg k ad aa al ak)ᵐᵒᵖ) :=
 (aZ (gd k ad aa al ak).toRingHom).obj W
private theorem fw (k : Type u) [aY k] (aa ad ak al : ℕ) (W : ModuleCat.{u}
 (av k (ChainAlg k aa ad ak al) (ChainAlg k aa ad ak al)ᵐᵒᵖ))
 (hW : IsDirectRealisingBimodule k (ChainAlg k aa ad ak al) W) :
 IsDirectRealisingBimodule k (ChainAlg k ad aa al ak) (fi k aa ad ak al W):=by
 let A:=ChainAlg k aa ad ak al;let B:=ChainAlg k ad aa al ak;let W':=fi k aa ad ak al W
 let eBA:=(aT k ad aa al ak).symm.toRingEquiv;let eAB:=(aT k aa ad ak al).toRingEquiv
 let YL:ModuleCat.{u} B:=(aZ eAB.symm.toRingHom).obj (bc k A W)
 let YR:ModuleCat.{u} Bᵐᵒᵖ:=(aZ eBA.symm.toRingHom).obj (bo k A W);let iL:bo k B W'≅YL:=
  {hom:=ofHom (X:=bo k B W') (Y:=YL)
    {toFun:=fun w=>w,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
   inv:=ofHom (X:=YL) (Y:=bo k B W')
    {toFun:=fun w=>w,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
   hom_inv_id:=rfl,inv_hom_id:=rfl}
 let iR:bc k B W'≅YR:=
  {hom:=ofHom (X:=bc k B W') (Y:=YR)
    {toFun:=fun w=>w,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
   inv:=ofHom (X:=YR) (Y:=bc k B W')
    {toFun:=fun w=>w,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
   hom_inv_id:=rfl,inv_hom_id:=rfl}
 rcases hW with⟨hind,hbL,kC,hpL,hpR⟩
 exact⟨dX (b0 (gd k ad aa al ak).toRingEquiv) W hind,bV iL.symm (cL eAB.symm _ kC),
  bV iR.symm (cL eBA.symm _ hbL),
  (projectiveDimension_eq_of_iso iL).trans ((cC eAB.symm _).trans (hpR.trans (ei eAB).1)),
  (projectiveDimension_eq_of_iso iR).trans ((cC eBA.symm _).trans (hpL.trans (ei eBA).1))⟩
private theorem du {a b r s : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (μ : a1 a b → ℕ) (v : Fin (a + b + 2)) :
 (∑ I,μ I*aO r s I v) =if v.1=0 then(1+r)*(μ .tM + μ (.proj ⟨0,by omega⟩)) else if hv1:1≤v.1 then
 if v.1=a+b + 1 then (1+s) * μ (.proj ⟨a+b + 1,by omega⟩) + μ (.proj ⟨a+b,by omega⟩)
 else if v.1=a+1 then μ (.proj ⟨a+1,by omega⟩) + μ .sQ + μ .aM else if v.1=a+2 then
 μ (.proj ⟨a+2,by omega⟩) + μ (.proj ⟨a+1,by omega⟩) + μ .sQ + μ .aM else if a+3≤v.1 then
 μ (.proj v) + μ (.proj ⟨v.1-1,by omega⟩) else if v.1=a then
 μ (.proj ⟨a,by omega⟩) + μ (.proj ⟨a-1,by omega⟩) + μ (.proj ⟨a+1,by omega⟩) +μ .aM
 else if v.1=a-1 then μ (.proj ⟨a-1,by omega⟩) + μ (.proj ⟨a-2,by omega⟩) +
 μ (.cS ⟨a-2,by omega⟩) + μ .aM else if i6:v.1 < a-1 then
 μ (.proj v) + μ (.proj ⟨v.1-1,by omega⟩) + μ (.cS ⟨v.1-1,by omega⟩) else 0 else 0:=by
 have hsplit:(∑ I:a1 a b,μ I*aO r s I v) =(∑ w:Fin (a+b+2),μ (.proj w)*aO r s (.proj w) v) +
   (∑ i:Fin (a-1),μ (.cS i)*aO r s (.cS i) v) +
   μ .tM*aO r s .tM v +
   μ .sQ*aO r s .sQ v +
   μ .aM*aO r s .aM v:=by
  let σ : Fin (a+b+2)⊕Fin (a-1)⊕Fin 3≃a1 a b:=
   {toFun:=fun x=>match x with
     | Sum.inl w=>.proj w|Sum.inr (Sum.inl i)=>.cS i
     | Sum.inr (Sum.inr ⟨0,_⟩)=>.tM|Sum.inr (Sum.inr ⟨1,_⟩)=>.sQ
     | Sum.inr (Sum.inr ⟨_+2,_⟩)=>.aM
    invFun:=fun I=>match I with
     | .proj w=>ai w|.cS i=>aj (ai i)
     | .tM=>aj (aj 0)|.sQ=>aj (aj 1)
     | .aM=>aj (aj 2)
    left_inv:=fun x=>by
     rcases x with _|(_|⟨n,hn⟩)
     · rfl
     · rfl
     · match n with | 0 | 1 | 2=>rfl|_+3=>omega
    right_inv:=fun I=>by cases I<;>rfl}
  rw[← Equiv.sum_comp σ,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_three]
  change(∑ w,μ (.proj w)*aO r s (.proj w) v) +((∑ i,μ (.cS i)*aO r s (.cS i) v) +
   (μ .tM*aO r s .tM v+μ .sQ*aO r s .sQ v +μ .aM*aO r s .aM v))=_;ring
 rw[hsplit]
 have kV:∀(kL:Fin (a+b+2)) (c : ℕ),(∀ w,aO r s (.proj w) v=if w=kL then c else 0) →
   (∑ w,μ (.proj w)*aO r s (.proj w) v)=c * μ (.proj kL):=fun kL c h=>by
  simp only[h,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte];ring
 have nI:∀(ko kr:Fin (a+b+2)) (fS fQ : ℕ),ko≠kr →(∀ w,aO r s (.proj w) v =
    if w=ko then fS else if w=kr then fQ else 0) →
   (∑ w,μ (.proj w)*aO r s (.proj w) v) =
    fS * μ (.proj ko)+fQ * μ (.proj kr):=fun ko kr fS fQ hne h=>by
  have h':∀ w,μ (.proj w)*aO r s (.proj w) v =(if w=ko then fS * μ (.proj w) else 0) +
    (if w=kr then fQ * μ (.proj w) else 0):=fun w=>by
   rw[h w];by_cases h1:w=ko
   · subst h1;rw[if_pos rfl,if_pos rfl,if_neg hne];ring
   · rw[if_neg h1,if_neg h1];by_cases h2:w=kr<;>simp [h2,mul_comm]
  simp only[h',Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
 have mA:(∀ i:Fin (a-1),v.1≠i.1+1) →(∑ i:Fin (a-1),μ (.cS i)*aO r s (.cS i) v)=0:=
  fun h=>aq fun i _=>by dsimp [aO];rw[if_neg (h i),mul_zero]
 have mD:∀(er:Fin (a-1)),v.1=er.1+1 →(∑ i:Fin (a-1),μ (.cS i)*aO r s (.cS i) v) =
    μ (.cS er):=fun er hi=>by
  refine(az er (fun i _ hne=>?_) (fun h=>absurd (aI _) h)).trans ?_
  · dsimp [aO];rw[if_neg (fun hc=>hne (Fin.ext (by omega))),mul_zero]
  · dsimp [aO];rw[if_pos hi,mul_one]
 have fext:∀{x y:Fin (a+b+2)},(x=y)↔x.1=y.1:=⟨fun h=>ac Fin.val h,aX⟩;by_cases h0:v.1=0
 · rw[aw h0,kV ⟨0,by omega⟩ (1+r) fun w=>by
     dsimp [aO];rw[if_pos h0];simp only[fext];rfl,
    mA (by omega)]
   dsimp [aO];rw[if_pos h0,if_neg (by omega),if_neg (by omega)];ring
 · rw[if_neg h0,dif_pos (by omega)]
   by_cases hN:v.1=a+b+1
   · rw[aw hN,nI ⟨a+b+1,by omega⟩ ⟨a+b,by omega⟩ (1+s) 1
       (fun hc=>by have:=fext.mp hc;dsimp at this;omega) fun w=>by
       dsimp [aO];rw[if_neg h0,if_pos hN];simp only[fext],
      mA (by omega)]
     dsimp [aO];rw[if_neg h0,if_neg (by omega),if_neg (by omega)];ring
   · rw[if_neg hN];by_cases mv:v.1=a+1
     · rw[aw mv,kV ⟨a+1,by omega⟩ 1 fun w=>by
         dsimp [aO];rw[if_neg h0,if_neg hN,if_neg (by omega),if_pos mv];simp only[fext],
        mA (by omega)]
       dsimp [aO];rw[if_neg h0,if_pos (by omega),if_pos (by omega)];ring
     · rw[if_neg mv]
       have gE:v.1≠a→(∑ w,μ (.proj w)*aO r s (.proj w) v) =
         μ (.proj v)+μ (.proj ⟨v.1-1,by omega⟩):=fun rO=>by
        have h:=nI v ⟨v.1-1,by omega⟩ 1 1
         (fun hc=>by have:=fext.mp hc;dsimp at this;omega) fun w=>by
         dsimp [aO];rw[if_neg h0,if_neg hN,if_neg rO,if_neg mv];simp only[fext];by_cases hw1:w.1=v.1
         · rw[if_pos (Or.inl hw1.symm),if_pos hw1]
         · rw[if_neg hw1];by_cases o0:w.1=v.1-1
           · rw[if_pos (Or.inr (by omega)),if_pos o0]
           · rw[if_neg (by omega),if_neg o0]
        simpa using h
       by_cases n6:v.1=a+2
       · rw[if_pos n6,gE (by omega),mA (by omega)]
         have qp : μ (.proj v)+μ (.proj ⟨v.1-1,by omega⟩) =
           μ (.proj ⟨a+2,by omega⟩)+μ (.proj ⟨a+1,by omega⟩):=
          a7 (· + ·) (ac (fun u=>μ (.proj u)) (aX n6))
           (ac (fun u=>μ (.proj u)) (aX (by dsimp;omega)))
         rw[qp];dsimp [aO];rw[if_neg h0,if_pos (by omega),if_pos (by omega)];ring
       · rw[if_neg n6];by_cases rl:a+3≤v.1
         · rw[if_pos rl,gE (by omega),mA (by omega)]
           dsimp [aO];rw[if_neg h0,if_neg (by omega),if_neg (by omega)];ring
         · rw[if_neg rl];by_cases ow:v.1=a
           · rw[if_pos ow,mA (by omega)]
             let w0:Fin (a+b+2):=⟨a,by omega⟩
             let w1:Fin (a+b+2):=⟨a-1,by omega⟩
             let w2:Fin (a+b+2):=⟨a+1,by omega⟩
             have h3:∀ w,μ (.proj w)*aO r s (.proj w) v =
               (if w=w0 then μ (.proj w) else 0)+(if w=w1 then μ (.proj w) else 0) +
               (if w=w2 then μ (.proj w) else 0):=fun w=>by
              dsimp [aO];rw[if_neg h0,if_neg hN,if_pos ow];simp only[fext,w0,w1,w2]
              by_cases g0:w.1=a
              · rw[if_pos (Or.inl g0),if_pos g0,if_neg (by omega),if_neg (by omega)];ring
              · by_cases g1:w.1=a-1
                · rw[if_pos (Or.inr (Or.inl g1)),if_neg g0,if_pos g1,if_neg (by omega)];ring
                · by_cases g2:w.1=a+1
                  · rw[if_pos (Or.inr (Or.inr g2)),if_neg g0,if_neg g1,if_pos g2];ring
                  · rw[if_neg (by omega),if_neg g0,if_neg g1,if_neg g2];ring
             simp only[h3,bu,Finset.sum_ite_eq',aI, ↓reduceIte];dsimp [aO]
             rw[if_neg h0,if_neg (by omega),if_pos (by omega)];ring
           · rw[if_neg ow];by_cases mU:v.1=a-1
             · rw[if_pos mU,gE ow,mD ⟨a-2,by omega⟩ (by dsimp;omega)]
               have qp : μ (.proj v)+μ (.proj ⟨v.1-1,by omega⟩) =
                 μ (.proj ⟨a-1,by omega⟩)+μ (.proj ⟨a-2,by omega⟩):=
                a7 (· + ·) (ac (fun u=>μ (.proj u)) (aX mU))
                 (ac (fun u=>μ (.proj u)) (aX (by dsimp;omega)))
               rw[qp];dsimp [aO];rw[if_neg h0,if_neg (by omega),if_pos (by omega)];ring
             · rw[am mU,dif_pos (by omega),gE ow,
                mD ⟨v.1-1,by omega⟩ (by dsimp;omega)]
               dsimp [aO];rw[if_neg h0,if_neg (by omega),if_neg (by omega)];ring
private theorem i3 {aa ad ak al : ℕ} (aQ : 2 ≤ aa) (aV : 2 ≤ ad) (b3 : 2 ≤ ak)
 (μ : a1 ad aa → ℕ) (hμ : ∀ I, μ I ≤ 1)
 (kk : ∀ v : Fin (ad + aa + 2), (1 + ak) ∣ ∑ I, μ I * aO al ak I v)
 (hsum : (∑ v : Fin (ad + aa + 2), ∑ I, μ I * aO al ak I v) ≤ 2 * (1 + ak)) : (∀ I:a1 ad aa,
 I ≠ .tM→I ≠ .proj ⟨ad+aa+1,by omega⟩ → μ I=0) ∧(∀ v:Fin (ad+aa+2),1≤v.1→v.1≤ad+aa →
 (∑ I,μ I*aO al ak I v)=0):=by
 let m:=1+ak;have rC:3≤m:=by omega
 let Z:Fin (ad+aa+2)→ℕ:=fun v=>∑ I,μ I*aO al ak I v
 have hZ:∀ n (hn:n<ad+aa+2),Z ⟨n,hn⟩ =if n=0 then(1+al)*(μ .tM+μ (.proj ⟨0,by omega⟩))
   else if hv1:1≤n then if n=ad+aa+1 then
     (1+ak) * μ (.proj ⟨ad+aa+1,by omega⟩)+μ (.proj ⟨ad+aa,by omega⟩)
    else if n=ad+1 then μ (.proj ⟨ad+1,by omega⟩)+μ .sQ+μ .aM
    else if n=ad+2 then μ (.proj ⟨ad+2,by omega⟩)+μ (.proj ⟨ad+1,by omega⟩)+μ .sQ+μ .aM
    else if ad+3≤n then μ (.proj ⟨n,hn⟩)+μ (.proj ⟨n-1,by omega⟩)
    else if n=ad then
     μ (.proj ⟨ad,by omega⟩)+μ (.proj ⟨ad-1,by omega⟩)+μ (.proj ⟨ad+1,by omega⟩) +
      μ .aM
    else if n=ad-1 then μ (.proj ⟨ad-1,by omega⟩)+μ (.proj ⟨ad-2,by omega⟩) +
      μ (.cS ⟨ad-2,by omega⟩)+μ .aM
    else if i6:n<ad-1 then μ (.proj ⟨n,hn⟩)+μ (.proj ⟨n-1,by omega⟩)+μ (.cS ⟨n-1,by omega⟩)
    else 0
   else 0:=fun n hn=>du aV aQ μ ⟨n,hn⟩
 have n3:∀ v,m ∣ Z v:=kk;have oA:∀{x : ℕ},m ∣ x→x<m→x=0:=fun⟨c,hc⟩ i6=>by
  rcases c with _|c;· omega
  · exfalso;have:m*1≤m*(c+1):=Nat.mul_le_mul_left m (by omega);omega
 have ji:∀{n : ℕ} (hn:n<ad+aa+2) {x : ℕ},Z ⟨n,hn⟩=x→x<m→x=0:=
  fun{n} hn {_} he i6=>oA (by have h:=n3 ⟨n,hn⟩;rwa[he]at h) i6
 have hZ1:Z ⟨ad+1,by omega⟩ =
   μ (.proj ⟨ad+1,by omega⟩)+μ .sQ+μ .aM:=by
  rw[hZ (ad+1),if_neg (by omega),dif_pos (by omega),if_neg (by omega),if_pos rfl]
 have jl:Z ⟨ad+1,by omega⟩=0:=by
  by_contra hne
  have rZ:Z ⟨ad+1,by omega⟩≤3:=by have:=hμ (.proj ⟨ad+1,by omega⟩);have:=hμ .sQ;have:=hμ .aM;omega
  have hm_eq:m=3∧Z ⟨ad+1,by omega⟩=3:=by
   have:m≤Z ⟨ad+1,by omega⟩:=Nat.le_of_dvd (by omega) (kk _);omega
  have j1 : μ (.proj ⟨ad+1,by omega⟩)=1∧μ .sQ=1∧μ .aM=1:=by
   have:=hμ (.proj ⟨ad+1,by omega⟩);have:=hμ .sQ;have:=hμ .aM;omega
  let u0:Fin (ad+aa+2):=⟨ad,by omega⟩
  let u1:Fin (ad+aa+2):=⟨ad+1,by omega⟩
  let u2:Fin (ad+aa+2):=⟨ad+2,by omega⟩
  have qZ:3≤Z u0:=by
   have he:Z u0=μ (.proj ⟨ad,by omega⟩)+μ (.proj ⟨ad-1,by omega⟩) +
     μ (.proj ⟨ad+1,by omega⟩)+μ .aM:=by
    rw[hZ ad,am (by omega),dif_pos (by omega),am (by omega),am (by omega),
     am (by omega),am (by omega),aw rfl]
   exact hm_eq.1 ▸ Nat.le_of_dvd (by omega) (kk u0)
  have sL:3≤Z u2:=by
   have he:Z u2=μ (.proj ⟨ad+2,by omega⟩)+μ (.proj ⟨ad+1,by omega⟩) +
     μ .sQ+μ .aM:=by
    rw[hZ (ad+2)];by_cases hN:ad+2=ad+aa+1
    · omega
    · rw[if_neg (by omega),dif_pos (by omega),if_neg hN,if_neg (by omega),if_pos rfl]
   omega
  let s3:fo (Fin (ad+aa+2)):={u0,u1,u2}
  have sD:u0≠u1:=fun hc=>by have:=ac Fin.val hc;dsimp [u0,u1]at this;omega
  have r5:u0≠u2:=fun hc=>by have:=ac Fin.val hc;dsimp [u0,u2]at this;omega
  have h12:u1≠u2:=fun hc=>by have:=ac Fin.val hc;dsimp [u1,u2]at this;omega
  have sG:∑ v∈s3,Z v=Z u0+(Z u1+Z u2):=by simp [s3,sD,r5,h12]
  have gA:∑ v∈s3,Z v≤∑ v:Fin (ad+aa+2),Z v:=Finset.sum_le_sum_of_subset (Finset.subset_univ s3)
  have hst:∑ v,Z v≤2*m:=hsum;have rW:Z u1=3:=hm_eq.2;have sO:m=3:=hm_eq.1;omega
 have kV : μ (.proj ⟨ad+1,by omega⟩)=0:=by have:=hZ1.symm.trans jl;omega
 have kW : μ .sQ=0:=by have:=hZ1.symm.trans jl;omega
 have oi : μ .aM=0:=by have:=hZ1.symm.trans jl;omega
 have m7:∀(n : ℕ) (_:n<aa),μ (.proj ⟨ad+1+n,by omega⟩)=0:=by
  intro n;induction n with
  | zero=>intro _;exact kV
  | succ t ih=>
   intro ht;have oR:=ih (by omega)
   have sx:Z ⟨ad+1+(t+1),by omega⟩=μ (.proj ⟨ad+1+(t+1),by omega⟩):=by
    rw[hZ (ad+1+(t+1)),am (by omega),dif_pos (by omega),am (by omega),
     am (by omega)]
    by_cases qr:t=0
    · subst qr;rw[if_pos rfl,kV,kW,oi,add_zero,add_zero,add_zero]
    · rw[if_neg (by omega),if_pos (by omega)]
      have hv:(⟨ad+1+(t+1)-1,by omega⟩:Fin (ad+aa+2)) =
        ⟨ad+1+t,by omega⟩:=aX rfl
      rw[hv,oR,add_zero]
   exact ji _ sx (by have:=hμ (.proj ⟨ad+1+(t+1),by omega⟩);omega)
 have hZd : μ (.proj ⟨ad,by omega⟩)=0∧μ (.proj ⟨ad-1,by omega⟩)=0:=by
  have he:Z ⟨ad,by omega⟩=μ (.proj ⟨ad,by omega⟩)+μ (.proj ⟨ad-1,by omega⟩):=by
   rw[hZ ad,am (by omega),dif_pos (by omega),am (by omega),am (by omega),
    am (by omega),am (by omega),aw rfl,kV,oi,a3,a3]
  have hz:=ji _ he (by
   have:=hμ (.proj ⟨ad,by omega⟩);have:=hμ (.proj ⟨ad-1,by omega⟩);omega)
  omega
 have mw:∀(r : ℕ) (_:r<ad),μ (.proj ⟨ad-1 - r,by omega⟩)=0 ∧
    (r+1<ad→μ (.cS ⟨ad-2 - r,by omega⟩)=0):=by
  intro r;induction r with
  | zero=>
   intro _;refine⟨hZd.2,fun _=>?_⟩
   have he:Z ⟨ad-1,by omega⟩ =
     μ (.proj ⟨ad-2,by omega⟩)+μ (.cS ⟨ad-2,by omega⟩):=by
    rw[hZ (ad-1),am (by omega),dif_pos (by omega),am (by omega),
     am (by omega),am (by omega),am (by omega),am (by omega),aw rfl,
     hZd.2,oi,bI,a3]
   have hz:=ji _ he (by
    have:=hμ (.proj ⟨ad-2,by omega⟩)
    have:=hμ (.cS ⟨ad-2,by omega⟩);omega)
   exact(Nat.add_eq_zero_iff.mp hz).2
  | succ t ih=>
   intro ht;have mn:=(ih (by omega)).1
   have he:Z ⟨ad-1 - t,by omega⟩=μ (.proj ⟨ad-1 - (t+1),by omega⟩) +
     μ (.cS ⟨ad-1 - (t+1),by omega⟩):=by
    rw[hZ (ad-1 - t),am (by omega),dif_pos (by omega),am (by omega),
     am (by omega),am (by omega),am (by omega),am (by omega)]
    by_cases qr:t=0
    · subst qr;rw[if_pos (show ad-1 - 0=ad-1 by omega),hZd.2,oi,zero_add,add_zero]
      exact a7 (· + ·) (ac (fun u=>μ (.proj u)) (aX (by dsimp;omega)))
       (ac (fun u=>μ (.cS u)) (aX (by dsimp;omega)))
    · rw[if_neg (by omega),dif_pos (by omega),mn,zero_add]
      exact a7 (· + ·) (ac (fun u=>μ (.proj u)) (aX (by dsimp;omega)))
       (ac (fun u=>μ (.cS u)) (aX (by dsimp;omega)))
   have hz:=ji _ he (by
    have:=hμ (.proj ⟨ad-1 - (t+1),by omega⟩)
    have:=hμ (.cS ⟨ad-1 - (t+1),by omega⟩);omega)
   have rd : μ (.proj ⟨ad-1 - (t+1),by omega⟩)=0:=by omega
   refine⟨rd,fun rg=>?_⟩
   have sr:Z ⟨ad-1 - (t+1),by omega⟩=μ (.proj ⟨ad-2 - (t+1),by omega⟩) +
     μ (.cS ⟨ad-2 - (t+1),by omega⟩):=by
    rw[hZ (ad-1 - (t+1)),am (by omega),dif_pos (by omega),am (by omega),
     am (by omega),am (by omega),am (by omega),am (by omega),
     am (by omega),dif_pos (by omega),rd,bI]
    exact a7 (· + ·) (ac (fun u=>μ (.proj u)) (aX (by dsimp;omega)))
     (ac (fun u=>μ (.cS u)) (aX (by dsimp;omega)))
   have sK:=ji _ sr (by
    have:=hμ (.proj ⟨ad-2 - (t+1),by omega⟩)
    have:=hμ (.cS ⟨ad-2 - (t+1),by omega⟩);omega)
   omega
 have hI:∀ I:a1 ad aa,I≠.tM→I≠.proj ⟨ad+aa+1,by omega⟩→μ I=0:=by
  intro I h1 h2;cases I with
  | tM=>exact absurd rfl h1
  | sQ=>exact kW
  | aM=>exact oi
  | cS i=>
   have h:=(mw (ad-2 - i.1) (by omega)).2 (by omega)
   have hi:(⟨ad-2 - (ad-2 - i.1),by omega⟩:Fin (ad-1))=i:=
    aX (by dsimp;omega)
   rwa[hi]at h
  | proj w=>
   by_cases hw1:w.1<ad
   · have h:=(mw (ad-1 - w.1) (by omega)).1
     have hw:(⟨ad-1 - (ad-1 - w.1),by omega⟩:Fin (ad+aa+2))=w:=
      aX (by dsimp;omega)
     rwa[hw]at h
   · by_cases o0:w.1=ad
     · have hw:w=⟨ad,by omega⟩:=aX o0;rw[hw];exact hZd.1
     · have sI:w.1≠ad+aa+1:=fun hc=>h2 (ac a1.proj (aX hc));have h:=m7 (w.1-(ad+1)) (by omega)
       have hw:(⟨ad+1+(w.1-(ad+1)),by omega⟩:Fin (ad+aa+2))=w:=
        aX (by dsimp;omega)
       rwa[hw]at h
 refine⟨hI,fun v hv1 hv2=>aq fun I _=>?_⟩
 by_cases h1:I=.tM
 · subst h1;dsimp [aO];rw[if_neg (by omega),mul_zero]
 · by_cases h2:I=.proj ⟨ad+aa+1,by omega⟩
   · subst h2;dsimp [aO];rw[if_neg (by omega),if_neg (by omega)]
     split_ifs<;>omega
   · rw[hI I h1 h2,zero_mul]
private def fc {A : Type u} [Ring A] (M : Type u)
 [aD M] [Module A M] (e : M →ₗ[A] M) (he : ∀ x, e (e x) = e x) :
 (↥(bD (dr-e)) × ↥(bD e))≃ₗ[A]M where
 toFun p:=p.1.1+p.2.1
 invFun x:=(⟨e x,sub_eq_zero.mpr (he x).symm⟩,
  ⟨x-e x,by change e (x-e x)=0;rw[map_sub,he x,sub_self]⟩)
 map_add' p q:=by change(p.1.1+q.1.1)+(p.2.1+q.2.1)=_;abel
 map_smul' a p:=by change a•p.1.1+a•p.2.1=a•(p.1.1+p.2.1);rw[smul_add]
 left_inv p:=by
  have h1:e p.1.1=p.1.1:=(sub_eq_zero.mp p.1.2).symm;have h2:e p.2.1=0:=p.2.2
  refine co (aK ?_) (aK ?_)
  · change e (p.1.1+p.2.1)=p.1.1;rw[map_add,h1,h2,add_zero]
  · change p.1.1+p.2.1-e (p.1.1+p.2.1)=p.2.1;rw[map_add,h1,h2,add_zero];abel
 right_inv x:=by change e x+(x-e x)=x;abel
private def eh {A : Type u} [Ring A] {ι : Type} [aH ι]
 (F : ι → Type u) [∀ i, aD (F i)] [∀ i, Module A (F i)]
 (μ : ι → ℕ) (er : ι) (h1 : μ er = 1) (h0 : ∀ i, i ≠ er → μ i = 0) :
 F er≃ₗ[A]∀ i,Fin (μ i)→F i where
 toFun x i r:=if h:i=er then h ▸ x else False.elim (by rw[h0 i h]at r;exact r.elim0)
 invFun g:=g er ⟨0,by omega⟩
 map_add' x y:=ay fun i=>ay fun r=>by
  by_cases h:i=er
  · subst h;simp
  · exact False.elim (by rw[h0 i h]at r;exact r.elim0)
 map_smul' a x:=ay fun i=>ay fun r=>by
  by_cases h:i=er
  · subst h;simp
  · exact False.elim (by rw[h0 i h]at r;exact r.elim0)
 left_inv x:=dif_pos rfl
 right_inv g:=ay fun i=>ay fun r=>by
  by_cases h:i=er
  · subst h;dsimp only;rw[dif_pos rfl];exact ac (g i) (aX (by omega))
  · exact False.elim (by rw[h0 i h]at r;exact r.elim0)
private theorem fk (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 2 ≤ ad) (b3 : 2 ≤ ak) (b2 : 1 ≤ al) (W : ModuleCat.{u}
 (av k (ChainAlg k aa ad ak al) (ChainAlg k aa ad ak al)ᵐᵒᵖ))
 (hW : IsDirectRealisingBimodule k (ChainAlg k aa ad ak al) W) : let QL:=chainQuiver aa ad ak al
 let QR:=chainQuiver ad aa al ak;let A:=ChainAlg k aa ad ak al;let B:=ChainAlg k ad aa al ak
 let eR:=aT k aa ad ak al;let WL:=bo k A W
 let WB:ModuleCat.{u} B:=(aZ eR.symm.toRingHom).obj (bc k A W)
 let me:WB→ₗ[B]WB:=
   {toFun:=fun w:W=>(ax (aE k QL (bd 0 (by omega))) :
      av k A Aᵐᵒᵖ)•w
    map_add':=fun x y:W=>b1 _ x y
    map_smul':=fun b (w:W)=>cz W _ (eR.symm b) w}
  let N0:cc B WB:=bD (dr-me)
  ∃(μL:a1 aa ad→ℕ) (μ : a1 ad aa→ℕ),(∀ I,μL I≤1)∧μL .tM=1 ∧
   c8 ((∀ I,Fin (μL I)→aR k ak al aQ (by omega) I)≃ₗ[A]WL) ∧
   Module.Finite k (aU k QL WL) ∧
   (∀ I,μ I≤1) ∧
   c8 ((∀ I,Fin (μ I)→aR k al ak aV (by omega) I)≃ₗ[B] ↥N0) ∧
   (∀ I,I≠.tM→I≠.proj ⟨ad+aa+1,by omega⟩→μ I=0) ∧
   (∀ v:Fin (ad+aa+2),1≤v.1→v.1≤ad+aa →Module.finrank k (bb k QR ⟨v⟩ ↥N0)=0) ∧
   Module.finrank k (bb k QR ⟨0,by omega⟩ ↥N0)=(1+al) * μ .tM ∧
   Module.finrank k (bb k QR ⟨ad+aa+1,by omega⟩ ↥N0) =
    (1+ak) * μ (.proj ⟨ad+aa+1,by omega⟩) ∧
   (1+al) * μ .tM+(1+ak) * μ (.proj ⟨ad+aa+1,by omega⟩) =
    (1+ak)*(1+μL (.proj ⟨0,by omega⟩)) ∧
   (μL (.proj ⟨0,by omega⟩)=0 →
    ∀ w:W,(ax (aE k QL (bd 0 (by omega))) :
     TensorProduct k A Aᵐᵒᵖ)•w=w):=by
 intro QL QR A B eR WL WB me N0;rcases hW with⟨lG,hbasL,hbasR,hpdL,hpdR⟩
 obtain⟨hfL,_,hfR,_⟩:=chainAlg_finitisticDimension k (d₁:=aa) (d₂:=ad)
  (by omega) (by omega) (by omega:1≤ak) b2
 rw[hfL]at hpdL;rw[hfR]at hpdR
 have mJ:projectiveDimension WL≠⊤:=by
  rw[hpdL];exact fun hc=>ENat.natCast_ne_top _ (WithBot.coe_eq_coe.mp hc)
 have oe:IsBasicModule WB:=cL eR.symm.toRingEquiv _ hbasR
 have lp:projectiveDimension WB=(ad : ℕ):=(cC eR.symm.toRingEquiv _).trans hpdR
 have ov:projectiveDimension WB≠⊤:=by
  rw[lp];exact fun hc=>ENat.natCast_ne_top _ (WithBot.coe_eq_coe.mp hc)
 have lD:∀(v:aN aa ad) (w:W),(ax (aE k QL v):av k A Aᵐᵒᵖ) •((ax (aE k QL v):av k A Aᵐᵒᵖ)•w) =
   (ax (aE k QL v):av k A Aᵐᵒᵖ)•w:=fun v w=>by
  rw[← mul_smul,← map_mul,a9,if_pos rfl]
 have lC:∀(v:aN ad aa) (w:W),(bw (eR.symm (aE k QR v)):av k A Aᵐᵒᵖ) •
    ((bw (eR.symm (aE k QR v)):av k A Aᵐᵒᵖ)•w) =
   (bw (eR.symm (aE k QR v)):av k A Aᵐᵒᵖ)•w:=fun v w=>by
  rw[← mul_smul,← map_mul,← map_mul,a9,if_pos rfl]
 have qK:(WL×↥(⊥ : cc A WL))≃ₗ[A]WL:=
  {toFun:=dt,invFun:=fun w=>(w,0),
   map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
   left_inv:=fun⟨_,z⟩=>co rfl (br 0 z),right_inv:=fun _=>rfl}
 obtain⟨μL,hμL,⟨nt⟩,hvdL,_,hpdL_iff⟩:=@ea k _ aa ad ak al aQ (by omega) (by omega) b2
   WL WL ↥(⊥ : cc A WL) _ WL.isModule _ WL.isModule _ inferInstance hbasL mJ qK
 have hμLtop : μL .tM=1:=hpdL_iff.mp hpdL
 let _:∀ J,Module (ae k QL) (aR (ad:=ad) k ak al aQ (by omega) J):=
  fun J=>(aR (ad:=ad) k ak al aQ (by omega) J).isModule
 have _:∀ J,Module.Finite k (aU k QL (aR (ad:=ad) k ak al aQ (by omega) J)):=fun J=>
  let C:=bv.{u} (ad:=ad) ak al aQ (by omega) J
  let _:=C.fin
  ca (
    {toFun:=fun f:C.ix→k=>⟨f⟩,invFun:=fun x=>x.val,
     map_add':=fun _ _=>rfl,
     map_smul':=fun c f=>aU.ext (ay fun x=>(by
     change c*f x=c*f x+∑ a,∑ z,(if C.sp a z=some x then(0:k)*f z else 0);simp)),
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl} :
    (C.ix→k)≃ₗ[k]aU k QL (aR (ad:=ad) k ak al aQ (by omega) J))
 have _:∀ J,Module.Finite k (aU k QL (Fin (μL J)→aR k ak al aQ (by omega) J)):=fun J=>
  ca (
    {toFun:=fun f=>⟨fun r=>(f r).val⟩,invFun:=fun x r=>⟨x.val r⟩,
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl} :
    (Fin (μL J)→aU k QL (aR k ak al aQ (by omega) J))≃ₗ[k]
     aU k QL (Fin (μL J)→aR k ak al aQ (by omega) J))
 have _:Module.Finite k (aU k QL (∀ J,Fin (μL J)→aR k ak al aQ (by omega) J)):=
  ca (
    {toFun:=fun f=>⟨fun J r=>(f J r).val⟩,invFun:=fun x J r=>⟨x.val J r⟩,
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl} :
    (∀ J,Fin (μL J)→aU k QL (aR k ak al aQ (by omega) J))≃ₗ[k]
     aU k QL (∀ J,Fin (μL J)→aR k ak al aQ (by omega) J))
 have jh:Module.Finite k (aU k QL WL):=ca (@dd k _ _ _ QL _ WL _ _ _ WL.isModule nt)
 have kb:Module.finrank k (bb k QL (bd 0 (by omega)) WL) =
   (1+ak)*(1+μL (.proj ⟨0,by omega⟩)):=by
  change Module.finrank k (bb k QL ⟨⟨0,by omega⟩⟩ WL)=_
  rw[hvdL ⟨0,by omega⟩,du aQ aV μL ⟨0,by omega⟩,if_pos rfl,hμLtop]
 obtain⟨μ,hμ,⟨eN0⟩,hvdN,htotN,_⟩:=@ea k _ ad aa al ak aV (by omega) b2 (by omega)
   WB ↥N0 ↥(bD me) _ WB.isModule _ inferInstance _ inferInstance oe ov
   (fc WB me (lD (bd 0 (by omega))))
 have jE:∀(c:k) (w:W),(ax (aF k A c):av k A Aᵐᵒᵖ)•w =
    (bw (eR.symm (aF k B c)):av k A Aᵐᵒᵖ)•w:=fun c w=>by
  have h1:(ax (aF k A c):av k A Aᵐᵒᵖ) =algebraMap k _ c:=rfl
  have h2:(bw (eR.symm (aF k B c)):av k A Aᵐᵒᵖ) =
    algebraMap k _ c:=by rw[AlgEquiv.commutes];exact includeRight.commutes c
  rw[h1,h2]
 have kk:∀ v:Fin (ad+aa+2),(1+ak) ∣ ∑ I,μ I*aO al ak I v:=fun v=>by
  rw[← hvdN v];let qw:@LinearMap A A _ _ (RingHom.id A) WL WL _ _ WL.isModule WL.isModule:=
   {toFun:=fun w:W=>(bw (eR.symm (aE k QR ⟨v⟩)):av k A Aᵐᵒᵖ)•w,map_add':=fun(x y:W)=>b1 _ x y
    map_smul':=fun a (w:W)=>(cz W a _ w).symm}
  let Rv:=bD (dr-qw)
  obtain⟨μR,_,_,pM,_,_⟩:=@ea k _ aa ad ak al aQ (by omega) (by omega) b2
    WL ↥Rv ↥(bD qw) _ WL.isModule _ inferInstance _ inferInstance hbasL mJ
    (@fc A _ WL _ WL.isModule qw (lC ⟨v⟩))
  let eqv:bb k QR ⟨v⟩ ↥N0≃ₗ[k]bb k QL ⟨⟨0,by omega⟩⟩ ↥Rv:=
   {toFun:=fun x=>⟨⟨⟨x.1.val.1,sub_eq_zero.mpr (ac Subtype.val x.2).symm⟩⟩,
      aK (sub_eq_zero.mp x.1.val.2).symm⟩
    invFun:=fun y=>⟨⟨⟨y.1.val.1,sub_eq_zero.mpr (ac Subtype.val y.2).symm⟩⟩,
      aK (sub_eq_zero.mp y.1.val.2).symm⟩
    map_add':=fun _ _=>rfl
    map_smul':=fun c x=>aK (aU.ext (aK (jE c x.1.val.1).symm))
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  rw[a8 eqv,pM ⟨0,by omega⟩,
   du aQ aV μR ⟨0,by omega⟩,aw rfl]
  exact dvd_mul_right (1+ak) _
 have kB:(∑ v:Fin (ad+aa+2),∑ I,μ I*aO al ak I v) =(1+ak)*(1+μL (.proj ⟨0,by omega⟩)):=by
  simp_rw[← hvdN];rw[← htotN,← kb];let eqv:aU k QR ↥N0≃ₗ[k]bb k QL (bd 0 (by omega)) WL:=
   {toFun:=fun x=>⟨⟨x.val.1⟩,(sub_eq_zero.mp x.val.2).symm⟩
    invFun:=fun y=>⟨⟨y.1.val,sub_eq_zero.mpr y.2.symm⟩⟩
    map_add':=fun _ _=>rfl
    map_smul':=fun c x=>aK (aU.ext (jE c x.val.1).symm)
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  exact a8 eqv
 obtain⟨iA,iH⟩:=i3 aQ aV b3 μ hμ kk (by
    rw[kB,Nat.mul_comm 2];have:=hμL (.proj ⟨0,by omega⟩)
    exact Nat.mul_le_mul_left _ (by omega))
 have hZ0:Module.finrank k (bb k QR ⟨0,by omega⟩ ↥N0)=(1+al) * μ .tM:=by
  rw[hvdN,du aV aQ μ ⟨0,by omega⟩,aw rfl,
   iA (.proj ⟨0,by omega⟩) (fun hc=>nomatch hc)
    (fun hc=>by
     have:=ac (fun x=>match x with|.proj w=>w.1|_=>0) hc;dsimp at this;omega),a3]
 have hZN:Module.finrank k (bb k QR ⟨ad+aa+1,by omega⟩ ↥N0) =
   (1+ak) * μ (.proj ⟨ad+aa+1,by omega⟩):=by
  rw[hvdN,du aV aQ μ ⟨ad+aa+1,by omega⟩,
   am (show ad+aa+1≠0 by omega),dif_pos (show 1≤ad+aa+1 by omega),aw rfl,
   iA (.proj ⟨ad+aa,by omega⟩) (fun hc=>nomatch hc)
    (fun hc=>by
     have:=ac (fun x=>match x with|.proj w=>w.1|_=>0) hc;dsimp at this;omega),a3]
 have eU:(1+al) * μ .tM+(1+ak) * μ (.proj ⟨ad+aa+1,by omega⟩) =
   (1+ak)*(1+μL (.proj ⟨0,by omega⟩)):=by
  rw[← kB,← hZ0,← hZN];simp_rw[← hvdN];let v0:Fin (ad+aa+2):=⟨0,by omega⟩
  let vN:Fin (ad+aa+2):=⟨ad+aa+1,by omega⟩
  have hne:v0≠vN:=fun hc=>by have:=ac Fin.val hc;dsimp [v0,vN]at this;omega
  have hsub:(∑ v∈({v0,vN}:fo _),Module.finrank k (bb k QR ⟨v⟩ ↥N0)) =
    ∑ v:Fin (ad+aa+2),Module.finrank k (bb k QR ⟨v⟩ ↥N0):=
   Finset.sum_subset (Finset.subset_univ _) fun v _ hv=>by
    simp only[Finset.mem_insert,Finset.mem_singleton,not_or]at hv
    have h1:v.1≠0:=fun hc=>hv.1 (aX hc);have h2:v.1≠ad+aa+1:=fun hc=>hv.2 (aX hc)
    exact(hvdN v).trans (iH v (by omega) (by omega))
  rw[← hsub,Finset.sum_pair hne]
 refine⟨μL,μ,hμL,hμLtop,⟨nt⟩,jh,hμ,⟨eN0⟩,iA,
  fun v h1 h2=>(hvdN v).trans (iH v h1 h2),hZ0,hZN,eU,fun o5=>?_⟩
 let e0:A:=aE k QL (bd 0 (by omega))
 let a0:ChainArr.{u} aa ad ak al:=.leftStep ⟨0,by omega⟩
 let _:Module A WL:=WL.isModule;have l4:Module.finrank k (bK k QL a0 WL)=0:=by
  rw[← fz k QL a0 nt,cq];refine aq fun J _=>?_
  rw[cq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  cases J with
  | proj w=>
   change μL (.proj w)*Module.finrank k (bK k QL a0 (aC k QL ⟨w⟩))=0;rw[cY];by_cases hw:w.1=0
   · have tw:w=⟨0,by omega⟩:=aX hw;rw[tw,o5,zero_mul]
   · rw[am (fun hc=>hw (ac (fun z:aN aa ad=>z.down.1) hc).symm),a2]
  | cS i=>
   change μL _*Module.finrank k (bK k QL a0 ((bN QL _).m k))=0
   rw[bT k (bN QL _) a0 fun _=>rfl,mul_zero]
  | tM=>
   change μL _*Module.finrank k (bK k QL a0 ((bX aa ad ak al).m k))=0
   rw[bT k (bX aa ad ak al) a0 fun⟨x⟩=>by cases x<;>rfl,
    a2]
  | sQ=>
   change μL _*Module.finrank k (bK k QL a0 ((cw aa ad ak al).m k))=0
   rw[bT k (cw aa ad ak al) a0 fun⟨⟨n,_⟩⟩=>by match n with | 0 | 1|_+2=>rfl,a2]
  | aM=>
   change μL _ *Module.finrank k (bK k QL a0 ((cu aa ad ak al aQ (by omega)).m k))=0
   rw[bT k (cu aa ad ak al aQ (by omega)) a0 fun⟨⟨n,_⟩⟩=>by
    match n with
    | 0=>exact am (show 0≠aa-1 by omega)
    | 1 | 2|_+3=>rfl,a2]
 have ld:∀ w:W,(ax (aW k QL a0):av k A Aᵐᵒᵖ)•w =0:=fun w=>by
  have _:Module.Finite k (aU k QL WL):=jh;have hs:ds (bK k QL a0 WL):=Module.finrank_zero_iff.mp l4
  exact ac (fun z:bK k QL a0 WL=>z.1.val) (hs.elim ⟨⟨_⟩,w,rfl⟩ 0)
 have iP:∀(P:A→Prop),P 0→(∀ x y,P x→P y→P (x+y)) →(∀(c:k) x,P x→P (c•x))→(∀ v,P (aE k QL v)) →
   (∀ a,P (aW k QL a))→∀ x,P x:=fun P h0 gB iE hv ha x=>by
  rw[dD k QL x]
  exact gB _ _ (Finset.sum_induction _ P gB h0 fun v _=>iE _ _ (hv v))
   (Finset.sum_induction _ P gB h0 fun a _=>iE _ _ (ha a))
 have en:∀(x y:A) (w:W),(ax x:av k A Aᵐᵒᵖ) •((ax y:av k A Aᵐᵒᵖ)•w) =
   (ax (x*y):av k A Aᵐᵒᵖ)•w:=fun x y w=>by
  rw[← mul_smul,← map_mul]
 refine gw W lG e0 (by rw[a9,if_pos rfl]) ?_ ?_ ?_
 · intro x w hw
   refine iP (fun r=>(ax e0:av k A Aᵐᵒᵖ) •((ax r:av k A Aᵐᵒᵖ)•w) =(ax r:av k A Aᵐᵒᵖ)•w)
    (by simp) (fun r s hr hs=>by simp only[map_add,add_smul,smul_add,hr,hs])
    (fun c r hr=>by
     have kp:e0*(c•r)=c•(e0*r):=mul_smul_comm c e0 r
     have i8:∀ s:A,(ax (c•s):av k A Aᵐᵒᵖ)•w =(ax (aF k A c):av k A Aᵐᵒᵖ) •
        ((ax s:av k A Aᵐᵒᵖ)•w):=fun s=>by
      rw[en,Algebra.smul_def]
     rw[en,kp,i8,← en,hr,← i8])
    (fun v=>by
     rw[en,a9];by_cases h:bd 0 (by omega)=v
     · rw[← h,if_pos rfl,hw]
     · rw[am h,bk,bL,← hw,en,a9,am (Ne.symm h),bk,bL])
    (fun a=>by
     cases a with
     | leftLoop r=>
      rw[en,cb,if_pos (ULift.ext _ _ (Fin.ext (rfl:(0 : ℕ)=0)))]
     | leftStep i=>
      by_cases hi:i.1=0
      · have ha:ChainArr.leftStep i=a0:=ac ce (aX hi);rw[ha,ld w,smul_zero]
      · rw[← hw,en (aW k QL _),bU,am (fun hc=>hi (ac (fun z:aN aa ad=>z.down.1) hc)),bk,bL,cm]
     | _=>
      rw[← hw,en (aW k QL _),bU,am (fun hc=>by
        have:=ac (fun z:aN aa ad=>z.down.1) hc
        dsimp [QL,chainQuiver,bd]at this;omega),
       bk,bL,cm]) x
 · intro x w hw
   refine iP (fun r=>(ax e0:av k A Aᵐᵒᵖ) •((ax r:av k A Aᵐᵒᵖ)•w)=0)
    (by simp) (fun r s hr hs=>by simp only[map_add,add_smul,smul_add,hr,hs,add_zero])
    (fun c r hr=>by rw[en,mul_smul_comm c e0 r,Algebra.smul_def,← en,← en e0 r,hr,cm])
    (fun v=>by
     rw[en,a9];by_cases h:bd 0 (by omega)=v
     · rw[if_pos h,hw]
     · rw[if_neg h,map_zero,zero_smul])
    (fun a=>by
     cases a with
     | leftLoop r=>
      have hs:aW k QL (.leftLoop r)=aW k QL (.leftLoop r)*e0:=by
       rw[bU,if_pos (ULift.ext _ _ (Fin.ext (rfl:(0 : ℕ)=0)))]
      rw[hs,← en,hw,smul_zero,smul_zero]
     | _=>
      rw[en,cb,am (fun hc=>by
        have:=ac (fun z:aN aa ad=>z.down.1) hc
        dsimp [QL,chainQuiver,bd]at this;omega),
       bk,bL]) x
 · have jw:0<Module.finrank k (bb k QL (bd 0 (by omega)) WL):=by
    rw[kb];exact Nat.mul_pos (by omega) (by omega)
   obtain⟨x,hx⟩:=@exists_ne _ (Module.nontrivial_of_finrank_pos jw)
    (0:bb k QL (bd 0 (by omega)) WL)
   have heq:e0•(x.1.val:WL)=x.1.val:=x.2;exact⟨x.1.val,fun hc=>hx (aK (aU.ext (heq.symm.trans hc)))⟩
private theorem eF (k : Type u) [aY k] {aa ad ak al : ℕ}
 (aQ : 2 ≤ aa) (aV : 2 ≤ ad) (b2 : 1 ≤ al) (qy : al < ak) (W : ModuleCat.{u}
 (av k (ChainAlg k aa ad ak al) (ChainAlg k aa ad ak al)ᵐᵒᵖ))
 (hW : IsDirectRealisingBimodule k (ChainAlg k aa ad ak al) W) : False := by
 have b3:2≤ak:=by omega
 obtain⟨μL,μ,hμL,_,_,_,hμ,⟨eN0⟩,iA,_,_,_,eU,hall0⟩:=fk k aQ aV b3 b2 W hW;have f7 : μ .tM=0:=by
  by_contra hne
  have h1 : μ .tM=1:=by have:=hμ .tM;omega
  have:=hμ (.proj ⟨ad+aa+1,by omega⟩);have:=hμL (.proj ⟨0,by omega⟩)
  rcases(show μ (.proj ⟨ad+aa+1,by omega⟩)=0 ∨
   μ (.proj ⟨ad+aa+1,by omega⟩)=1 by omega) with g|g<;>
  rcases(show μL (.proj ⟨0,by omega⟩)=0 ∨
   μL (.proj ⟨0,by omega⟩)=1 by omega) with g'|g'<;>
  (rw[h1,g,g']at eU;omega)
 have hN1 : μ (.proj ⟨ad+aa+1,by omega⟩)=1∧μL (.proj ⟨0,by omega⟩)=0:=by
  rw[f7,mul_zero,zero_add]at eU
  have:=hμ (.proj ⟨ad+aa+1,by omega⟩);have:=hμL (.proj ⟨0,by omega⟩)
  rcases(show μ (.proj ⟨ad+aa+1,by omega⟩)=0 ∨
   μ (.proj ⟨ad+aa+1,by omega⟩)=1 by omega) with g|g<;>
  rcases(show μL (.proj ⟨0,by omega⟩)=0 ∨
   μL (.proj ⟨0,by omega⟩)=1 by omega) with g'|g'
  · rw[g,g']at eU;omega
  · rw[g,g']at eU;omega
  · exact⟨g,g'⟩
  · rw[g,g']at eU;omega
 have kT:=hall0 hN1.2;let B:=ChainAlg k ad aa al ak;let eR:=aT k aa ad ak al
 let WB:ModuleCat.{u} B:=(aZ eR.symm.toRingHom).obj (bc k _ W)
 let vN:Fin (ad+aa+2):=⟨ad+aa+1,by omega⟩
 let eProj:aC k (chainQuiver ad aa al ak) ⟨vN⟩≃ₗ[B]WB:=
  (eh (fun I=>(aR k al ak aV (by omega) I:Type u)) μ
   (.proj vN) hN1.1 fun I hne=>by
    by_cases ht:I=.tM
    · subst ht;exact f7
    · exact iA I ht hne).trans
   (eN0.trans
    {toFun:=Subtype.val,invFun:=fun w=>⟨w,sub_eq_zero.mpr (kT w).symm⟩
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl})
 have _:bP B (aC k (chainQuiver ad aa al ak) ⟨vN⟩):=b7 k (chainQuiver ad aa al ak) ⟨vN⟩
 have _:c4 (ap B (aC k (chainQuiver ad aa al ak) ⟨vN⟩)):=
  @ModuleCat.projective_of_categoryTheory_projective _ _ _ inferInstance
 have _:HasProjectiveDimensionLT (ap B (aC k (chainQuiver ad aa al ak) ⟨vN⟩)) 1:=
  projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
 have i6:HasProjectiveDimensionLT WB 1:=hasProjectiveDimensionLT_of_iso eProj.toModuleIso 1
 have gA:projectiveDimension WB≤((0 : ℕ):dF ℕ∞):=(projectiveDimension_le_iff WB 0).mpr i6
 have lp:projectiveDimension WB=(ad : ℕ):=(cC eR.symm.toRingEquiv _).trans
   (hW.2.2.2.2.trans (chainAlg_finitisticDimension k (by omega) (by omega)
    (by omega) b2).2.2.1)
 rw[lp]at gA
 have:=ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp gA);omega

/-- **Four-parameter direct-paired realisation dichotomy**: for `2 ≤ d₁`, `2 ≤ d₂`, `1 ≤ q₁`, and
`1 ≤ q₂`, the connected basic finite-dimensional algebra `ChainAlg k d₁ d₂ q₁ q₂` admits a
direct-paired two-sided-basic indecomposable finitistic-dimension realiser `W` if and only if
`q₁ = q₂`. -/
theorem chainAlg_direct_realising_iff (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    (∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d₁ d₂ q₁ q₂) (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ),
      IsDirectRealisingBimodule k (ChainAlg k d₁ d₂ q₁ q₂) W) ↔ q₁ = q₂ := by
 refine⟨fun⟨W,hW⟩=>?_,fun h=>?_⟩
 · by_contra hne
   rcases Nat.lt_or_gt_of_ne hne with i6|qy
   · exact eF k hd₂ hd₁ hq₁ i6 (fi k d₁ d₂ q₁ q₂ W) (fw k d₁ d₂ q₁ q₂ W hW)
   · exact eF k hd₁ hd₂ hq₂ qy W hW
 · subst h;rcases gI k (aa:=d₁) (ad:=d₂) (by omega) (by omega) hq₁ with⟨W,hW,_⟩
   exact⟨W,hW⟩

/-- **Four-parameter cross-paired realisation dichotomy**: for `2 ≤ d₁`, `2 ≤ d₂`, `1 ≤ q₁`, and
`1 ≤ q₂`, `ChainAlg k d₁ d₂ q₁ q₂` admits a cross-paired two-sided-basic indecomposable
finitistic-dimension realiser `W` if and only if `d₁ = d₂ ∧ q₁ = q₂`. -/
theorem chainAlg_cross_realising_iff (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    (∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d₁ d₂ q₁ q₂) (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ),
      IsCrossRealisingBimodule k (ChainAlg k d₁ d₂ q₁ q₂) W) ↔ d₁ = d₂ ∧ q₁ = q₂ := by
 obtain⟨hfL,hFL,hfR,hFR⟩:=
  chainAlg_finitisticDimension k (d₁:=d₁) (d₂:=d₂) (by omega) (by omega) hq₁ hq₂
 have hsame:d₁=d₂→∀ W,cn k (ChainAlg k d₁ d₂ q₁ q₂) W ↔
    IsDirectRealisingBimodule k (ChainAlg k d₁ d₂ q₁ q₂) W:=fun hd W=>by
  have hf:finitisticDimension (ChainAlg k d₁ d₂ q₁ q₂) =
    finitisticDimension (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ:=by rw[hfL,hfR,hd]
  exact⟨fun⟨a,b,c,d,e⟩=>⟨a,b,c,e.trans hf.symm,d.trans hf⟩,
   fun⟨a,b,c,d,e⟩=>⟨a,b,c,e.trans hf.symm,d.trans hf⟩⟩
 have hntop:∀ n : ℕ,((n : ℕ):dF ℕ∞)≠⊤:=fun n hc=>
  ENat.natCast_ne_top n (WithBot.coe_eq_coe.mp hc)
 refine⟨fun⟨W,hW⟩=>?_,fun⟨hd,hq⟩=>?_⟩
 · have hd:d₁=d₂:=by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with i6|qy
    · have hp:projectiveDimension (bo k _ W)=(d₂ : ℕ):=hW.2.2.2.2.trans hfR
      have gA:projectiveDimension (bo k _ W)≤(d₁ : ℕ):=by
       rw[← hFL];exact le_sSup ⟨leftRestrict k _ W,hp ▸ hntop d₂,rfl⟩
      rw[hp]at gA
      have:=ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp gA);omega
    · have hp:projectiveDimension (bc k _ W)=(d₁ : ℕ):=hW.2.2.2.1.trans hfL
      have gA:projectiveDimension (bc k _ W)≤(d₂ : ℕ):=by
       rw[← hFR];exact le_sSup ⟨rightRestrict k _ W,hp ▸ hntop d₁,rfl⟩
      rw[hp]at gA
      have:=ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp gA);omega
   exact⟨hd,(chainAlg_direct_realising_iff k hd₁ hd₂ hq₁ hq₂).mp ⟨W,(hsame hd W).mp hW⟩⟩
 · obtain⟨W,hW⟩:=(chainAlg_direct_realising_iff k hd₁ hd₂ hq₁ hq₂).mpr hq
   exact⟨W,(hsame hd W).mpr hW⟩

/-- **Equal-finitistic-dimension dichotomy (`d₁ = d₂ = d ≥ 2`)**: both `finitisticDimension A` and
`finitisticDimension Aᵐᵒᵖ` equal `d`, direct- and cross-paired realisation coincide verbatim, and a
two-sided-basic indecomposable realiser exists if and only if `q₁ = q₂`. -/
theorem chainAlg_symmetric_realising_iff (k : Type u) [Field k] {d q₁ q₂ : ℕ}
    (hd : 2 ≤ d) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    ((∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d d q₁ q₂) (ChainAlg k d d q₁ q₂)ᵐᵒᵖ),
      IsDirectRealisingBimodule k (ChainAlg k d d q₁ q₂) W) ↔ q₁ = q₂) ∧
    ((∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d d q₁ q₂) (ChainAlg k d d q₁ q₂)ᵐᵒᵖ),
      IsCrossRealisingBimodule k (ChainAlg k d d q₁ q₂) W) ↔ q₁ = q₂) :=
  ⟨chainAlg_direct_realising_iff k hd hd hq₁ hq₂,
    (chainAlg_cross_realising_iff k hd hd hq₁ hq₂).trans (and_iff_right rfl)⟩

/-- **Minimal `14`-dimensional symmetric-finitistic-dimension counterexample over every field**: for
every field `k : Type u`, `A = ChainAlg k 2 2 2 1` is a `14`-dimensional connected left- and
right-basic `k`-algebra with equal little and big finitistic dimensions `2` on both `A` and `Aᵐᵒᵖ`
that admits neither a direct-paired nor a cross-paired two-sided-basic indecomposable
finitistic-dimension realiser. -/
theorem minimalWitness_counterexample (k : Type u) [Field k] :
    let A := ChainAlg k 2 2 2 1
    Module.finrank k A = 14 ∧
      IsConnectedRing A ∧
      IsBasicModule (ModuleCat.of A A) ∧
      IsBasicModule (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) ∧
      finitisticDimension A = (2 : ℕ) ∧
      bigFinitisticDimension A = (2 : ℕ) ∧
      finitisticDimension Aᵐᵒᵖ = (2 : ℕ) ∧
      bigFinitisticDimension Aᵐᵒᵖ = (2 : ℕ) ∧
      (¬ ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
        IsDirectRealisingBimodule k A W) ∧
      (¬ ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
        IsCrossRealisingBimodule k A W) := by
 obtain⟨hbL,kC⟩:=chainAlg_isBasicModule k 2 2 2 1
 obtain⟨hfL,hFL,hfR,hFR⟩:=chainAlg_finitisticDimension k (d₁:=2) (d₂:=2) (q₁:=2) (q₂:=1)
   (by omega) (by omega) (by omega) (by omega)
 obtain⟨hD,hC⟩:=chainAlg_symmetric_realising_iff k (d:=2) (q₁:=2) (q₂:=1)
   (by omega) (by omega) (by omega)
 exact⟨chainAlg_finrank k 2 2 2 1,chainAlg_isConnectedRing k 2 2 2 1,hbL,kC,
  hfL,hFL,hfR,hFR,fun h=>by have:=hD.mp h;omega,fun h=>by have:=hC.mp h;omega⟩
private theorem d2 {A : Type u} [Ring A] (T : ModuleCat.{u} A)
 (hT : IsGeneralisedTiltingModule T) : IsFaithfulModule T := by
 rcases hT with⟨_,_,r,f,hf⟩
 have i5:cl f.hom:=(ModuleCat.mono_iff_injective f).mp hf;intro a ha;refine i5 ?_
 have h1:f.hom a=a•f.hom (1:A):=by conv_lhs=>rw[← mul_one a];exact f.hom.map_smul a (1:A)
 rw[h1,map_zero];exact ay fun i=>ha (f.hom 1 i)
private theorem g8 (k : Type u) [aY k] {A B W : Type u} [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] [aD W] [Module (av k A Aᵐᵒᵖ) W]
 (eR : Aᵐᵒᵖ ≃ₐ[k] B) (r : B) (w : W) (hr : r = 0) :
 (Algebra.TensorProduct.includeRight (R:=k) (A:=A) (B:=Aᵐᵒᵖ) (eR.symm r))•w=0:=by
 rw[hr,map_zero,map_zero,zero_smul]
private theorem gG (k : Type u) [aY k] {A B : Type u} [Ring A] [Algebra k A]
 [Ring B] [Algebra k B] (eR : Aᵐᵒᵖ ≃ₐ[k] B)
 (W : ModuleCat.{u} (av k A Aᵐᵒᵖ)) (lG : IsIndecomposable W) (E1 E2 : av k A Aᵐᵒᵖ)
 (r7 : E1 * E1 = E1) (ru : E2 * E2 = E2) (h12 : E2 * E1 = E1 * E2)
 (rV : ∀ a : A, ∀ w : W, E1 • (E2 • ((Algebra.TensorProduct.includeLeftRingHom a :
 av k A Aᵐᵒᵖ) • w)) = (Algebra.TensorProduct.includeLeftRingHom a : av k A Aᵐᵒᵖ) • (E1 • (E2 • w)))
 (sw : ∀ b : B, ∀ w : W, E1 • (E2 • ((Algebra.TensorProduct.includeRight (eR.symm b) :
 av k A Aᵐᵒᵖ) • w)) =
 (Algebra.TensorProduct.includeRight (eR.symm b) : av k A Aᵐᵒᵖ) • (E1 • (E2 • w)))
 (x : W) (hx : x ≠ 0) (qv : E1 • x = x) (pb : E2 • x = x)
 (y : W) (hy : y ≠ 0) (oW : E2 • y = 0) : False := by
 let fH:=av k A Aᵐᵒᵖ;let pE:W→ₗ[fH]W:=
  {toFun:=fun w=>E1•(E2•w)
   map_add':=fun u v=>by rw[smul_add,smul_add]
   map_smul':=fun t=>TensorProduct.induction_on (motive:=fun t:fH=>∀ x:W,E1•E2•t•x=t•E1•E2•x) t
    (fun w=>by have z:=zero_smul fH (A:=W);rw[z,smul_zero,smul_zero,z])
    (fun a b w=>by
     have pk:(a⊗ₜ[k]b:fH)=(Algebra.TensorProduct.includeLeftRingHom a:fH) *
       Algebra.TensorProduct.includeRight (eR.symm (eR b)):=by
      rw[eR.symm_apply_apply];change a⊗ₜ[k]b=(a⊗ₜ[k](1:Aᵐᵒᵖ))*((1:A)⊗ₜ[k]b)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
     change E1•(E2•((a⊗ₜ[k]b:fH)•w))=(a⊗ₜ[k]b:fH)•(E1•(E2•w));rw[pk,mul_smul,rV,sw,← mul_smul])
    (fun u v hu hv w=>by
     change E1•(E2•((u+v:fH)•w))=(u+v:fH)•(E1•(E2•w))
     rw[add_smul,smul_add,smul_add,add_smul];exact a7 (· + ·) (hu w) (hv w))}
 have nG:∀ w,pE (pE w)=pE w:=fun w=>by
  change E1•(E2•(E1•(E2•w)))=E1•(E2•w)
  rw[← mul_smul E2 E1,h12,mul_smul E1 E2,← mul_smul E2 E2,ru,← mul_smul E1 E1,r7]
 let UE:cc fH (W:Type u):=bD (dr-pE);let VE:cc fH (W:Type u):=bD pE
 rcases((bY (M:=W)).mp lG).2 ↥UE ↥VE ⟨(fc (A:=fH) (W:Type u) pE nG).symm⟩ with h1|h2
 · exact hx (ac Subtype.val (@Subsingleton.elim ↥UE h1
    ⟨x,sub_eq_zero.mpr (by change x=E1•(E2•x);rw[pb,qv])⟩ 0))
 · exact hy (ac Subtype.val (@Subsingleton.elim ↥VE h2
    ⟨y,by change E1•(E2•y)=0;rw[oW,smul_zero]⟩ 0))
private theorem iv (k : Type u) [aY k] {aa ad q : ℕ} (aQ : 2 ≤ aa) (aV : 2 ≤ ad) (hq : 2 ≤ q)
 (W : ModuleCat.{u} (av k (ChainAlg k aa ad q q) (ChainAlg k aa ad q q)ᵐᵒᵖ))
 (hW : IsDirectRealisingBimodule k (ChainAlg k aa ad q q) W)
 (jh : Module.Finite k (aU k (chainQuiver aa ad q q) (bo k (ChainAlg k aa ad q q) W)))
 (μ : a1 ad aa → ℕ) (hμ : ∀ I, μ I ≤ 1) (jA : μ .tM = 1)
 (iH : ∀ v : Fin (ad + aa + 2), 1 ≤ v.1 → v.1 ≤ ad + aa →
 Module.finrank k (bb k (chainQuiver ad aa q q) ⟨v⟩ ↥(bD (dr - (
  {toFun := fun w : W => (ax (aE k (chainQuiver aa ad q q) (bd 0 (by omega))) :
     av k (ChainAlg k aa ad q q) (ChainAlg k aa ad q q)ᵐᵒᵖ) • w,
   map_add' := fun x y : W => b1 _ x y,
   map_smul' := fun b (w : W) => cz W _ ((aT k aa ad q q).symm b) w} :
 ((aZ (aT k aa ad q q).symm.toRingHom).obj (bc k (ChainAlg k aa ad q q) W)) →ₗ[ChainAlg k ad aa q q]
 ((aZ (aT k aa ad q q).symm.toRingHom).obj (bc k (ChainAlg k aa ad q q) W))))))=0)
 (hZ0:Module.finrank k (bb k (chainQuiver ad aa q q) ⟨⟨0, by omega⟩⟩ ↥(bD (dr -
 (
  {toFun:=fun w : W=>(ax (aE k (chainQuiver aa ad q q) (bd 0 (by omega))) :
     av k (ChainAlg k aa ad q q) (ChainAlg k aa ad q q)ᵐᵒᵖ) • w,
   map_add' := fun x y : W => b1 _ x y,
   map_smul' := fun b (w : W) => cz W _ ((aT k aa ad q q).symm b) w } :
 ((aZ (aT k aa ad q q).symm.toRingHom).obj (bc k (ChainAlg k aa ad q q) W)) →ₗ[ChainAlg k ad aa q q]
 ((aZ (aT k aa ad q q).symm.toRingHom).obj (bc k (ChainAlg k aa ad q q) W))))))=(1+q) * μ .tM)
 (hZN:Module.finrank k (bb k (chainQuiver ad aa q q) ⟨⟨ad+aa+1, by omega⟩⟩ ↥(bD (dr -
 (
  {toFun:=fun w : W=>(ax (aE k (chainQuiver aa ad q q) (bd 0 (by omega))) :
     av k (ChainAlg k aa ad q q) (ChainAlg k aa ad q q)ᵐᵒᵖ) • w,
   map_add' := fun x y : W => b1 _ x y,
   map_smul' := fun b (w : W) => cz W _ ((aT k aa ad q q).symm b) w } :
 ((aZ (aT k aa ad q q).symm.toRingHom).obj (bc k (ChainAlg k aa ad q q) W)) →ₗ[ChainAlg k ad aa q q]
 ((aZ (aT k aa ad q q).symm.toRingHom).obj (bc k (ChainAlg k aa ad q q) W)))))) =
 (1+q) * μ (.proj ⟨ad+aa+1, by omega⟩)) : μ (.proj ⟨ad+aa+1,by omega⟩)=0:=by
 let QL:=chainQuiver aa ad q q;let QR:=chainQuiver ad aa q q
 let A:=ChainAlg k aa ad q q;let B:=ChainAlg k ad aa q q;let fH:=av k A Aᵐᵒᵖ;let eR:=aT k aa ad q q
 let WL:=bo k A W;let WB:ModuleCat.{u} B:=(aZ eR.symm.toRingHom).obj (bc k A W);by_contra hne
 have hN1 : μ (.proj ⟨ad+aa+1,by omega⟩)=1:=by have:=hμ (.proj ⟨ad+aa+1,by omega⟩);omega
 let jC:fH:=ax (aE k QL (bd 0 (by omega)))
 let jy:fH:=bw (eR.symm (aE k QR (bd 0 (by omega))))
 have en:∀(x y:A) (w:W),(ax x:fH)•((ax y:fH)•w) =
    (ax (x*y):fH)•w:=fun x y w=>by rw[← mul_smul,← map_mul]
 have gX:∀(x y:B) (w:W),(bw (eR.symm x):fH)•((bw (eR.symm y):fH)•w) =
    (bw (eR.symm (x*y)):fH)•w:=fun x y w=>by
  rw[← mul_smul,← map_mul,← map_mul]
 have kA:∀(x:A) (y:B) (w:W),(ax x:fH)•((bw (eR.symm y):fH)•w) =(bw (eR.symm y):fH)•((ax x:fH)•w):=
  fun x y w=>cz W x (eR.symm y) w
 let me:WB→ₗ[B]WB:=
  {toFun:=fun x:W=>jC•x,map_add':=fun x y:W=>b1 _ x y,
   map_smul':=fun b (x:W)=>kA _ b x}
 let N0:cc B WB:=bD (dr-me)
 have mj:∀ w:W,jC•w=w →(bw (eR.symm (aE k QR ⟨⟨1,by omega⟩⟩)):fH)•w=w→w=0:=by
  intro w h1 h2;have mN:Module.finrank k (bb k QR ⟨⟨1,by omega⟩⟩ ↥N0)=0:=
   iH ⟨1,by omega⟩ (le_refl 1) (by change 1≤ad+aa;omega)
  have _:Module.Finite k (aU k QL WL):=jh;let m8:bb k QR ⟨⟨1,by omega⟩⟩ ↥N0→ₗ[k]aU k QL WL:=
   {toFun:=fun x=>⟨x.1.val.1⟩,map_add':=fun _ _=>rfl,
    map_smul':=fun c x=>aU.ext (by
     have g1:(bw (eR.symm (aF k B c)):fH)=aF k fH c:=by
      rw[AlgEquiv.commutes];exact includeRight.commutes c
     change(bw (eR.symm (aF k B c)):fH)•(show W from x.1.val.1) =(aF k fH c)•(show W from x.1.val.1)
     rw[g1])}
  have _:Module.Finite k (bb k QR ⟨⟨1,by omega⟩⟩ ↥N0):=
   Module.Finite.of_injective m8 fun _ _ h=>aK (aU.ext (aK (ac aU.val h)))
  exact ac (fun z:bb k QR ⟨⟨1,by omega⟩⟩ ↥N0=>(z.1.val.1:W))
   ((Module.finrank_zero_iff.mp mN).elim ⟨⟨⟨w,sub_eq_zero.mpr h1.symm⟩⟩,aK h2⟩ 0)
 have mu:∀ w:W,jy•w=w →(ax (aE k QL ⟨⟨1,by omega⟩⟩):fH)•w=w→w=0:=by
  intro w h1 h2;let W':=fi k aa ad q q W
  obtain⟨_,_,_,_,_,nk,_,_,_,sS,_,_,_,_⟩:=fk k aV aQ hq (by omega) W' (fw k aa ad q q W hW)
  let s8:Fin (aa+ad+2):=⟨1,by omega⟩
  have mN:=sS s8 (le_refl 1) (by change 1≤aa+ad;omega)
  let eR':=aT k ad aa q q;let WB':ModuleCat.{u} A:=(aZ eR'.symm.toRingHom).obj (bc k B W')
  let tr:WB'→ₗ[A]WB':=
   {toFun:=fun x:W'=>(ax (aE k QR (bd 0 (by omega))):av k B Bᵐᵒᵖ)•x,map_add':=fun x y:W'=>b1 _ x y
    map_smul':=fun a (x:W')=>cz W' _ (eR'.symm a) x}
  let N0':cc A WB':=bD (dr-tr);have _:Module.Finite k (aU k QR (bo k B W')):=nk
  let m8:bb k QL ⟨s8⟩ ↥N0'→ₗ[k]aU k QR (bo k B W'):=
   {toFun:=fun x=>⟨x.1.val.1⟩,map_add':=fun _ _=>rfl,
    map_smul':=fun c x=>aU.ext (by
     have g1:(bw (eR'.symm (aF k A c)):av k B Bᵐᵒᵖ) =
       algebraMap k _ c:=by rw[AlgEquiv.commutes];exact includeRight.commutes c
     change(bw (eR'.symm (aF k A c)):av k B Bᵐᵒᵖ) •(show W' from x.1.val.1) =
      (aF k (av k B Bᵐᵒᵖ) c)•(show W' from x.1.val.1)
     rw[g1])}
  have _:Module.Finite k (bb k QL ⟨s8⟩ ↥N0'):=Module.Finite.of_injective m8 fun _ _ h=>
    aK (aU.ext (aK (ac aU.val h)))
  exact ac (fun z:bb k QL ⟨s8⟩ ↥N0'=>(z.1.val.1:W))
   ((Module.finrank_zero_iff.mp mN).elim ⟨⟨⟨w,sub_eq_zero.mpr (show tr w=w from h1).symm⟩⟩,aK (by
     change(eR' (eR'.symm (aE k QL ⟨s8⟩))⊗ₜ[k](1:Aᵐᵒᵖ))•w=w;rw[eR'.apply_symm_apply];exact h2)⟩ 0)
 have kp:∀(c:k) (t:fH) (x:W),t•(aF k fH c•x)=aF k fH c•(t•x):=fun c t x=>by
  rw[← mul_smul,← mul_smul,Algebra.commutes]
 have hpL:∀(a:A) (w:W),jC•(jy•((ax a:fH)•w)) =(ax a:fH)•(jC•(jy•w)):=fun a w=>by
  have jj:∀ r:A,jC•(jy•((ax r:fH)•w)) =(ax r:fH)•(jC•(jy•w)) →∀ c:k,jC•(jy•((ax (c•r):fH)•w)) =
     (ax (c•r):fH)•(jC•(jy•w)):=fun r hr c=>by
   have hc:(ax (c•r):fH) =algebraMap k fH c*ax r:=by rw[Algebra.smul_def,map_mul];rfl
   rw[hc,mul_smul,mul_smul,kp,kp,hr]
  rw[dD k QL a,map_add,add_smul,smul_add,smul_add,add_smul];congr 1
  · simp_rw[map_sum,Finset.sum_smul,Finset.smul_sum]
    refine aJ rfl fun v _=>jj _ ?_ _;dsimp only[jC,jy];rw[← kA (aE k QL v),en,en,a9,a9]
    by_cases hv:bd 0 (by omega)=v
    · subst hv;rw[if_pos rfl,kA]
    · rw[if_neg hv,if_neg (Ne.symm hv),map_zero,zero_smul]
  · simp_rw[map_sum,Finset.sum_smul,Finset.smul_sum]
    refine aJ rfl fun α _=>jj _ ?_ _;dsimp only[jC,jy]
    cases α with
    | leftLoop r=>
     rw[← kA (aW k QL _),en,en,cb,aw (bl _ _ (aX (rfl:(0 : ℕ)=0))),bU,
      aw (bl _ _ (aX (rfl:(0 : ℕ)=0))),kA]
    | leftStep i=>
     rw[← kA (aW k QL _),en,cb,am (fun hc=>by
       have:=ac (fun z:aN aa ad=>z.down.1) hc
       dsimp [QL,chainQuiver,bd]at this;omega),
      bk,bL,en,bU]
     by_cases hi:i.1=0
     · rw[if_pos (ULift.ext _ _ (Fin.ext hi))];refine(mu _ ?_ ?_).symm
       · dsimp only[jy];rw[← kA,gX,a9,if_pos rfl]
       · rw[en,cb,aw (bl _ _ (aX (by
          change i.1+1=1;omega)))]
     · rw[am (fun hc=>hi (ac (fun z:aN aa ad=>z.down.1) hc)),bk,bL]
    | _=>
     rw[← kA (aW k QL _),en,cb,am (fun hc=>by
       have:=ac (fun z:aN aa ad=>z.down.1) hc
       dsimp [QL,chainQuiver,bd]at this;omega),
      bk,bL,en,bU,am (fun hc=>by
       have:=ac (fun z:aN aa ad=>z.down.1) hc
       dsimp [QL,chainQuiver,bd]at this;omega),bk,bL]
 have hpR:∀(b:B) (w:W),jC•(jy•((bw (eR.symm b):fH)•w)) =(bw (eR.symm b):fH)•(jC•(jy•w)):=fun b w=>by
  have jj:∀ r:B,jC•(jy•((bw (eR.symm r):fH)•w)) =(bw (eR.symm r):fH)•(jC•(jy•w)) →
    ∀ c:k,jC•(jy•((bw (eR.symm (c•r)):fH)•w)) =(bw (eR.symm (c•r)):fH)•(jC•(jy•w)):=fun r hr c=>by
   have hc:(bw (eR.symm (c•r)):fH) =algebraMap k fH c*bw (eR.symm r):=by
    rw[Algebra.smul_def,map_mul,map_mul,AlgEquiv.commutes,includeRight.commutes]
   rw[hc,mul_smul,mul_smul,kp,kp,hr]
  rw[dD k QR b,map_add,map_add,add_smul,smul_add,smul_add,add_smul];congr 1
  · simp_rw[map_sum,Finset.sum_smul,Finset.smul_sum]
    refine aJ rfl fun v _=>jj _ ?_ _;dsimp only[jC,jy];rw[gX,← kA _ (aE k QR v),gX,a9,a9]
    by_cases hv:bd 0 (by omega)=v
    · subst hv;rw[if_pos rfl]
    · rw[if_neg hv,if_neg (Ne.symm hv),map_zero,map_zero,zero_smul,smul_zero]
  · simp_rw[map_sum,Finset.sum_smul,Finset.smul_sum]
    refine aJ rfl fun β _=>jj _ ?_ _;dsimp only[jC,jy]
    cases β with
    | leftLoop s=>
     rw[gX,← kA _ (aW k QR _),gX,cb,aw (bl _ _ (aX (rfl:(0 : ℕ)=0))),bU,
      aw (bl _ _ (aX (rfl:(0 : ℕ)=0)))]
    | leftStep j=>
     rw[gX,cb,am (fun hc=>by
       have:=ac (fun z:aN ad aa=>z.down.1) hc
       dsimp [QR,chainQuiver,bd]at this;omega),
      bk,bk,bL,cm,← kA _ (aW k QR _),gX,
      bU]
     by_cases hj:j.1=0
     · rw[if_pos (ULift.ext _ _ (Fin.ext hj)),kA];refine(mj _ ?_ ?_).symm
       · dsimp only[jC];rw[← kA,en,a9,if_pos rfl]
       · rw[gX,cb,aw (bl _ _ (aX (by
          change j.1+1=1;omega)))]
     · rw[am (fun hc=>hj (ac (fun z:aN ad aa=>z.down.1) hc)),bk,bk,bL,cm]
    | _=>
     rw[gX,cb,am (fun hc=>by
       have:=ac (fun z:aN ad aa=>z.down.1) hc
       dsimp [QR,chainQuiver,bd]at this;omega),
      bk,bk,bL,cm,← kA _ (aW k QR _),gX,
      bU,am (fun hc=>by
       have:=ac (fun z:aN ad aa=>z.down.1) hc
       dsimp [QR,chainQuiver,bd]at this;omega),
      bk,bk,bL,cm]
 have oI:0<Module.finrank k (bb k QR ⟨⟨0,by omega⟩⟩ ↥N0):=
  lt_of_lt_of_eq (Nat.add_pos_left Nat.one_pos q) (hZ0.trans (by rw[jA,mul_one])).symm
 have ok:0<Module.finrank k (bb k QR ⟨⟨ad+aa+1,by omega⟩⟩ ↥N0):=
  lt_of_lt_of_eq (Nat.add_pos_left Nat.one_pos q) (hZN.trans (by rw[hN1,mul_one])).symm
 obtain⟨x,hx⟩:=@exists_ne _ (Module.nontrivial_of_finrank_pos oI) 0
 obtain⟨y,hy⟩:=@exists_ne _ (Module.nontrivial_of_finrank_pos ok) 0
 have sc:aE k QR (bd 0 (by omega))*aE k QR ⟨⟨ad+aa+1,by omega⟩⟩=0:=
  (a9 k QR _ _).trans (am fun hc=>Nat.succ_ne_zero _ (ac (fun z:aN ad aa=>z.down.1) hc).symm)
 exact gG k eR W hW.1 jC jy (by
    change ax _*ax _=_
    rw[← map_mul,a9,if_pos rfl])
  (by
    change bw _*bw _=_
    rw[← map_mul,← map_mul,a9,if_pos rfl])
  (by
    change((1:A)⊗ₜ[k]_)*(_⊗ₜ[k](1:Aᵐᵒᵖ))=(_⊗ₜ[k](1:Aᵐᵒᵖ))*((1:A)⊗ₜ[k]_)
    simp [Algebra.TensorProduct.tmul_mul_tmul])
  hpL hpR
  (show W from x.1.val.1) (fun hc=>hx (aK (aU.ext (aK hc))))
  (sub_eq_zero.mp x.1.val.2).symm (ac Subtype.val x.2)
  (show W from y.1.val.1) (fun hc=>hy (aK (aU.ext (aK hc))))
  (let yw:W:=y.1.val.1
  have hyN:(bw (eR.symm (aE k QR ⟨⟨ad+aa+1,by omega⟩⟩)):fH)•yw =
    yw:=ac Subtype.val y.2
  (ac (jy • ·) hyN.symm).trans ((gX _ _ yw).trans (g8 k eR _ yw sc)))

/-- **Corner rigidity and non-tilting at balanced multiplicity `q ≥ 2`**: for `2 ≤ d₁`, `2 ≤ d₂`,
and `2 ≤ q` (including every self-opposite algebra `ChainAlg k d d q q`), every direct-paired
two-sided-basic indecomposable finitistic-dimension realiser `W` over `A = ChainAlg k d₁ d₂ q q`
has `k`-dimension `1 + q`, restricts to a single indecomposable module on each side, and is neither
faithful nor a generalised tilting module on either side. -/
theorem chainAlg_corner_rigidity (k : Type u) [Field k] {d₁ d₂ q : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hq : 2 ≤ q)
    (W : ModuleCat.{u}
      (TensorProduct k (ChainAlg k d₁ d₂ q q) (ChainAlg k d₁ d₂ q q)ᵐᵒᵖ))
    (hW : IsDirectRealisingBimodule k (ChainAlg k d₁ d₂ q q) W) :
    let A := ChainAlg k d₁ d₂ q q
    algebraFinrank k A (leftRestrict k A W) = 1 + q ∧
      IsIndecomposable (leftRestrict k A W) ∧
      IsIndecomposable (rightRestrict k A W) ∧
      ¬ IsFaithfulModule (leftRestrict k A W) ∧
      ¬ IsFaithfulModule (rightRestrict k A W) ∧
      ¬ IsGeneralisedTiltingModule (leftRestrict k A W) ∧
      ¬ IsGeneralisedTiltingModule (rightRestrict k A W) := by
 let QL:=chainQuiver d₁ d₂ q q;let QR:=chainQuiver d₂ d₁ q q;let A:=ChainAlg k d₁ d₂ q q
 let B:=ChainAlg k d₂ d₁ q q;let fH:=av k A Aᵐᵒᵖ;let eR:=aT k d₁ d₂ q q;let WL:=bo k A W
 let WB:ModuleCat.{u} B:=(aZ eR.symm.toRingHom).obj (bc k A W)
 obtain⟨μL,μ,hμL,hμLtop,⟨nt⟩,jh,hμ,⟨eN0⟩,iA,iH,hZ0,hZN,eU,hall0⟩:=fk k hd₁ hd₂ hq (by omega) W hW
 have jA : μ .tM=1:=by
  by_contra hne
  have h0 : μ .tM=0:=by have:=hμ .tM;omega
  have hN : μ (.proj ⟨d₂+d₁+1,by omega⟩)=1∧μL (.proj ⟨0,by omega⟩)=0:=by
   rw[h0,mul_zero,zero_add]at eU
   have:=hμ (.proj ⟨d₂+d₁+1,by omega⟩);have:=hμL (.proj ⟨0,by omega⟩)
   rcases(show μ (.proj ⟨d₂+d₁+1,by omega⟩)=0 ∨
    μ (.proj ⟨d₂+d₁+1,by omega⟩)=1 by omega) with g|g<;>
   rcases(show μL (.proj ⟨0,by omega⟩)=0 ∨
    μL (.proj ⟨0,by omega⟩)=1 by omega) with g'|g'
   · rw[g,g']at eU;omega
   · rw[g,g']at eU;omega
   · exact⟨g,g'⟩
   · rw[g,g']at eU;omega
  have kT:=hall0 hN.2;let vN:Fin (d₂+d₁+2):=⟨d₂+d₁+1,by omega⟩
  let eProj:aC k QR ⟨vN⟩≃ₗ[B]WB:=(eh (fun I=>(aR k q q hd₂ (by omega) I:Type u)) μ
    (.proj vN) hN.1 fun I hi=>by
     by_cases ht:I=.tM;· subst ht;exact h0
     · exact iA I ht hi).trans
    (eN0.trans
     {toFun:=fun x=>x.1,invFun:=fun w=>⟨w,sub_eq_zero.mpr (kT w).symm⟩,map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl})
  have _:bP B (aC k QR ⟨vN⟩):=b7 k QR ⟨vN⟩;have _:c4 (ap B (aC k QR ⟨vN⟩)):=
   @ModuleCat.projective_of_categoryTheory_projective _ _ _ inferInstance
  have _:HasProjectiveDimensionLT (ap B (aC k QR ⟨vN⟩)) 1:=
   projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  have gA:projectiveDimension WB≤((0 : ℕ):dF ℕ∞):=(projectiveDimension_le_iff WB 0).mpr
    (hasProjectiveDimensionLT_of_iso eProj.toModuleIso 1)
  have lp:projectiveDimension WB=(d₂ : ℕ):=(cC eR.symm.toRingEquiv _).trans
    (hW.2.2.2.2.trans (chainAlg_finitisticDimension k (by omega) (by omega)
     (by omega) (by omega)).2.2.1)
  rw[lp]at gA
  have:=ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp gA);omega
 have hprojN0 : μ (.proj ⟨d₂+d₁+1,by omega⟩)=0:=
  iv k hd₁ hd₂ hq W hW jh μ hμ jA iH hZ0 hZN
 have hp0L : μL (.proj ⟨0,by omega⟩)=0:=by
  rw[jA,mul_one,hprojN0,mul_zero,add_zero]at eU
  have:=hμL (.proj ⟨0,by omega⟩)
  rcases(show μL (.proj ⟨0,by omega⟩)=0∨μL (.proj ⟨0,by omega⟩)=1 by omega) with g|g
  · exact g
  · rw[g]at eU;omega
 have kT:=hall0 hp0L;have _:Module.Finite k (aU k QL WL):=jh
 have _:∀ J,Module.Finite k (aU k QL (Fin (μL J)→aR k q q hd₁ (by omega) J)):=fun J=>
  ca (
    {toFun:=fun f=>⟨fun r=>(f r).val⟩,invFun:=fun x r=>⟨x.val r⟩,
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl} :
    (Fin (μL J)→aU k QL _)≃ₗ[k]aU k QL _)
 have lr:Module.finrank k (aU k QL WL)=1+q:=by
  rw[eD k QL WL,az (bd 0 (by omega)) (fun v _ hv=>?_)
    (fun h=>absurd (aI _) h),
   ← dz k QL (bd 0 (by omega)) nt,dA]
  · trans (∑ J,μL J*aO q q J ⟨0,by omega⟩)
    · refine aJ rfl fun J _=>?_
      rw[dA,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      exact ac (μL J * ·) (dY k hd₁ (by omega) J ⟨0,by omega⟩)
    · rw[du hd₁ hd₂ μL ⟨0,by omega⟩,aw rfl,hμLtop,hp0L,a3,
       bQ]
  · clear jA hprojN0 eN0 iA iH hZ0 hZN eU hall0
    refine Module.finrank_zero_iff.mpr ⟨fun x y=>aK (aU.ext ?_)⟩
    have hz:∀ z:bb k QL v WL,z.1.val=0:=fun z=>by
     have h1:aE k QL v•z.1.val=z.1.val:=z.2
     have h2:aE k QL (bd 0 (by omega))•z.1.val=z.1.val:=kT z.1.val
     rw[← h1,← h2,← mul_smul,a9,if_neg hv,zero_smul]
    exact(hz x).trans (hz y).symm
 have hμL_rest:∀ I,I≠.tM→μL I=0:=fun I hne=>by
  by_contra hnz
  have hsumL:(∑ J,μL J*Module.finrank k (aU k QL (aR k q q hd₁ (by omega) J)))=1+q:=by
   rw[← lr,LinearEquiv.finrank_eq (dd k QL nt).symm]
   let e1:aU k QL (∀ J,Fin (μL J)→aR k q q hd₁ (by omega) J)≃ₗ[k]
     ∀ J,Fin (μL J)→aU k QL (aR k q q hd₁ (by omega) J):=
    {toFun:=fun x J r=>⟨x.val J r⟩,invFun:=fun f=>⟨fun J r=>(f J r).val⟩,
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
   rw[LinearEquiv.finrank_eq e1,Module.finrank_pi_fintype k];refine aJ rfl fun J _=>?_
   rw[Module.finrank_pi_fintype k,cU,Finset.card_univ,bM,smul_eq_mul]
  have htopD:Module.finrank k (aU k QL (aR k q q hd₁ (Nat.le_of_succ_le hd₂) .tM))=1+q:=by
   change Module.finrank k (aU k QL (dC k d₁ d₂ q q))=1+q;rw[← cH,dp]
   change Fintype.card (ULift.{u} (PUnit.{1}⊕Fin q))=1+q
   rw[Fintype.card_ulift,Fintype.card_sum,Fintype.card_unique,Fintype.card_fin]
  have hID:1≤Module.finrank k (aU k QL (aR k q q hd₁ (by omega) I)):=by
   have hind:=de (ak:=q) (al:=q) k hd₁ (by omega) I
   have _:ci (aU k QL (aR k q q hd₁ (by omega) I)):=by
    obtain⟨x,y,hxy⟩:=((bY _).mp hind).1;exact⟨⟨x⟩,⟨y⟩,fun hc=>hxy (ac aU.val hc)⟩
   exact Module.finrank_pos
  have gE:=Finset.sum_le_sum_of_subset
   (f:=fun J=>μL J*Module.finrank k (aU k QL (aR k q q hd₁ (by omega) J)))
   (Finset.subset_univ ({.tM,I}:fo _))
  rw[Finset.sum_pair hne.symm,hsumL,hμLtop,one_mul,htopD]at gE
  have jw:1≤μL I*Module.finrank k (aU k QL (aR k q q hd₁ (by omega) I)):=
   Nat.mul_pos (Nat.pos_of_ne_zero hnz) hID
  exact not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self (1+q)) (Nat.add_le_add_left jw (1+q))) gE
 let eTopL:dC k d₁ d₂ q q≃ₗ[A]WL:=(eh (fun I=>(aR k q q hd₁ (by omega) I:Type u)) μL
   .tM hμLtop hμL_rest).trans nt
 let eTopB:dC k d₂ d₁ q q≃ₗ[B]WB:=(eh (fun I=>(aR k q q hd₂ (by omega) I:Type u)) μ
   .tM jA fun I hi=>by
    by_cases hN:I=.proj ⟨d₂+d₁+1,by omega⟩
    · subst hN;exact hprojN0
    · exact iA I hi hN).trans
   (eN0.trans
    {toFun:=fun x=>x.1,invFun:=fun w=>⟨w,sub_eq_zero.mpr (kT w).symm⟩,map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl})
 have hLind:IsIndecomposable WL:=@c7 A _ _ WL _ _ _ WL.isModule eTopL (cx k d₁ d₂ q q)
 have hBind:IsIndecomposable WB:=@c7 B _ _ WB _ _ _ WB.isModule eTopB (cx k d₂ d₁ q q)
 have hRind:IsIndecomposable (bc k A W):=by
  let F:=b0 eR.symm.toRingEquiv
  exact @c7 Aᵐᵒᵖ _ _ (bc k A W) _ (F.inverse.obj WB).isModule _ (bc k A W).isModule
   (F.unitIso.app (bc k A W)).symm.toLinearEquiv
   (dX F.symm WB hBind)
 have hnfL : ¬ IsFaithfulModule WL:=fun hf=>by
  let v1:aN d₁ d₂:=bd 1 (by omega)
  have h0:=hf (aE k QL v1) fun w=>by
   change aE k QL v1•w=0;have hw:aE k QL (bd 0 (by omega))•w=w:=kT w
   rw[← hw,← bq,a9,am (fun hc=>dl (ac (fun z:aN d₁ d₂=>z.down.1) hc)),bL]
  have h1:(aE k QL v1).vert v1=0:=aS (ac RadSqZeroAlg.vert h0) v1
  change(if v1=v1 then(1:k) else 0)=0 at h1;rw[if_pos rfl]at h1
  exact dl h1
 have hnfR : ¬ IsFaithfulModule (bc k A W):=fun hf=>by
  let v1:aN d₂ d₁:=bd 1 (by omega)
  have h0:=hf (eR.symm (aE k QR v1)) fun w=>by
   have hm:eTopB (aE k QR v1•eTopB.symm w) =(eR.symm (aE k QR v1):Aᵐᵒᵖ)•(w:bc k A W):=
    (eTopB.map_smul (aE k QR v1) (eTopB.symm w)).trans
     (ac (fun u:WB=>(eR.symm (aE k QR v1):Aᵐᵒᵖ)•(u:bc k A W)) (eTopB.apply_symm_apply w))
   have hz:aE k QR v1•eTopB.symm w=0:=ay fun x=>((bX d₂ d₁ q q).vs k v1 (eTopB.symm w) x).trans
     (am fun hc=>Nat.zero_ne_one (ac (fun z:aN d₂ d₁=>z.down.1) hc))
   rw[hz,map_zero]at hm;exact hm.symm
  have h1:(aE k QR v1).vert v1=0:=by
   have h2:=ac eR h0;rw[eR.apply_symm_apply,map_zero]at h2
   exact aS (ac RadSqZeroAlg.vert h2) v1
  change(if v1=v1 then(1:k) else 0)=0 at h1;rw[if_pos rfl]at h1
  exact dl h1
 exact⟨(cH k QL WL).trans lr,hLind,hRind,hnfL,hnfR,fun ht=>hnfL (d2 WL ht),fun ht=>hnfR (d2 _ ht)⟩

/-! ## Section 6: Sharpness of Every Hypothesis, the `d = 1` Threshold, and Final Refutation -/

private def dI (aa ad ak al : ℕ) : bf (chainQuiver aa ad ak al) where
 ix:=ULift.{u} (PUnit.{1}⊕Fin al)
 fin:=inferInstance
 dec:=inferInstance
 dg _:=bd (aa+ad+1) (Nat.lt_succ_self _)
 sp a x:=match a,x.down with
  | .rightLoop s,Sum.inl PUnit.unit=>some ⟨aj s⟩
  | _,_=>none
 ss:=fun{a x _} h=>by rcases x with⟨⟨⟩|_⟩<;>cases a<;>first|exact rfl|cases h
 st:=fun{a x _} h=>by rcases x with⟨⟨⟩|_⟩<;>cases a<;>first|exact rfl|cases h
 sq:=fun{a x _} b h=>by rcases x with⟨⟨⟩|_⟩<;>cases a<;>cases h;cases b<;>rfl
private noncomputable def ex (k : Type u) [aY k] (aa ad ak al : ℕ) (aV : 1 ≤ ad) :
 (dI.{u} aa ad ak al).m k≃ₗ[ChainAlg k aa ad ak al]
 aC k (chainQuiver.{u} aa ad ak al) (bd (aa+ad+1) (Nat.lt_succ_self _)):=by
 let Q:=chainQuiver.{u} aa ad ak al;let vN:ChainVert.{u} aa ad:=bd (aa+ad+1) (Nat.lt_succ_self _)
 let CE:=dI.{u} aa ad ak al;let CP:=ao Q vN
 have hb:∀ x:{a:ChainArr.{u} aa ad ak al//Q.src a=vN}, ∃ s,x=⟨.rightLoop s,rfl⟩:=fun⟨b,h⟩=>by
  have hv:=ac (fun z:ChainVert.{u} aa ad=>z.down.1) h
  cases b with
  | rightLoop s=>exact⟨s,rfl⟩
  | leftLoop _|bridge=>dsimp [Q,chainQuiver,vN,bd]at hv;omega
  | leftStep i=>have:=i.2;dsimp [Q,chainQuiver,vN,bd]at hv;omega
  | rightStep j=>have:=j.2;dsimp [Q,chainQuiver,vN,bd]at hv;omega
 have hr:∀ s,bj (hb ⟨.rightLoop s,rfl⟩)=s:=fun s=>(ChainArr.rightLoop.inj (ac Subtype.val
   (a6 (hb ⟨.rightLoop s,rfl⟩)))).symm
 let σ : CP.ix≃CE.ix:=
  {toFun:=fun x=>match x with
    | Sum.inl _=>⟨ai af⟩
    | Sum.inr b=>⟨aj (bj (hb b))⟩
   invFun:=fun⟨y⟩=>match y with
    | Sum.inl _=>ai af|Sum.inr s=>aj ⟨.rightLoop s,rfl⟩
   left_inv:=fun x=>by
    rcases x with⟨⟩|b
    · rfl
    · exact ac aj (a6 (hb b)).symm
   right_inv:=fun⟨y⟩=>by
    rcases y with⟨⟩|s
    · rfl
    · exact ac (fun t=>(⟨aj t⟩:CE.ix)) (hr s)}
 exact
  {toFun:=fun m x=>m (σ x),invFun:=fun p y=>p (σ.symm y),map_add':=fun _ _=>rfl
   map_smul':=fun r m=>ay fun x=>by
    have hd:CE.dg (σ x)=CP.dg x:=by
     rcases x with⟨⟩|b
     · rfl
     · rcases hb b with⟨_,rfl⟩;rfl
    change r.vert (CE.dg (σ x))*m (σ x)+_=r.vert (CP.dg x)*m (σ x)+_
    rw[hd];congr 1;refine aJ rfl fun a _=>?_
    rw[← Equiv.sum_comp σ];refine aJ rfl fun z _=>?_
    have hst:CE.sp a (σ z)=(CP.sp a z).map σ:=by
     rcases z with⟨⟩|bz
     · cases a with
       | rightLoop s=>
        have hs:Q.src (.rightLoop s)=vN:=rfl
        change some (⟨aj s⟩:CE.ix) =((if h:Q.src (.rightLoop s)=vN then some (aj ⟨.rightLoop s,h⟩)
          else none):Option CP.ix).map σ
        rw[dif_pos hs];exact ac (fun t=>some (⟨aj t⟩:CE.ix)) (hr s).symm
       | leftLoop r=>
        have km:Q.src (.leftLoop r)≠vN:=fun hc=>
         Nat.succ_ne_zero _ (ac (fun w:ChainVert.{u} aa ad=>w.down.1) hc).symm
        have hp:CP.sp (.leftLoop r) (ai af)=none:=by dsimp only[CP,ao];exact dif_neg km
        rw[hp];rfl
       | bridge=>
        have km:Q.src .bridge≠vN:=fun hc=>by
         have hv:=ac (fun w:ChainVert.{u} aa ad=>w.down.1) hc;change aa+1=aa+ad+1 at hv;omega
        have hp:CP.sp .bridge (ai af)=none:=by dsimp only[CP,ao];exact dif_neg km
        rw[hp];rfl
       | leftStep i=>
        have km:Q.src (.leftStep i)≠vN:=fun hc=>by
         have hv:=ac (fun w:ChainVert.{u} aa ad=>w.down.1) hc
         have:=i.2;change i.1=aa+ad+1 at hv;omega
        have hp:CP.sp (.leftStep i) (ai af)=none:=by dsimp only[CP,ao];exact dif_neg km
        rw[hp];rfl
       | rightStep j=>
        have km:Q.src (.rightStep j)≠vN:=fun hc=>by
         have hv:=ac (fun w:ChainVert.{u} aa ad=>w.down.1) hc
         have:=j.2;dsimp only[Q,chainQuiver,vN,bd]at hv;omega
        have hp:CP.sp (.rightStep j) (ai af)=none:=by dsimp only[CP,ao];exact dif_neg km
        rw[hp];rfl
     · cases a<;>rfl
    rw[hst]
    cases CP.sp a z with
    | none=>
     rw[if_neg (fun hc=>nomatch hc),if_neg (fun hc=>nomatch hc)]
    | some w=>
     dsimp only[Option.map];by_cases hw:w=x
     · subst hw;exact(aw (rfl:some (σ w)=some (σ w))).trans (aw (rfl:some w=some w)).symm
     · rw[am (fun hc=>hw (σ.injective (bg hc))),am (fun hc=>hw (bg hc))]
   left_inv:=fun m=>ay fun y=>ac m (σ.apply_symm_apply y)
   right_inv:=fun p=>ay fun x=>ac p (σ.symm_apply_apply x)}

/-- **Sharpness of bimodule indecomposability**: for all `1 ≤ d₁`, `1 ≤ d₂`, `1 ≤ q₁`, and `1 ≤ q₂`
(including every obstructed case `q₁ ≠ q₂`), `A = ChainAlg k d₁ d₂ q₁ q₂` admits a decomposable
`(2 + q₁ + q₂)`-dimensional `(A, A)`-bimodule `W` that is basic both on the left and on the right
and satisfies `pd(ₐW) = finitisticDimension A` and `pd(Wₐ) = finitisticDimension Aᵐᵒᵖ`. -/
theorem decomposableRealiser_exists (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    let A := ChainAlg k d₁ d₂ q₁ q₂
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      ¬ IsIndecomposable W ∧
        algebraFinrank k A (leftRestrict k A W) = 2 + q₁ + q₂ ∧
        IsBasicModule (leftRestrict k A W) ∧
        IsBasicModule (rightRestrict k A W) ∧
        projectiveDimension (leftRestrict k A W) = finitisticDimension A ∧
        projectiveDimension (rightRestrict k A W) = finitisticDimension Aᵐᵒᵖ := by
 let A:=ChainAlg k d₁ d₂ q₁ q₂;let B:=ChainAlg k d₂ d₁ q₂ q₁;let eR:=aT k d₁ d₂ q₁ q₂
 let C1L:=bX.{u} d₁ d₂ q₁ q₂;let C1R:=dI.{u} d₂ d₁ q₂ q₁;let C2L:=dI.{u} d₁ d₂ q₁ q₂
 let C2R:=bX.{u} d₂ d₁ q₂ q₁
 have cm1:∀ a b (x:C1L.ix),((C1R.sp b x).map id).bind (C1L.sp a) =
   ((C1L.sp a x).map id).bind (fun y=>(C1R.sp b y).map id):=by
  intro a b ⟨x⟩;cases x<;>cases a<;>cases b<;>rfl
 have cm2:∀ a b (x:C2L.ix),((C2R.sp b x).map id).bind (C2L.sp a) =
   ((C2L.sp a x).map id).bind (fun y=>(C2R.sp b y).map id):=by
  intro a b ⟨x⟩;cases x<;>cases a<;>cases b<;>rfl
 let W1:=(d9 k C1L C1R rfl (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) cm1).m eR
 let W2:=(d9 k C2L C2R rfl (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) cm2).m eR
 obtain⟨i1L,i1R⟩:=dZ k C1L C1R rfl (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) cm1 eR
 obtain⟨i2L,i2R⟩:=dZ k C2L C2R rfl (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) cm2 eR
 let W:=ap (av k A Aᵐᵒᵖ) (W1×W2);have hnotI : ¬ IsIndecomposable W:=fun h=>by
  have _:ci W1:=
   let⟨x,y,hxy⟩:=((bY _).mp (cx k d₁ d₂ q₁ q₂)).1
   ⟨i1L.inv x,i1L.inv y,fun hc=>hxy (by
    simpa using ac i1L.hom hc)⟩
  have _:ci W2:=
   let iso2:=i2L.trans (ex k d₁ d₂ q₁ q₂ hd₂).toModuleIso
   let⟨x,y,hxy⟩:=((bY _).mp (b8 k (chainQuiver d₁ d₂ q₁ q₂) (bd (d₁+d₂+1) (Nat.lt_succ_self _)))).1
   ⟨iso2.inv x,iso2.inv y,fun hc=>hxy (by simpa using ac iso2.hom hc)⟩
  rcases((bY W).mp h).2 W1 W2 ⟨LinearEquiv.refl _ _⟩ with h1|h2
  · exact not_subsingleton W1 h1
  · exact not_subsingleton W2 h2
 have hside:∀{a b r s : ℕ} (ha:1≤a) (hb:1≤b) (hr:1≤r) (hs:1≤s),
   let M1:=(bX.{u} a b r s).m k;let M2:=(dI.{u} a b r s).m k
   IsBasicModule (ap (ChainAlg k a b r s) (M1×M2)) ∧
    projectiveDimension (ap (ChainAlg k a b r s) (M1×M2))=(a : ℕ):=by
  intro a b r s ha hb hr hs M1 M2;let Q:=chainQuiver a b r s
  let vN:aN a b:=bd (a+b+1) (Nat.lt_succ_self _);let eP:=ex k a b r s hb
  have hi1:IsIndecomposable M1:=cx k a b r s;have pQ:IsIndecomposable M2:=c7 eP.symm (b8 k Q vN)
  have hne:fp (M1≅M2):=⟨fun iso=>by
   have h:=dz k Q (bd 0 (by omega)) iso.toLinearEquiv
   rw[dk k (bX a b r s),dk k (dI a b r s)]at h
   have h0:Fintype.card {i:(dI.{u} a b r s).ix//(dI a b r s).dg i=bd 0 (by omega)}=0:=
    @Fintype.card_eq_zero _ _ ⟨fun⟨_,hx⟩=>by
     have:=ac (fun z:aN a b=>z.down.1) hx
     dsimp [dI,bd]at this;omega⟩
   have h1:0<Fintype.card {i:(bX.{u} a b r s).ix//(bX a b r s).dg i=bd 0 (by omega)}:=
    @Fintype.card_pos _ _ ⟨⟨⟨ai af⟩,rfl⟩⟩
   omega⟩
  have kV:projectiveDimension M1=(a : ℕ):=dN k ha hr hs
  have _:bP (ChainAlg k a b r s) (aC k Q vN):=b7 k Q vN
  have _:c4 (ap (ChainAlg k a b r s) (aC k Q vN)):=
   @ModuleCat.projective_of_categoryTheory_projective _ _ _ inferInstance
  have _:HasProjectiveDimensionLT (ap (ChainAlg k a b r s) (aC k Q vN)) 1:=
   projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  have h2le:projectiveDimension M2≤(a : ℕ):=le_trans ((projectiveDimension_le_iff M2 0).mpr
    (hasProjectiveDimensionLT_of_iso eP.symm.toModuleIso 1))
    (WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.zero_le a)))
  let bp:ap (ChainAlg k a b r s) (M1×M2)≅biprod M1 M2:=(biprodIsoProd M1 M2).symm
  have kn:projectiveDimension (ap (ChainAlg k a b r s) (M1×M2))=(a : ℕ):=by
   refine le_antisymm ?_ ?_
   · rw[projectiveDimension_le_iff]
     let F2:ULift.{u} Bool→ModuleCat.{u} (ChainAlg k a b r s):=fun x=>if x.down then M1 else M2
     have _:=dP (fun x=>(F2 x:Type u)) (a+1) fun⟨x⟩=>by
      cases x
      · exact(projectiveDimension_le_iff M2 a).mp h2le
      · exact(projectiveDimension_le_iff M1 a).mp (le_of_eq kV)
     let e2:(∀ x:ULift.{u} Bool,F2 x)≃ₗ[ChainAlg k a b r s]M1×M2:=
      {toFun:=fun f=>(f ⟨true⟩,f ⟨false⟩)
       invFun:=fun p ⟨x⟩=>match x with|true=>p.1|false=>p.2
       map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl
       left_inv:=fun f=>ay fun⟨x⟩=>by cases x<;>rfl
       right_inv:=fun⟨_,_⟩=>rfl}
     exact hasProjectiveDimensionLT_of_iso e2.toModuleIso (a+1)
   · rw[projectiveDimension_eq_of_iso bp,← kV]
     let ret:Retract M1 (biprod M1 M2):=⟨biprod.inl,biprod.fst,biprod.inl_fst⟩
     exact ret.projectiveDimension_le
  exact⟨ii M1 M2 hi1 pQ hne,kn⟩
 let isoL:bo k A W≅ap A (C1L.m k×C2L.m k):=
  LinearEquiv.toModuleIso (i1L.toLinearEquiv.prodCongr i2L.toLinearEquiv)
 let R1:ModuleCat.{u} Aᵐᵒᵖ:=(aZ eR.toRingHom).obj (C1R.m k)
 let R2:ModuleCat.{u} Aᵐᵒᵖ:=(aZ eR.toRingHom).obj (C2R.m k)
 let RB:ModuleCat.{u} Aᵐᵒᵖ:=(aZ eR.toRingHom).obj (ap B (C2R.m k×C1R.m k))
 let eB:RB≅bc k A W:=LinearEquiv.toModuleIso ((
     {toFun:=fun p:C2R.m k×C1R.m k=>(p.2,p.1)
      invFun:=fun p:R1×R2=>(p.2,p.1)
      map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl
      left_inv:=fun⟨_,_⟩=>rfl,right_inv:=fun⟨_,_⟩=>rfl} :
    RB≃ₗ[Aᵐᵒᵖ]R1×R2).trans
    (i1R.symm.toLinearEquiv.prodCongr i2R.symm.toLinearEquiv))
 obtain⟨hbL,hpL⟩:=hside hd₁ hd₂ hq₁ hq₂;obtain⟨kC,hpR⟩:=hside hd₂ hd₁ hq₂ hq₁
 obtain⟨hfL,_,hfR,_⟩:=chainAlg_finitisticDimension k hd₁ hd₂ hq₁ hq₂
 refine⟨W,hnotI,?_,bV isoL.symm hbL,bV eB (cL eR.toRingEquiv _ kC),
  (projectiveDimension_eq_of_iso isoL).trans (hpL.trans hfL.symm),
  (projectiveDimension_eq_of_iso eB.symm).trans ((cC eR.toRingEquiv _).trans (hpR.trans hfR.symm))⟩
 rw[d3 k isoL,cH]
 let ek:aU k (chainQuiver d₁ d₂ q₁ q₂) (C1L.m k×C2L.m k)≃ₗ[k] (C1L.ix→k)×(C2L.ix→k):=
  {toFun:=fun x=>x.val,invFun:=fun p=>⟨p⟩,map_add':=fun _ _=>rfl,
   map_smul':=fun c x=>co (ay fun y=>by
     change c*x.val.1 y+∑ a,∑ z,(if C1L.sp a z=some y then 0*_ else 0)=_;simp)
    (ay fun y=>by
     change c*x.val.2 y+∑ a,∑ z,(if C2L.sp a z=some y then 0*_ else 0)=_;simp),
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 rw[a8 ek,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]
 change Fintype.card (ULift.{u} (PUnit.{1}⊕Fin q₁)) +
  Fintype.card (ULift.{u} (PUnit.{1}⊕Fin q₂))=2+q₁+q₂
 simp only[Fintype.card_ulift,Fintype.card_sum,Fintype.card_unique,Fintype.card_fin];omega
private theorem fA (k : Type u) [aY k] {aa ad ak al m : ℕ} (hm : 2 ≤ m) :
 ¬ IsBasicModule (ap (ChainAlg k aa ad ak al) (Fin m→dC k aa ad ak al)):=by
 classical
 let Q:=chainQuiver.{u} aa ad ak al;let A:=ChainAlg k aa ad ak al
 let C:=bX.{u} aa ad ak al;let L:=C.m k;let M:=Fin m→L
 have nK:∀(t:Fin ak) (l:L) (y:C.ix),(aW k Q (.leftLoop t)•l) y =
    if y=⟨aj t⟩ then l ⟨ai af⟩ else 0:=fun t l ⟨y⟩=>
  (C.as k (.leftLoop t) l ⟨y⟩).trans ((az (⟨ai af⟩:C.ix) (fun⟨z⟩ _ hz=>by
     rcases z with⟨⟩|_
     · exact absurd rfl hz
     · exact am fun hc=>by cases hc)
    (fun h=>absurd (aI _) h)).trans
    (by
      dsimp [C,bX];by_cases h:(⟨y⟩:C.ix)=⟨aj t⟩
      · exact(aw (ac Option.some h.symm)).trans (aw h).symm
      · exact(am fun hc=>h (bg hc).symm).trans (am h).symm))
 have i8:∀(c:k) (l:L) (y:C.ix),(aF k A c•l) y=c*l y:=fun c l y=>by
  change c*l y+∑ a,∑ z,(if C.sp a z=some y then(0:k)*l z else 0)=_;simp
 have lz:∀{α : Type} (u:fo α) (F : α→M) (j:Fin m) (y:C.ix),
   (∑ x∈u,F x) j y=∑ x∈u,F x j y:=fun u F j y=>
  Finset.induction_on u rfl fun x u hu ih=>by
   rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac (F x j y + ·) ih
 rintro⟨n,S,kI,m1,⟨iso⟩⟩;let e:M≃ₗ[A]∀ i:Fin n,S i:=(iso.trans (d0 S)).toLinearEquiv
 have ky:∀ i:Fin n,c8 (S i≅ap A L):=fun i=>by
  let inc:S i→ₗ[A]M:=e.symm.toLinearMap.comp (cp A (fun j=>(S j:Type u)) i)
  let ret:M→ₗ[A]S i:=(bE i).comp e.toLinearMap;have nv:∀ s,ret (inc s)=s:=fun s=>by simp [inc,ret]
  have gW:∃(s:S i) (j:Fin m),inc s j ⟨ai af⟩≠0:=by
   by_contra kt
   have h0:∀ s j,inc s j ⟨ai af⟩=0:=fun s j=>Decidable.byContradiction fun h=>kt ⟨s,j,h⟩
   have _:ci (S i):=((bY (S i)).mp (kI i)).1;obtain⟨ju,oC⟩:=exists_ne (0:S i)
   let u0:L:=fun⟨y⟩=>match y with|Sum.inl _=>1|Sum.inr _=>0
   have lj:inc ju=∑ j:Fin m,∑ t:Fin ak,aF k A (inc ju j ⟨aj t⟩) •
      (aW k Q (.leftLoop t)•(Pi.single j u0:M)):=ay fun gV=>ay fun⟨y⟩=>by
    rw[lz Finset.univ _ gV ⟨y⟩]
    conv_rhs=>arg 2;ext j;rw[lz Finset.univ _ gV ⟨y⟩]
    rcases y with⟨⟩|r
    · refine(h0 ju gV).trans (aq fun j _=>aq fun t _=>?_).symm
      exact(i8 _ (aW k Q (.leftLoop t)•(Pi.single j u0:M) gV)
       ⟨ai af⟩).trans ((ac (_ * ·) ((nK t _ _).trans (am fun h=>by cases h))).trans (a2 _))
    · have qc:∀(j:Fin m) (t:Fin ak),(aF k A (inc ju j ⟨aj t⟩) •
         (aW k Q (.leftLoop t)•(Pi.single j u0:M))) gV ⟨aj r⟩ =
         inc ju j ⟨aj t⟩ *(if r=t then(Pi.single j u0:M) gV ⟨ai af⟩ else 0):=
       fun j t=>(i8 (inc ju j ⟨aj t⟩) (aW k Q (.leftLoop t)•(Pi.single j u0:M) gV) ⟨aj r⟩).trans
        (ac (inc ju j ⟨aj t⟩ * ·) ((nK t _ _).trans (by
         by_cases h:r=t
         · subst h;exact(aw rfl).trans (aw rfl).symm
         · exact(am fun hc=>h (ct (cE hc))).trans (am h).symm)))
      simp_rw[qc];rw[az gV (fun j _ hj=>aq fun t _=>by
         have hp:(Pi.single j u0:M) gV=0:=Pi.single_eq_of_ne (M:=fun _:Fin m=>L) hj.symm u0
         rw[hp];change _*(if r=t then(0:k) else 0)=0;rw[ite_self,mul_zero])
        (fun h=>absurd (aI _) h),
       az r (fun t _ ht=>by rw[if_neg ht.symm,mul_zero])
        (fun h=>absurd (aI _) h),
       aw rfl]
      have hp:(Pi.single gV u0:M) gV=u0:=Pi.single_eq_same (M:=fun _:Fin m=>L) gV u0
      rw[hp];exact(bQ (inc ju gV ⟨aj r⟩)).symm
   have pg:=ac ret lj;simp only[nv,map_sum,map_smul]at pg
   refine oC ((nv ju).symm.trans ((ac ret (show inc ju=0 from ?_)).trans (bk _)))
   rw[pg];funext gV y;simp only[map_sum];rw[lz Finset.univ _ gV y]
   refine aq fun j _=>(lz c3 _ gV y).trans (aq fun t _=>?_)
   rw[map_smul,map_smul];refine(i8 _ (aW k Q (.leftLoop t)•inc _ gV) y).trans ?_
   rw[nK,h0,ite_self,mul_zero]
  obtain⟨kO,fN,lM⟩:=gW;let s':S i:=aF k A (inc kO fN ⟨ai af⟩)⁻¹•kO
  have th:inc s' fN ⟨ai af⟩=1:=by rw[map_smul];exact(i8 _ _ _).trans (inv_mul_cancel₀ lM)
  let hk:S i:=s' - ∑ t:Fin ak,aF k A (inc s' fN ⟨aj t⟩)•(aW k Q (.leftLoop t)•s')
  have mC:∀(a:ChainArr.{u} aa ad ak al) (s:S i),(∀ t,a≠.leftLoop t)→aW k Q a•s=0:=fun a s ha=>by
   rw[← nv (aW k Q a•s),map_smul];refine(ac ret (ay fun j=>ay fun y=>?_)).trans (bk _)
   change(aW k Q a•inc s j) y=0;rw[C.as k];exact aq fun⟨x⟩ _=>am fun hc=>by
    cases a with
    | leftLoop t=>exact ha t rfl
    | _=>rcases x with⟨⟩|_<;>cases hc
  have qD:∀(cV c6:Fin ak) (s:S i),aW k Q (.leftLoop cV)•(aW k Q (.leftLoop c6)•s)=0:=fun cV c6 s=>by
   rw[← mul_smul,eE,zero_smul]
  have qL:∀(v:ChainVert.{u} aa ad) (s:S i),
    aE k Q v•s=if v=bd 0 (by omega) then s else 0:=fun v s=>by
   rw[← nv (aE k Q v•s),map_smul];by_cases hv:v=bd 0 (by omega)
   · rw[if_pos hv];conv_rhs=>rw[← nv s]
     congr 1;funext j ⟨y⟩
     exact(C.vs k v (inc s j) ⟨y⟩).trans (aw (show C.dg ⟨y⟩=v by rcases y with⟨⟩|_<;>exact hv.symm))
   · rw[if_neg hv];refine(ac ret (ay fun j=>ay fun⟨y⟩=>?_)).trans (bk _)
     exact(C.vs k v (inc s j) ⟨y⟩).trans
      (am (show C.dg ⟨y⟩≠v by rcases y with⟨⟩|_<;>exact Ne.symm hv))
  let φ : L→ₗ[A]S i:=C.mh k (fun⟨y⟩=>match y with|Sum.inl _=>hk|Sum.inr t=>aW k Q (.leftLoop t)•hk)
   (fun v ⟨y⟩=>by rcases y with⟨⟩|t<;>dsimp [C,bX]<;>
    exact(qL v _).trans (by by_cases h:v=bd 0 (by omega)<;>simp [h,eq_comm]))
   (fun a ⟨y⟩=>by
    rcases y with⟨⟩|t
    · cases a with
      | leftLoop r=>rfl
      | _=>exact mC _ hk fun r h=>by cases h
    · cases a with
      | leftLoop r=>exact qD r t hk
      | _=>exact mC _ _ fun r h=>by cases h)
  let ψ : S i→ₗ[A]L:=(bE fN).comp inc
  have hψs2:∀ y:C.ix,ψ hk y=if y=⟨ai af⟩ then 1 else 0:=fun⟨y⟩=>by
   have h1 : ψ hk ⟨y⟩=inc s' fN ⟨y⟩ - ∑ t:Fin ak,inc (aF k A (inc s' fN ⟨aj t⟩) •
      (aW k Q (.leftLoop t)•s')) fN ⟨y⟩:=by
    dsimp only[ψ,hk,LinearMap.comp_apply,LinearMap.proj_apply]
    rw[map_sub,map_sum];exact ac (inc s' fN ⟨y⟩ - ·) (lz c3 _ fN ⟨y⟩)
   rw[h1]
   have pF:∀ t,inc (aF k A (inc s' fN ⟨aj t⟩) •(aW k Q (.leftLoop t)•s')) fN ⟨y⟩ =
     if(⟨y⟩:C.ix)=⟨aj t⟩ then inc s' fN ⟨aj t⟩ else 0:=fun t=>by
    refine(aS (aS (inc.map_smul _ (aW k Q (.leftLoop t)•s')) fN) ⟨y⟩).trans
     ((i8 (inc s' fN ⟨aj t⟩) _ ⟨y⟩).trans ?_)
    refine((ac (inc s' fN ⟨aj t⟩ * ·)
     ((aS (aS (inc.map_smul (aW k Q (.leftLoop t)) s') fN) ⟨y⟩).trans
      (nK t (inc s' fN) ⟨y⟩)))).trans ?_
    rw[th];by_cases h:(⟨y⟩:C.ix)=⟨aj t⟩
    · exact((ac _ (aw h)).trans (bQ _)).trans (aw h).symm
    · exact((ac _ (am h)).trans (a2 _)).trans (am h).symm
   simp_rw[pF];rcases y with⟨⟩|r
   · refine(a7 (· - ·) th (aq fun t _=>
      am fun h=>by cases h)).trans ((sub_zero _).trans (aw rfl).symm)
   · have pg:(∑ t:Fin ak,if(⟨aj r⟩:C.ix)=⟨aj t⟩ then inc s' fN ⟨aj t⟩ else 0) =inc s' fN ⟨aj r⟩:=
      (az r (fun t _ ht=>am fun h=>ht (ct (cE h)).symm) (fun h=>absurd (aI _) h)).trans (aw rfl)
     exact((ac (inc s' fN ⟨aj r⟩ - ·) pg).trans (c9 _)).trans
      (am fun h:(⟨aj r⟩:C.ix)=⟨ai af⟩=>by cases h).symm
  let gv:C.ix→S i:=fun⟨z⟩=>match z with|Sum.inl _=>hk|Sum.inr t=>aW k Q (.leftLoop t)•hk
  have rm:∀(x y:C.ix),ψ (gv x) y=if y=x then 1 else 0:=fun⟨x⟩ y=>by
   rcases x with⟨⟩|t
   · refine(hψs2 y).trans ?_
     by_cases h:y=⟨ai af⟩
     · exact(aw h).trans (aw h).symm
     · exact(am h).trans (am h).symm
   · refine((aS (ψ.map_smul (aW k Q (.leftLoop t)) hk) y).trans (nK t (ψ hk) y)).trans ?_
     have h1 : ψ hk ⟨ai af⟩=1:=(hψs2 _).trans (aw rfl);rw[h1];split_ifs<;>rfl
  have hψφ : ∀ l:L,ψ (φ l)=l:=fun l=>ay fun y=>by
   have h0 : ψ (φ l)=∑ x:C.ix,aF k A (l x)•ψ (gv x):=by
    change ψ (∑ x:C.ix,aF k A (l x)•gv x)=_;rw[map_sum];exact aJ rfl fun x _=>cd ψ _ _
   have hsL:∀(u:fo C.ix) (G:C.ix→L),(∑ x∈u,G x) y=∑ x∈u,G x y:=
    fun u G=>Finset.induction_on u rfl fun x u hu ih=>by
     rw[Finset.sum_insert hu,Finset.sum_insert hu];exact ac (G x y + ·) ih
   rw[h0,hsL,az y (fun x _ hxy=>
     (i8 (l x) (ψ (gv x)) y).trans (by rw[rm,if_neg hxy.symm,mul_zero]))
    (fun h=>absurd (aI _) h)]
   exact(i8 (l y) (ψ (gv y)) y).trans (by rw[rm,if_pos rfl,mul_one])
  let p:S i→ₗ[A]S i:=φ.comp ψ
  have hE:∀ s,s∈bD p↔ψ s=0:=fun s=>⟨fun hs=>(hψφ (ψ s)).symm.trans ((ac ψ hs).trans (bk ψ)),
   fun hs=>(ac φ hs).trans (bk φ)⟩
  let splitE:S i≃ₗ[A]L×↥(bD p):=
   {toFun:=fun s=>(ψ s,⟨s-p s,(hE _).mpr ((map_sub ψ s (φ (ψ s))).trans (by rw[hψφ,sub_self]))⟩)
    invFun:=fun q=>φ q.1+q.2.1
    map_add':=fun a b=>co (bS ψ a b) (aK
     ((ac ((a+b) - ·) (bS p a b)).trans (add_sub_add_comm a b (p a) (p b))))
    map_smul':=fun r a=>co (cd ψ r a) (aK
     ((ac (r•a - ·) (cd p r a)).trans (smul_sub r a (p a)).symm))
    left_inv:=fun s=>add_sub_cancel (p s) s
    right_inv:=fun⟨l,z,hz⟩=>co ((bS ψ (φ l) z).trans (by rw[hψφ,(hE z).mp hz,add_zero]))
     (aK (by
      have h1 : ψ (φ l+z)=l:=(bS ψ (φ l) z).trans (by rw[hψφ,(hE z).mp hz,add_zero])
      change φ l+z - φ (ψ (φ l+z))=z;rw[h1,add_sub_cancel_left]))}
  rcases((bY (S i)).mp (kI i)).2 _ _ ⟨splitE⟩ with hL0|pI
  · exact absurd (br (0:L) (fun _=>1)) fun h=>zero_ne_one (aS h ⟨ai af⟩)
  · exact⟨(splitE.trans
     {toFun:=dt,invFun:=fun l=>(l,0),map_add':=fun _ _=>rfl,
      map_smul':=fun _ _=>rfl,
      left_inv:=fun q=>co rfl (@Subsingleton.elim _ pI 0 q.2),
      right_inv:=fun _=>rfl}).toModuleIso⟩
 have hL:Module.finrank k (aU k Q L)=1+ak:=by
  rw[← cH,dp];change Fintype.card (ULift.{u} (PUnit.{1}⊕Fin ak))=1+ak
  rw[Fintype.card_ulift,Fintype.card_sum,Fintype.card_punit,Fintype.card_fin]
 have _:Module.Finite k (aU k Q L):=inferInstance
 have _:∀ i,Module.Finite k (aU k Q (S i)):=fun i=>
  let⟨iso'⟩:=ky i;ca (dd k Q iso'.toLinearEquiv).symm
 have lr:=a8 (dd k Q e);let eM:aU k Q M≃ₗ[k]Fin m→aU k Q L:=
  {toFun:=fun x j=>⟨x.val j⟩,invFun:=fun g=>⟨fun j=>(g j).val⟩,
   map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 let eN:aU k Q (∀ i:Fin n,S i)≃ₗ[k]∀ i:Fin n,aU k Q (S i):=
  {toFun:=fun x i=>⟨x.val i⟩,invFun:=fun g=>⟨fun i=>(g i).val⟩,
   map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 have hM:Module.finrank k (aU k Q M)=m*(1+ak):=
  (a8 eM).trans ((Module.finrank_pi_fintype k).trans (by simp [hL]))
 have hN:Module.finrank k (aU k Q (∀ i:Fin n,S i))=n*(1+ak):=
  (a8 eN).trans ((Module.finrank_pi_fintype k).trans (by
    have hi:∀ i,Module.finrank k (aU k Q (S i))=1+ak:=fun i=>
     let⟨iso'⟩:=ky i
     (a8 (dd k Q iso'.toLinearEquiv)).trans hL
    simp [hi]))
 rw[hM,hN]at lr
 have sJ:m=n:=Nat.eq_of_mul_eq_mul_right (by omega) lr
 obtain⟨i0⟩:=ky ⟨0,by omega⟩;obtain⟨i1⟩:=ky ⟨1,by omega⟩
 exact(m1 ⟨0,by omega⟩ ⟨1,by omega⟩ fun hc=>by cases hc).false (i0.trans i1.symm)
private def jc (aa ad ak al : ℕ) : bf (chainQuiver aa ad ak al) where
 ix:=ULift.{u} ((PUnit.{1}⊕Fin ak)×(PUnit.{1}⊕Fin al))
 fin:=inferInstance
 dec:=inferInstance
 dg _:=bd 0 (by omega)
 sp a x:=match a,x.down with
  | .leftLoop r,(Sum.inl PUnit.unit,y)=>some ⟨(aj r,y)⟩
  | _,_=>none
 ss:=fun{a x _} h=>by rcases x with⟨⟨⟨⟩|_,_⟩⟩<;>cases a<;>first|exact rfl|cases h
 st:=fun{a x _} h=>by rcases x with⟨⟨⟨⟩|_,_⟩⟩<;>cases a<;>first|exact rfl|cases h
 sq:=fun{a x _} b h=>by rcases x with⟨⟨⟨⟩|_,_⟩⟩<;>cases a<;>cases h;cases b<;>rfl
private def iX (aa ad ak al : ℕ) : bf (chainQuiver ad aa al ak) where
 ix:=ULift.{u} ((PUnit.{1}⊕Fin ak)×(PUnit.{1}⊕Fin al))
 fin:=inferInstance
 dec:=inferInstance
 dg _:=bd 0 (by omega)
 sp b x:=match b,x.down with
  | .leftLoop s,(x1,Sum.inl PUnit.unit)=>some ⟨(x1,aj s)⟩
  | _,_=>none
 ss:=fun{b x _} h=>by rcases x with⟨⟨_,⟨⟩|_⟩⟩<;>cases b<;>first|exact rfl|cases h
 st:=fun{b x _} h=>by rcases x with⟨⟨_,⟨⟩|_⟩⟩<;>cases b<;>first|exact rfl|cases h
 sq:=fun{b x _} c h=>by rcases x with⟨⟨_,⟨⟩|_⟩⟩<;>cases b<;>cases h;cases c<;>rfl

/-- **Sharpness of one-sided basicness (Rickard tensor-product realiser)**: for all `1 ≤ d₁`,
`1 ≤ d₂`, `1 ≤ q₁`, and `1 ≤ q₂` (including every obstructed case `q₁ ≠ q₂`),
`A = ChainAlg k d₁ d₂ q₁ q₂` admits an indecomposable `(1 + q₁)(1 + q₂)`-dimensional
`(A, A)`-bimodule `W` satisfying `pd(ₐW) = finitisticDimension A` and
`pd(Wₐ) = finitisticDimension Aᵐᵒᵖ`, which is neither left-basic nor right-basic. -/
theorem rickardTensorRealiser_exists (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    let A := ChainAlg k d₁ d₂ q₁ q₂
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      IsIndecomposable W ∧
        algebraFinrank k A (leftRestrict k A W) = (1 + q₁) * (1 + q₂) ∧
        projectiveDimension (leftRestrict k A W) = finitisticDimension A ∧
        projectiveDimension (rightRestrict k A W) = finitisticDimension Aᵐᵒᵖ ∧
        ¬ IsBasicModule (leftRestrict k A W) ∧
        ¬ IsBasicModule (rightRestrict k A W) := by
 let A:=ChainAlg k d₁ d₂ q₁ q₂;let B:=ChainAlg k d₂ d₁ q₂ q₁
 let QL:=chainQuiver d₁ d₂ q₁ q₂;let QR:=chainQuiver d₂ d₁ q₂ q₁;let eR:=aT k d₁ d₂ q₁ q₂
 let CL:=jc.{u} d₁ d₂ q₁ q₂;let CR:=iX.{u} d₁ d₂ q₁ q₂
 have kp:∀ a b (x:CL.ix),((CR.sp b x).map id).bind (CL.sp a) =
   ((CL.sp a x).map id).bind (fun y=>(CR.sp b y).map id):=by
  intro a b ⟨⟨x1,x2⟩⟩;cases x1<;>cases x2<;>cases a<;>cases b<;>rfl
 let S:=d9 k CL CR rfl (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) kp;let W:=S.m eR
 obtain⟨iL,iR⟩:=dZ k CL CR rfl (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) kp eR
 let Idx:=ULift.{u} ((PUnit.{1}⊕Fin q₁)×(PUnit.{1}⊕Fin q₂))
 have hactL:∀(r:Fin q₁) (m:Idx→k) x1 x2,(CL.smulFun k (aW k QL (.leftLoop r)) m) ⟨(x1,x2)⟩ =
    match x1 with
    | Sum.inl _=>0
    | Sum.inr r'=>if r'=r then m ⟨(ai af,x2)⟩ else 0:=fun r m x1 x2=>by
  refine(CL.as k (.leftLoop r) m ⟨(x1,x2)⟩).trans ?_;cases x1 with
  | inl _=>exact aq fun⟨⟨z1,_⟩⟩ _=>am fun hc=>by cases z1<;>cases hc
  | inr r'=>
   dsimp only;by_cases h:r'=r
   · subst h
     have hs:(∑ x:Idx,if CL.sp (.leftLoop r') x=some ⟨(aj r',x2)⟩ then m x else 0) =
       m ⟨(ai af,x2)⟩:=
      (az (⟨(ai af,x2)⟩:Idx) (fun⟨⟨z1,_⟩⟩ _ hz=>am fun hc=>by
        cases z1 with
        | inl u=>
         cases u
         have h2:=ac eH (cE (bg hc));subst h2;exact hz rfl
        | inr _=>cases hc)
       (fun h=>absurd (aI _) h)).trans (aw rfl)
     exact hs.trans (aw rfl).symm
   · refine(aq fun⟨⟨z1,_⟩⟩ _=>am fun hc=>h (by cases z1<;>cases hc;rfl)).trans (am h).symm
 have hactR:∀(s:Fin q₂) (m:Idx→k) x1 x2,(CR.smulFun k (aW k QR (.leftLoop s)) m) ⟨(x1,x2)⟩ =
    match x2 with
    | Sum.inl _=>0
    | Sum.inr s'=>if s'=s then m ⟨(x1,ai af)⟩ else 0:=fun s m x1 x2=>by
  refine(CR.as k (.leftLoop s) m ⟨(x1,x2)⟩).trans ?_;cases x2 with
  | inl _=>exact aq fun⟨⟨_,z2⟩⟩ _=>am fun hc=>by cases z2<;>cases hc
  | inr s'=>
   dsimp only;by_cases h:s'=s
   · subst h
     have hs:(∑ x:Idx,if CR.sp (.leftLoop s') x=some ⟨(x1,aj s')⟩ then m x else 0) =
       m ⟨(x1,ai af)⟩:=
      (az (⟨(x1,ai af)⟩:Idx) (fun⟨⟨_,z2⟩⟩ _ hz=>am fun hc=>by
        cases z2 with
        | inl u=>
         cases u
         have h1:=ac dt (cE (bg hc));subst h1;exact hz rfl
        | inr _=>cases hc)
       (fun h=>absurd (aI _) h)).trans (aw rfl)
     exact hs.trans (aw rfl).symm
   · refine(aq fun⟨⟨_,z2⟩⟩ _=>am fun hc=>h (by cases z2<;>cases hc;rfl)).trans (am h).symm
 have hind:IsIndecomposable W:=by
  let top:Idx:=⟨(ai af,ai af)⟩
  refine S.isIndecomposable_of_end eR ⟨(fun _=>0:Idx→k),(fun _=>1:Idx→k),
    fun h=>zero_ne_one (aS h top)⟩ ?_
  intro(f:(Idx→k)→(Idx→k)) gB hL hR lf;have iE:∀(c:k) (m:Idx→k),f (c•m)=c•f m:=fun c m=>by
   have h1:f (CL.smulFun k (aF k A c) m) =CL.smulFun k (aF k A c) (f m):=hL (aF k A c) m
   have i8:∀ x:Idx→k,CL.smulFun k (aF k A c) x=c•x:=fun x=>ay fun y=>by
     change c*x y+∑ a,∑ z,(if CL.sp a z=some y then(0:k)*x z else 0)=c*x y;simp
   rwa[i8,i8]at h1
  let fK:(Idx→k)→ₗ[k](Idx→k):={toFun:=f,map_add':=fun x y=>(gB x y).symm,map_smul':=iE}
  let δ : Idx→(Idx→k):=fun z=>Pi.single z 1
  have lN:∀ r x2,CL.smulFun k (aW k QL (.leftLoop r)) (δ ⟨(ai af,x2)⟩) =
    δ ⟨(aj r,x2)⟩:=fun r x2=>ay fun⟨⟨y1,y2⟩⟩=>by
   refine(hactL r _ y1 y2).trans ?_;cases y1 with
   | inl _=>exact(Pi.single_eq_of_ne (M:=fun _:Idx=>k) (fun hc=>by cases hc) 1).symm
   | inr r'=>
    dsimp only;by_cases hr:r'=r<;>by_cases hy:y2=x2
    · subst hr;subst hy;simp [δ]
    · subst hr;dsimp only[δ];rw[aw rfl,Pi.single_eq_of_ne (M:=fun _:Idx=>k)
        (fun hc=>hy (ac eH (cE hc))) 1,
       Pi.single_eq_of_ne (M:=fun _:Idx=>k) (fun hc=>hy (ac eH (cE hc))) 1]
    · dsimp only[δ];rw[am hr,Pi.single_eq_of_ne (M:=fun _:Idx=>k)
       (fun hc=>hr (ct (ac dt (cE hc)))) 1]
    · dsimp only[δ];rw[am hr,Pi.single_eq_of_ne (M:=fun _:Idx=>k)
       (fun hc=>hr (ct (ac dt (cE hc)))) 1]
  have ml:∀ s x1,CR.smulFun k (aW k QR (.leftLoop s)) (δ ⟨(x1,ai af)⟩) =
    δ ⟨(x1,aj s)⟩:=fun s x1=>ay fun⟨⟨y1,y2⟩⟩=>by
   refine(hactR s _ y1 y2).trans ?_;cases y2 with
   | inl _=>exact(Pi.single_eq_of_ne (M:=fun _:Idx=>k) (fun hc=>by cases hc) 1).symm
   | inr s'=>
    dsimp only;by_cases hs:s'=s<;>by_cases hy:y1=x1
    · subst hs;subst hy;simp [δ]
    · subst hs;dsimp only[δ];rw[aw rfl,Pi.single_eq_of_ne (M:=fun _:Idx=>k)
        (fun hc=>hy (ac dt (cE hc))) 1,
       Pi.single_eq_of_ne (M:=fun _:Idx=>k) (fun hc=>hy (ac dt (cE hc))) 1]
    · dsimp only[δ];rw[am hs,Pi.single_eq_of_ne (M:=fun _:Idx=>k)
       (fun hc=>hs (ct (ac eH (cE hc)))) 1]
    · dsimp only[δ];rw[am hs,Pi.single_eq_of_ne (M:=fun _:Idx=>k)
       (fun hc=>hs (ct (ac eH (cE hc)))) 1]
  let g:Idx→k:=f (δ top);let c:k:=g top;have hcg:g ⟨(ai af,ai af)⟩=c:=rfl
  have hfL:∀ r,f (δ ⟨(aj r,ai af)⟩) =
    CL.smulFun k (aW k QL (.leftLoop r)) g:=fun r=>by rw[← lN];exact hL _ _
  have hfR:∀ s,f (δ ⟨(ai af,aj s)⟩) =
    CR.smulFun k (aW k QR (.leftLoop s)) g:=fun s=>by rw[← ml];exact hR _ _
  have hfLR:∀ r s,f (δ ⟨(aj r,aj s)⟩) =CL.smulFun k (aW k QL (.leftLoop r))
     (CR.smulFun k (aW k QR (.leftLoop s)) g):=fun r s=>by
   rw[← lN,← hfR];exact hL _ _
  have hfLR_ev:∀ r s x1 x2,f (δ ⟨(aj r,aj s)⟩) ⟨(x1,x2)⟩ =
    match x1,x2 with
    | Sum.inr r',Sum.inr s'=>if r'=r then if s'=s then c else 0 else 0
    | _,_=>0:=fun r s x1 x2=>by
   rw[hfLR];refine(hactL r (CR.smulFun k (aW k QR (.leftLoop s)) g) x1 x2).trans ?_
   cases x1 with
   | inl _=>rfl
   | inr r'=>
    dsimp only;rw[hactR s g (Sum.inl PUnit.unit) x2]
    cases x2 with
    | inl _=>exact ite_self 0
    | inr s'=>rfl
  have hexp:∀ m:Idx→k,f m=∑ z:Idx,m z•f (δ z):=fun m=>by
   have hm:m=∑ z:Idx,m z•δ z:=ay fun y=>by
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,δ,Pi.single_apply,mul_ite,
     bQ,a2,Finset.sum_ite_eq,aI,↓reduceIte]
   change fK m=∑ z:Idx,m z•fK (δ z)
   conv_lhs=>rw[hm]
   simp only[map_sum,map_smul]
  have iT:∀ y:Idx,(∑ z:Idx,g z•f (δ z)) y=g y:=fun y=>
   (aS (hexp g) y).symm.trans (aS (lf (δ top)) y)
  have hsum4:∀ y:Idx,(∑ z:Idx,g z•f (δ z)) y =c*g y+(∑ r:Fin q₁,g ⟨(aj r,ai af)⟩ *
      f (δ ⟨(aj r,ai af)⟩) y) +
     (∑ s:Fin q₂,g ⟨(ai af,aj s)⟩ *f (δ ⟨(ai af,aj s)⟩) y) +
     (∑ r:Fin q₁,∑ s:Fin q₂,g ⟨(aj r,aj s)⟩ *f (δ ⟨(aj r,aj s)⟩) y):=fun y=>by
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw[← (Equiv.ulift (α:=(PUnit.{1}⊕Fin q₁)×(PUnit.{1}⊕Fin q₂))).symm.sum_comp,
    Fintype.sum_prod_type]
   simp only[Fintype.sum_sum_type,Fintype.sum_unique,PUnit.default_eq_unit,
    Equiv.ulift_symm_apply,bu]
   ring
  have nB:c*c=c:=by
   have h:=(hsum4 top).symm.trans (iT top)
   rw[show(∑ r:Fin q₁,g ⟨(aj r,ai af)⟩ *f (δ ⟨(aj r,ai af)⟩) top)=0 from
     aq fun r _=>by rw[hfL,hactL,mul_zero],
    show(∑ s:Fin q₂,g ⟨(ai af,aj s)⟩ *f (δ ⟨(ai af,aj s)⟩) top)=0 from
     aq fun s _=>by rw[hfR,hactR,mul_zero],
    show(∑ r:Fin q₁,∑ s:Fin q₂,g ⟨(aj r,aj s)⟩ *f (δ ⟨(aj r,aj s)⟩) top)=0 from
     aq fun r _=>aq fun s _=>by rw[hfLR_ev,mul_zero],
    a3,a3,a3]at h
   exact h
  have jX:c=0∨c=1:=mul_eq_zero.mp (show c*(c-1)=0 by rw[mul_sub,mul_one,nB,sub_self]) |>.imp id
    sub_eq_zero.mp
  have h2c:∀ x:k,c*x+x*c=x→x=0:=fun x hx=>by
   rcases jX with h0|h1
   · rw[h0]at hx;simpa using hx.symm
   · rw[h1]at hx;exact add_left_cancel (show x+x=x+0 by simpa using hx)
  have hiteL:∀(F:Fin q₁→k) (r:Fin q₁),(∑ r':Fin q₁,F r'*if r=r' then c else 0)=F r*c:=fun F r=>by
   simp only[mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  have hiteR:∀(F:Fin q₂→k) (s:Fin q₂),(∑ s':Fin q₂,F s'*if s=s' then c else 0)=F s*c:=fun F s=>by
   simp only[mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  have pa:∀ r:Fin q₁,g ⟨(aj r,ai af)⟩=0:=fun r=>h2c _ (by
   have h:=(hsum4 ⟨(aj r,ai af)⟩).symm.trans (iT _)
   rw[show(∑ r':Fin q₁,g ⟨(aj r',ai af)⟩ *f (δ ⟨(aj r',ai af)⟩) ⟨(aj r,ai af)⟩) =
     g ⟨(aj r,ai af)⟩*c from
     (aJ rfl fun r' _=>by rw[hfL,hactL,hcg]).trans (hiteL _ r),
    show(∑ s:Fin q₂,g ⟨(ai af,aj s)⟩ *f (δ ⟨(ai af,aj s)⟩) ⟨(aj r,ai af)⟩)=0 from
     aq fun s _=>by rw[hfR,hactR,mul_zero],
    show(∑ r':Fin q₁,∑ s:Fin q₂,g ⟨(aj r',aj s)⟩ *f (δ ⟨(aj r',aj s)⟩) ⟨(aj r,ai af)⟩)=0 from
     aq fun r' _=>aq fun s _=>by rw[hfLR_ev,mul_zero],
    a3,a3]at h
   exact h)
  have pe:∀ s:Fin q₂,g ⟨(ai af,aj s)⟩=0:=fun s=>h2c _ (by
   have h:=(hsum4 ⟨(ai af,aj s)⟩).symm.trans (iT _)
   rw[show(∑ r:Fin q₁,g ⟨(aj r,ai af)⟩ *f (δ ⟨(aj r,ai af)⟩) ⟨(ai af,aj s)⟩)=0 from
     aq fun r _=>by rw[hfL,hactL,mul_zero],
    show(∑ s':Fin q₂,g ⟨(ai af,aj s')⟩ *f (δ ⟨(ai af,aj s')⟩) ⟨(ai af,aj s)⟩) =
     g ⟨(ai af,aj s)⟩*c from
     (aJ rfl fun s' _=>by rw[hfR,hactR,hcg]).trans (hiteR _ s),
    show(∑ r:Fin q₁,∑ s':Fin q₂,g ⟨(aj r,aj s')⟩ *f (δ ⟨(aj r,aj s')⟩) ⟨(ai af,aj s)⟩)=0 from
     aq fun r _=>aq fun s' _=>by rw[hfLR_ev,mul_zero],
    a3,a3]at h
   exact h)
  have hgLR:∀ r s,g ⟨(aj r,aj s)⟩=0:=fun r s=>h2c _ (by
   have h:=(hsum4 ⟨(aj r,aj s)⟩).symm.trans (iT _)
   rw[show(∑ r':Fin q₁,g ⟨(aj r',ai af)⟩ *f (δ ⟨(aj r',ai af)⟩) ⟨(aj r,aj s)⟩)=0 from
     aq fun r' _=>by rw[pa,zero_mul],
    show(∑ s':Fin q₂,g ⟨(ai af,aj s')⟩ *f (δ ⟨(ai af,aj s')⟩) ⟨(aj r,aj s)⟩)=0 from
     aq fun s' _=>by rw[pe,zero_mul],
    a3,a3,
    show(∑ r':Fin q₁,∑ s':Fin q₂,g ⟨(aj r',aj s')⟩ *f (δ ⟨(aj r',aj s')⟩) ⟨(aj r,aj s)⟩) =
     g ⟨(aj r,aj s)⟩*c from
     (az r (fun r' _ hr=>aq fun s' _=>by
       rw[hfLR_ev];dsimp only;rw[if_neg (Ne.symm hr),mul_zero])
      (fun u=>absurd (aI _) u)).trans
      ((aJ rfl fun s' _=>by
        rw[hfLR_ev];exact ac (_ * ·) (aw rfl)).trans
       (hiteR (fun s'=>g ⟨(aj r,aj s')⟩) s))]at h
   exact h)
  have j8:g=c•δ top:=ay fun⟨⟨x1,x2⟩⟩=>by
   rcases x1 with⟨⟩|r<;>rcases x2 with⟨⟩|s
   · change c=c*1;exact(bQ c).symm
   · exact(pe s).trans (by
      change 0=c * δ top ⟨(ai af,aj s)⟩;dsimp only[δ]
      rw[Pi.single_eq_of_ne (M:=fun _:Idx=>k) (fun hc=>by dsimp only[top]at hc;cases hc) 1,a2])
   · exact(pa r).trans (by
      change 0=c * δ top ⟨(aj r,ai af)⟩;dsimp only[δ]
      rw[Pi.single_eq_of_ne (M:=fun _:Idx=>k) (fun hc=>by dsimp only[top]at hc;cases hc) 1,a2])
   · exact(hgLR r s).trans (by
      change 0=c * δ top ⟨(aj r,aj s)⟩;dsimp only[δ]
      rw[Pi.single_eq_of_ne (M:=fun _:Idx=>k) (fun hc=>by dsimp only[top]at hc;cases hc) 1,a2])
  have nY:∀ z:Idx,f (δ z)=c•δ z:=fun⟨⟨x1,x2⟩⟩=>by
   have hsmL:∀ r (x:Idx→k),CL.smulFun k (aW k QL (.leftLoop r)) (c•x) =
     c•CL.smulFun k (aW k QL (.leftLoop r)) x:=fun r x=>ay fun⟨⟨y1,y2⟩⟩=>by
    refine(hactL r _ y1 y2).trans ?_
    change _=c*CL.smulFun k (aW k QL (.leftLoop r)) x ⟨(y1,y2)⟩
    rw[hactL];cases y1 with|inl _=>simp|inr r'=>by_cases h:r'=r<;>simp [h]
   have hsmR:∀ s (x:Idx→k),CR.smulFun k (aW k QR (.leftLoop s)) (c•x) =
     c•CR.smulFun k (aW k QR (.leftLoop s)) x:=fun s x=>ay fun⟨⟨y1,y2⟩⟩=>by
    refine(hactR s _ y1 y2).trans ?_
    change _=c*CR.smulFun k (aW k QR (.leftLoop s)) x ⟨(y1,y2)⟩
    rw[hactR];cases y2 with|inl _=>simp|inr s'=>by_cases h:s'=s<;>simp [h]
   rcases x1 with⟨⟩|r<;>rcases x2 with⟨⟩|s
   · exact j8
   · exact(hfR s).trans ((ac _ j8).trans ((hsmR s _).trans (ac (c • ·) (ml s _))))
   · exact(hfL r).trans ((ac _ j8).trans ((hsmL r _).trans (ac (c • ·) (lN r _))))
   · exact(hfLR r s).trans ((ac _ ((ac _ j8).trans ((hsmR s _).trans (ac (c • ·) (ml s _))))).trans
      ((hsmL r _).trans (ac (c • ·) (lN r _))))
  have hfall:∀ m,f m=c•m:=fun m=>by
   rw[hexp];refine ay fun y=>?_
   simp only[Finset.sum_apply,Pi.smul_apply,nY,smul_eq_mul]
   have pF:∀ x:Idx,m x*(c * δ x y)=if x=y then c*m x else 0:=fun x=>by
    by_cases h:x=y
    · subst h;dsimp only[δ];rw[Pi.single_eq_same,if_pos rfl,mul_one,mul_comm]
    · dsimp only[δ];rw[Pi.single_eq_of_ne (Ne.symm h),if_neg h,mul_zero,mul_zero]
   simp only[pF,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rcases jX with h0|h1
  · exact Or.inl fun m=>(hfall m).trans (ay fun y=>by change c*m y=0;rw[h0,zero_mul])
  · exact Or.inr fun m=>(hfall m).trans (ay fun y=>by change c*m y=m y;rw[h1,one_mul])
 let σ2:Fin (1+q₂)≃PUnit.{1}⊕Fin q₂:=((Fintype.equivFinOfCardEq (by simp)).symm:Fin (1+q₂)≃_)
 let σ1:Fin (1+q₁)≃PUnit.{1}⊕Fin q₁:=((Fintype.equivFinOfCardEq (by simp)).symm:Fin (1+q₁)≃_)
 let eLpow:CL.m k≃ₗ[A]Fin (1+q₂)→dC k d₁ d₂ q₁ q₂:=
  {toFun:=fun m j ⟨x1⟩=>m ⟨(x1,σ2 j)⟩,invFun:=fun g ⟨⟨x1,x2⟩⟩=>g (σ2.symm x2) ⟨x1⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun r m=>ay fun j=>ay fun⟨x1⟩=>by
    change r.vert _*_+_=r.vert _*_+_;congr 1;refine aJ rfl fun a _=>?_
    cases a with
    | leftLoop t=>
     cases x1 with
     | inl _=>
      exact(aq fun⟨⟨z1,_⟩⟩ _=>am fun hc=>by cases z1<;>cases hc).trans
       (aq fun⟨z1⟩ _=>am fun hc=>by cases z1<;>cases hc).symm
     | inr t'=>
      by_cases h:t'=t
      · subst h
        have hA:(∑ x:Idx,if CL.sp (.leftLoop t') x=some ⟨(aj t',σ2 j)⟩
          then r.arr (.leftLoop t')*m x else 0) =
          r.arr (.leftLoop t')*m ⟨(ai af,σ2 j)⟩:=
         (az (⟨(ai af,σ2 j)⟩:Idx) (fun⟨⟨z1,_⟩⟩ _ hz=>am fun hc=>by
           cases z1 with
           | inl u=>
            cases u
            have h2:=ac eH (cE (bg hc));subst h2;exact hz rfl
           | inr _=>cases hc)
          (fun h=>absurd (aI _) h)).trans (aw rfl)
        have hB:(∑ x:(bX.{u} d₁ d₂ q₁ q₂).ix,if(bX.{u} d₁ d₂ q₁ q₂).sp (.leftLoop t') x=some ⟨aj t'⟩
          then r.arr (.leftLoop t')*m ⟨(x.down,σ2 j)⟩ else 0) =
          r.arr (.leftLoop t')*m ⟨(ai af,σ2 j)⟩:=
         (az (⟨ai af⟩:(bX.{u} d₁ d₂ q₁ q₂).ix) (fun⟨z1⟩ _ hz=>am fun hc=>by
           cases z1 with|inl u=>cases u;exact hz rfl|inr _=>cases hc)
          (fun h=>absurd (aI _) h)).trans (aw rfl)
        exact hA.trans hB.symm
      · exact(aq fun⟨⟨z1,_⟩⟩ _=>am fun hc=>h (by cases z1<;>cases hc;rfl)).trans
         (aq fun⟨z1⟩ _=>am fun hc=>h (by cases z1<;>cases hc;rfl)).symm
    | _=>
     exact(aq fun⟨⟨z1,_⟩⟩ _=>am fun hc=>by cases z1<;>cases hc).trans
      (aq fun⟨z1⟩ _=>am fun hc=>by cases z1<;>cases hc).symm
   left_inv:=fun m=>ay fun⟨⟨x1,x2⟩⟩=>by simp
   right_inv:=fun g=>ay fun j=>ay fun⟨x1⟩=>by simp}
 let eRpow:CR.m k≃ₗ[B]Fin (1+q₁)→dC k d₂ d₁ q₂ q₁:=
  {toFun:=fun m j ⟨x2⟩=>m ⟨(σ1 j,x2)⟩,invFun:=fun g ⟨⟨x1,x2⟩⟩=>g (σ1.symm x1) ⟨x2⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun r m=>ay fun j=>ay fun⟨x2⟩=>by
    change r.vert _*_+_=r.vert _*_+_;congr 1;refine aJ rfl fun b _=>?_
    cases b with
    | leftLoop s=>
     cases x2 with
     | inl _=>
      exact(aq fun⟨⟨_,z2⟩⟩ _=>am fun hc=>by cases z2<;>cases hc).trans
       (aq fun⟨z2⟩ _=>am fun hc=>by cases z2<;>cases hc).symm
     | inr s'=>
      by_cases h:s'=s
      · subst h
        have hA:(∑ x:Idx,if CR.sp (.leftLoop s') x=some ⟨(σ1 j,aj s')⟩
          then r.arr (.leftLoop s')*m x else 0) =
          r.arr (.leftLoop s')*m ⟨(σ1 j,ai af)⟩:=
         (az (⟨(σ1 j,ai af)⟩:Idx) (fun⟨⟨_,z2⟩⟩ _ hz=>am fun hc=>by
           cases z2 with
           | inl u=>
            cases u
            have h1:=ac dt (cE (bg hc));subst h1;exact hz rfl
           | inr _=>cases hc)
          (fun h=>absurd (aI _) h)).trans (aw rfl)
        have hB:(∑ x:(bX.{u} d₂ d₁ q₂ q₁).ix,if(bX.{u} d₂ d₁ q₂ q₁).sp (.leftLoop s') x=some ⟨aj s'⟩
          then r.arr (.leftLoop s')*m ⟨(σ1 j,x.down)⟩ else 0) =
          r.arr (.leftLoop s')*m ⟨(σ1 j,ai af)⟩:=
         (az (⟨ai af⟩:(bX.{u} d₂ d₁ q₂ q₁).ix) (fun⟨z2⟩ _ hz=>am fun hc=>by
           cases z2 with|inl u=>cases u;exact hz rfl|inr _=>cases hc)
          (fun h=>absurd (aI _) h)).trans (aw rfl)
        exact hA.trans hB.symm
      · exact(aq fun⟨⟨_,z2⟩⟩ _=>am fun hc=>h (by cases z2<;>cases hc;rfl)).trans
         (aq fun⟨z2⟩ _=>am fun hc=>h (by cases z2<;>cases hc;rfl)).symm
    | _=>
     exact(aq fun⟨⟨_,z2⟩⟩ _=>am fun hc=>by cases z2<;>cases hc).trans
      (aq fun⟨z2⟩ _=>am fun hc=>by cases z2<;>cases hc).symm
   left_inv:=fun m=>ay fun⟨⟨x1,x2⟩⟩=>by simp
   right_inv:=fun g=>ay fun j=>ay fun⟨x2⟩=>by simp}
 have hpow_pd:∀{a b r s t : ℕ} (ha:1≤a) (hr:1≤r) (hs:1≤s) (ht:1≤t),
   projectiveDimension (ap (ChainAlg k a b r s) (Fin t→dC k a b r s)) =
    (a : ℕ):=fun{a b r s t} ha hr hs ht=>by
  have hp:=dN (ad:=b) k ha hr hs;refine le_antisymm ?_ ?_
  · rw[projectiveDimension_le_iff]
    let eu:(ULift.{u} (Fin t)→dC k a b r s)≃ₗ[ChainAlg k a b r s] (Fin t→dC k a b r s):=
     {toFun:=fun f j=>f ⟨j⟩,invFun:=fun g j=>g j.down,
      map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    have _:=dP (fun _:ULift.{u} (Fin t)=>(dC k a b r s:Type u))
     (a+1) fun _=>(projectiveDimension_le_iff _ a).mp (le_of_eq hp)
    exact hasProjectiveDimensionLT_of_iso eu.toModuleIso (a+1)
  · let j0:Fin t:=⟨0,ht⟩;rw[← hp]
    exact(cF (cp (ChainAlg k a b r s) (fun _:Fin t=>(dC k a b r s:Type u)) j0)
     (bE j0) fun x=>by simp).projectiveDimension_le
 obtain⟨hfL,_,hfR,_⟩:=chainAlg_finitisticDimension k hd₁ hd₂ hq₁ hq₂
 refine⟨W,hind,(d3 k iL).trans ((dp k CL).trans ?_),
  (projectiveDimension_eq_of_iso (iL.trans eLpow.toModuleIso)).trans
   ((hpow_pd hd₁ hq₁ hq₂ (by omega)).trans hfL.symm),
  (projectiveDimension_eq_of_iso iR).trans ((cC eR.toRingEquiv _).trans
    ((projectiveDimension_eq_of_iso eRpow.toModuleIso).trans
     ((hpow_pd hd₂ hq₂ hq₁ (by omega)).trans hfR.symm))),
  fun hb=>fA k (by omega)
   (bV (iL.trans eLpow.toModuleIso) hb),
  fun hb=>fA k (by omega)
   (bV eRpow.toModuleIso ((fB eR.toRingEquiv _).mp (bV iR hb)))⟩
 change Fintype.card (ULift.{u} ((PUnit.{1}⊕Fin q₁)×(PUnit.{1}⊕Fin q₂)))=_
 simp only[di,Fintype.card_prod,dm,Fintype.card_unique,bM]
private abbrev eV (ak al : ℕ) : Type u :=
 ULift.{u} (Fin 10⊕(Fin ak⊕Fin al))
private def gx {ak al : ℕ} (x : eV.{u} ak al) : ChainVert.{u} 1 1 :=
 match x.down with
 | Sum.inl ⟨0,_⟩|Sum.inr (Sum.inl _)=>⟨0⟩
 | Sum.inl ⟨1,_⟩|Sum.inl ⟨2,_⟩=>⟨1⟩
 | Sum.inl ⟨3,_⟩|Sum.inl ⟨4,_⟩|Sum.inl ⟨5,_⟩=>⟨2⟩
 | _=>⟨3⟩
private def gf {ak al : ℕ} (a : ChainArr.{u} 1 1 ak al)
 (x : eV.{u} ak al) : Option (eV.{u} ak al) :=
 match a,x.down with
 | .leftLoop r,Sum.inl ⟨0,_⟩=>some ⟨aj (ai r)⟩
 | .leftStep _,Sum.inl ⟨0,_⟩=>some ⟨ai 1⟩
 | .bridge,Sum.inl ⟨3,_⟩=>some ⟨ai 1⟩
 | .bridge,Sum.inl ⟨4,_⟩=>some ⟨ai 2⟩
 | .rightStep _,Sum.inl ⟨3,_⟩=>some ⟨ai 6⟩
 | .rightStep _,Sum.inl ⟨4,_⟩=>some ⟨ai 7⟩
 | .rightStep _,Sum.inl ⟨5,_⟩=>some ⟨ai 8⟩
 | .rightLoop s,Sum.inl ⟨9,_⟩=>some ⟨aj (aj s)⟩
 | _,_=>none
private def cr (ak al : ℕ) : bf (chainQuiver.{u} 1 1 ak al) where
 ix:=eV.{u} ak al
 fin:=inferInstance
 dec:=inferInstance
 dg:=gx
 sp:=gf
 ss:=fun{a x _} h=>by
  rcases x with⟨⟨n,hn⟩|(_|_)⟩
  · match n with
    | 0=>cases a with
     | leftLoop _=>rfl
     | leftStep i=>cases(br i 0);rfl
     | _=>cases h
    | 3 | 4=>cases a with
     | bridge=>rfl
     | rightStep j=>cases(br j 0);rfl
     | _=>cases h
    | 5=>cases a with
     | rightStep j=>cases(br j 0);rfl
     | _=>cases h
    | 9=>cases a<;>first|exact rfl|cases h
    | 1 | 2 | 6 | 7 | 8=>cases a<;>cases h
    | _+10=>omega
  · cases a<;>cases h
  · cases a<;>cases h
 st:=fun{a x _} h=>by
  rcases x with⟨⟨n,hn⟩|(_|_)⟩
  · match n with
    | 0=>cases a with
     | leftLoop _=>cases h;rfl
     | leftStep i=>
      cases h;cases(br i 0);rfl
     | _=>cases h
    | 3 | 4=>cases a with
     | bridge=>cases h;rfl
     | rightStep j=>
      cases h;cases(br j 0);rfl
     | _=>cases h
    | 5=>cases a with
     | rightStep j=>
      cases h;cases(br j 0);rfl
     | _=>cases h
    | 9=>cases a with|rightLoop _=>cases h;rfl|_=>cases h
    | 1 | 2 | 6 | 7 | 8=>cases a<;>cases h
    | _+10=>omega
  · cases a<;>cases h
  · cases a<;>cases h
 sq:=fun{a x _} b h=>by
  rcases x with⟨⟨n,hn⟩|(_|_)⟩
  · match n with
    | 0 | 3 | 4 | 5 | 9=>cases a<;>cases h<;>cases b<;>rfl
    | 1 | 2 | 6 | 7 | 8=>cases a<;>cases h
    | _+10=>omega
  · cases a<;>cases h
  · cases a<;>cases h
private def c2 (ak al : ℕ) (x : eV.{u} ak al) : eV.{u} al ak :=
 ⟨match x.down with
  | Sum.inl ⟨0,_⟩=>ai 9
  | Sum.inl ⟨1,_⟩=>ai 8
  | Sum.inl ⟨2,_⟩=>ai 5
  | Sum.inl ⟨3,_⟩=>ai 7
  | Sum.inl ⟨4,_⟩=>ai 4
  | Sum.inl ⟨5,_⟩=>ai 2
  | Sum.inl ⟨6,_⟩=>ai 6
  | Sum.inl ⟨7,_⟩=>ai 3
  | Sum.inl ⟨8,_⟩=>ai 1
  | Sum.inl ⟨_+9,_⟩=>ai 0
  | Sum.inr (Sum.inl r)=>aj (aj r)
  | Sum.inr (Sum.inr s)=>aj (ai s)⟩
private theorem dW (ak al : ℕ) (x : eV.{u} ak al) : c2 al ak (c2 ak al x)=x:=by
 rcases x with⟨⟨n,hn⟩|(_|_)⟩
 · match n with
   | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8=>rfl
   | m+9=>cases(show m=0 by omega);rfl
 · rfl
 · rfl
private def em (ak al : ℕ) : bf (chainQuiver.{u} 1 1 al ak) where
 ix:=eV.{u} ak al
 fin:=inferInstance
 dec:=inferInstance
 dg x:=gx (c2 ak al x)
 sp b x:=(gf b (c2 ak al x)).map (c2 al ak)
 ss:=fun{b x _} h=>by
  rcases Option.map_eq_some_iff.mp h with⟨_,h1,_⟩
  exact(cr al ak).ss h1
 st:=fun{b x _} h=>by
  rcases Option.map_eq_some_iff.mp h with⟨y,h1,rfl⟩
  rw[dW];exact(cr al ak).st h1
 sq:=fun{b x _} c h=>by
  rcases Option.map_eq_some_iff.mp h with⟨y,h1,rfl⟩
  change((cr al ak).sp c (c2 ak al (c2 al ak y))).map _=none;rw[dW,(cr al ak).sq c h1];rfl
private def kf (ak al : ℕ) : bf (chainQuiver.{u} 1 1 ak al) where
 ix:=ULift.{u} (Fin 4⊕Fin ak)
 fin:=inferInstance
 dec:=inferInstance
 dg x:=match x.down with
  | Sum.inl ⟨0,_⟩|Sum.inr _=>⟨0⟩
  | Sum.inl ⟨1,_⟩=>⟨1⟩
  | Sum.inl ⟨2,_⟩=>⟨2⟩
  | Sum.inl ⟨_+3,_⟩=>⟨3⟩
 sp a x:=match a,x.down with
  | .leftLoop r,Sum.inl ⟨0,_⟩=>some ⟨aj r⟩
  | .leftStep _,Sum.inl ⟨0,_⟩=>some ⟨ai 1⟩
  | .bridge,Sum.inl ⟨2,_⟩=>some ⟨ai 1⟩
  | .rightStep _,Sum.inl ⟨2,_⟩=>some ⟨ai 3⟩
  | _,_=>none
 ss:=fun{a x _} h=>by
  rcases x with⟨⟨n,hn⟩|_⟩
  · match n with
    | 0=>cases a with
     | leftLoop _=>rfl
     | leftStep i=>cases(br i 0);rfl
     | _=>cases h
    | 2=>cases a with
     | bridge=>rfl
     | rightStep j=>cases(br j 0);rfl
     | _=>cases h
    | 1 | 3=>cases a<;>cases h
    | _+4=>omega
  · cases a<;>cases h
 st:=fun{a x _} h=>by
  rcases x with⟨⟨n,hn⟩|_⟩
  · match n with
    | 0=>cases a with
     | leftLoop _=>cases h;rfl
     | leftStep i=>cases h;cases(br i 0);rfl
     | _=>cases h
    | 2=>cases a with
     | bridge=>cases h;rfl
     | rightStep j=>
      cases h;cases(br j 0);rfl
     | _=>cases h
    | 1 | 3=>cases a<;>cases h
    | _+4=>omega
  · cases a<;>cases h
 sq:=fun{a x _} b h=>by
  rcases x with⟨⟨n,hn⟩|_⟩
  · match n with
    | 0 | 2=>cases a<;>cases h<;>cases b<;>rfl
    | 1 | 3=>cases a<;>cases h
    | _+4=>omega
  · cases a<;>cases h
private noncomputable def gQ (k : Type u) [aY k] {V E : Type u} [a5 E]
 {Q : aA V E} (db dy : bf Q) (σ : db.ix ≃ dy.ix) (ll : ∀ x, dy.dg (σ x) = db.dg x)
 (ic : ∀ a x, dy.sp a (σ x) = (db.sp a x).map σ) : dy.m k≃ₗ[ae k Q]db.m k where
 toFun m x:=m (σ x)
 invFun p y:=p (σ.symm y)
 map_add' _ _:=rfl
 map_smul' r m:=ay fun x=>by
  change r.vert (dy.dg (σ x))*m (σ x)+_=r.vert (db.dg x)*m (σ x)+_
  rw[ll];congr 1;refine aJ rfl fun a _=>?_
  rw[← Equiv.sum_comp σ];refine aJ rfl fun z _=>?_
  rw[ic a z];have hiff:((db.sp a z).map σ=some (σ x))↔(db.sp a z=some x):=by
   cases db.sp a z with
   | none=>simp
   | some w=>simp [σ.injective.eq_iff]
  by_cases h:db.sp a z=some x
  · exact(aw (hiff.mpr h)).trans (aw h).symm
  · exact(am (mt hiff.mp h)).trans (am h).symm
 left_inv m:=ay fun y=>ac m (σ.apply_symm_apply y)
 right_inv p:=ay fun x=>ac p (σ.symm_apply_apply x)
private def fY {V E : Type u} [a5 V] [aH V] [a5 E] [aH E]
 (Q : aA V E) {n : ℕ} (D : Fin n → bf Q) : bf Q where
 ix:=Σ i:ULift.{u} (Fin n),(D i.down).ix
 fin:=by let _:=fun i:ULift.{u} (Fin n)=>(D i.down).fin;exact inferInstance
 dec:=by let _:=fun i:ULift.{u} (Fin n)=>(D i.down).dec;exact inferInstance
 dg p:=(D p.1.down).dg p.2
 sp a p:=((D p.1.down).sp a p.2).map (Sigma.mk p.1)
 ss h:=let⟨_,h1,_⟩:=Option.map_eq_some_iff.mp h;(D _).ss h1
 st h:=by rcases Option.map_eq_some_iff.mp h with⟨_,h1,rfl⟩;exact(D _).st h1
 sq b h:=by
  rcases Option.map_eq_some_iff.mp h with⟨_,h1,rfl⟩
  rw[(D _).sq b h1];rfl
private def iV (k : Type u) [aY k] {V E : Type u} [a5 V] [aH V]
 [a5 E] [aH E] {Q : aA V E} {n : ℕ} (D : Fin n → bf Q) :
 (fY Q D).m k≃ₗ[ae k Q]∀ i:Fin n,(D i).m k where
 toFun m i x:=m ⟨⟨i⟩,x⟩
 invFun g p:=g p.1.down p.2
 map_add' _ _:=rfl
 map_smul' r m:=ay fun i=>ay fun x=>by
  let _:=(fY Q D).fin;let _:=(fY Q D).dec;let _:=(D i).fin;let _:=(D i).dec
  change r.vert _*_+_=r.vert _*_+_;congr 1;refine aJ rfl fun a _=>?_
  let _:=fun j:ULift.{u} (Fin n)=>(D j.down).fin
  refine(Fintype.sum_sigma (f:=fun p : Σ j:ULift.{u} (Fin n),(D j.down).ix=>
   if((D p.1.down).sp a p.2).map (Sigma.mk p.1)=some
     (⟨⟨i⟩,x⟩ : Σ j:ULift.{u} (Fin n),(D j.down).ix) then
    r.arr a*m p else 0)).trans ?_
  refine(Fintype.sum_eq_single (⟨i⟩:ULift.{u} (Fin n)) (fun j hj=>aq fun z _=>am fun hc=>by
    rcases Option.map_eq_some_iff.mp hc with⟨_,_,hs⟩
    exact hj (ac Sigma.fst hs))).trans ?_
  refine aJ rfl fun z _=>?_
  cases(D i).sp a z with
  | none=>exact(am fun hc=>nomatch hc).trans (am fun hc=>nomatch hc).symm
  | some w=>
   dsimp only[Option.map];by_cases hw:w=x
   · subst hw;exact(aw rfl).trans (aw rfl).symm
   · refine(am ?_).trans (am fun hc=>hw (bg hc)).symm
     intro hc;exact hw (eq_of_heq (Sigma.mk.inj (bg hc)).2)
 left_inv m:=ay fun⟨⟨_⟩,_⟩=>rfl
 right_inv _:=rfl
private theorem fP (k : Type u) [aY k] {ak al : ℕ} (b3 : 1 ≤ ak) (b2 : 1 ≤ al) :
 IsBasicModule ((cr.{u} ak al).m k) ∧projectiveDimension ((cr.{u} ak al).m k)=(1 : ℕ):=by
 let Q:=chainQuiver.{u} 1 1 ak al;let A:=ChainAlg k 1 1 ak al;let C:=cr.{u} ak al
 let CA:=kf.{u} ak al;let CP2:=ao Q (bd 2 (by omega))
 let CS:=cw.{u} 1 1 ak al;let CE:=dI.{u} 1 1 ak al;let F:Fin 4→ModuleCat.{u} A:=fun i=>match i with
  | ⟨0,_⟩=>CA.m k
  | ⟨1,_⟩=>CP2.m k
  | ⟨2,_⟩=>CS.m k
  | ⟨_+3,_⟩=>CE.m k
 have jJ:∀ b:{a:ChainArr.{u} 1 1 ak al//Q.src a=bd 2 (by omega)},
   b=⟨.bridge,rfl⟩∨b=⟨.rightStep 0,rfl⟩:=fun⟨b,hb⟩=>by
  have:=ac (fun z:aN 1 1=>z.down.1) hb
  cases b with
  | bridge=>exact Or.inl rfl
  | rightStep _=>
   exact Or.inr (aK (ac dh (br _ _)))
  | _=>dsimp [Q,chainQuiver,bd]at this;omega
 let DC:Fin 4→bf Q:=fun i=>match i with
  | ⟨0,_⟩=>CA|⟨1,_⟩=>CP2|⟨2,_⟩=>CS|⟨_+3,_⟩=>CE
 let σS:(fY Q DC).ix≃C.ix:=
  {toFun:=fun⟨⟨i⟩,x⟩=>match i,x with
    | ⟨0,_⟩,⟨Sum.inl ⟨0,_⟩⟩=>⟨ai 0⟩|⟨0,_⟩,⟨Sum.inl ⟨1,_⟩⟩=>⟨ai 1⟩
    | ⟨0,_⟩,⟨Sum.inl ⟨2,_⟩⟩=>⟨ai 3⟩|⟨0,_⟩,⟨Sum.inl ⟨_+3,_⟩⟩=>⟨ai 6⟩
    | ⟨0,_⟩,⟨Sum.inr r⟩=>⟨aj (ai r)⟩
    | ⟨1,_⟩,Sum.inl _=>⟨ai 4⟩
    | ⟨1,_⟩,Sum.inr ⟨.bridge,_⟩=>⟨ai 2⟩
    | ⟨1,_⟩,Sum.inr _=>⟨ai 7⟩
    | ⟨2,_⟩,⟨⟨0,_⟩⟩=>⟨ai 5⟩|⟨2,_⟩,⟨⟨_+1,_⟩⟩=>⟨ai 8⟩
    | ⟨_+3,_⟩,⟨Sum.inl _⟩=>⟨ai 9⟩
    | ⟨_+3,_⟩,⟨Sum.inr s⟩=>⟨aj (aj s)⟩
   invFun:=fun⟨y⟩=>match y with
    | Sum.inl ⟨0,_⟩=>⟨⟨0⟩,⟨ai 0⟩⟩|Sum.inl ⟨1,_⟩=>⟨⟨0⟩,⟨ai 1⟩⟩
    | Sum.inl ⟨2,_⟩=>⟨⟨1⟩,aj ⟨.bridge,rfl⟩⟩
    | Sum.inl ⟨3,_⟩=>⟨⟨0⟩,⟨ai 2⟩⟩
    | Sum.inl ⟨4,_⟩=>⟨⟨1⟩,ai af⟩
    | Sum.inl ⟨5,_⟩=>⟨⟨2⟩,⟨0⟩⟩
    | Sum.inl ⟨6,_⟩=>⟨⟨0⟩,⟨ai 3⟩⟩
    | Sum.inl ⟨7,_⟩=>⟨⟨1⟩,aj ⟨.rightStep 0,rfl⟩⟩
    | Sum.inl ⟨8,_⟩=>⟨⟨2⟩,⟨1⟩⟩
    | Sum.inl ⟨_+9,_⟩=>⟨⟨3⟩,⟨ai af⟩⟩
    | Sum.inr (Sum.inl r)=>⟨⟨0⟩,⟨aj r⟩⟩
    | Sum.inr (Sum.inr s)=>⟨⟨3⟩,⟨aj s⟩⟩
   left_inv:=fun⟨⟨⟨i,hi⟩⟩,x⟩=>by
    match i with
    | 0=>rcases x with⟨⟨n,hn⟩|_⟩
         · match n with | 0 | 1 | 2=>rfl|m+3=>cases(show m=0 by omega);rfl
         · rfl
    | 1=>
     rcases x with⟨⟩|b
     · rfl
     · rcases jJ b with h|h
       · rw[h];rfl
       · rw[h];rfl
    | 2=>rcases x with⟨⟨n,hn⟩⟩
         match n with | 0=>rfl|m+1=>cases(show m=0 by omega);rfl
    | m+3=>cases(show m=0 by omega);rcases x with⟨⟨⟩|_⟩<;>rfl
   right_inv:=fun⟨y⟩=>by
    rcases y with⟨n,hn⟩|(_|_)
    · match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8=>rfl
      | m+9=>cases(show m=0 by omega);rfl
    · rfl
    · rfl}
 let eSplit:C.m k≃ₗ[A]∀ i:Fin 4,F i:=(gQ k (fY Q DC) C σS (fun⟨⟨⟨i,hi⟩⟩,x⟩=>by
    match i with
    | 0=>rcases x with⟨⟨n,hn⟩|_⟩
         · match n with | 0 | 1 | 2=>rfl|m+3=>cases(show m=0 by omega);rfl
         · rfl
    | 1=>
     rcases x with⟨⟩|b
     · rfl
     · rcases jJ b with h|h
       · rw[h];rfl
       · rw[h];rfl
    | 2=>rcases x with⟨⟨n,hn⟩⟩
         match n with | 0=>rfl|m+1=>cases(show m=0 by omega);rfl
    | m+3=>cases(show m=0 by omega);rcases x with⟨⟨⟩|_⟩<;>rfl)
   (fun a ⟨⟨⟨i,hi⟩⟩,x⟩=>by
    have lw:∀ c:ChainArr.{u} 1 1 ak al,Q.src c≠bd 2 (by omega) →
      CP2.sp c (ai af)=none:=fun c h=>by
     dsimp only[CP2,ao];exact dif_neg h
    match i,hi,x with
    | 0,_,⟨Sum.inl ⟨0,_⟩⟩=>cases a<;>rfl
    | 0,_,⟨Sum.inl ⟨1,_⟩⟩=>cases a<;>rfl
    | 0,_,⟨Sum.inl ⟨2,_⟩⟩=>cases a<;>rfl
    | 0,_,⟨Sum.inl ⟨m+3,hm⟩⟩=>cases(show m=0 by omega);cases a<;>rfl
    | 0,_,⟨Sum.inr _⟩=>cases a<;>rfl
    | 1,hi1,Sum.inl u=>
     cases u;cases a with
     | bridge=>
      have hp:CP2.sp .bridge (ai af)=some (aj ⟨.bridge,rfl⟩):=by
       dsimp only[CP2,ao];exact dif_pos rfl
      change C.sp .bridge ⟨ai 4⟩ =((CP2.sp .bridge (ai af)).map (Sigma.mk ⟨⟨1,hi1⟩⟩)).map σS
      rw[hp];rfl
     | rightStep j=>
      cases(br j 0)
      have hp:CP2.sp (.rightStep 0) (ai af) =some (aj ⟨.rightStep 0,rfl⟩):=by
       dsimp only[CP2,ao];exact dif_pos rfl
      change C.sp (.rightStep 0) ⟨ai 4⟩ =
       ((CP2.sp (.rightStep 0) (ai af)).map (Sigma.mk ⟨⟨1,hi1⟩⟩)).map σS
      rw[hp];rfl
     | leftLoop r=>
      have hp:=lw (.leftLoop r) fun hc=>by cases ac (fun z:aN 1 1=>z.down.1) hc
      change none=((CP2.sp (.leftLoop r) (ai af)).map (Sigma.mk ⟨⟨1,hi1⟩⟩)).map σS;rw[hp];rfl
     | rightLoop s=>
      have hp:=lw (.rightLoop s) fun hc=>by cases ac (fun z:aN 1 1=>z.down.1) hc
      change none=((CP2.sp (.rightLoop s) (ai af)).map (Sigma.mk ⟨⟨1,hi1⟩⟩)).map σS;rw[hp];rfl
     | leftStep j=>
      cases(br j 0)
      have hp:=lw (.leftStep 0) fun hc=>by cases ac (fun z:aN 1 1=>z.down.1) hc
      change none=((CP2.sp (.leftStep 0) (ai af)).map (Sigma.mk ⟨⟨1,hi1⟩⟩)).map σS;rw[hp];rfl
    | 1,_,Sum.inr b=>rcases jJ b with h|h<;>(rw[h];cases a<;>rfl)
    | 2,_,⟨⟨0,_⟩⟩=>
     cases a with|rightStep j=>cases(br j 0);rfl|_=>rfl
    | 2,_,⟨⟨m+1,hm⟩⟩=>
     cases(show m=0 by omega)
     cases a with|rightStep j=>cases(br j 0);rfl|_=>rfl
    | m+3,hm,x=>
     cases(show m=0 by omega);rcases x with⟨⟨⟩|_⟩<;>cases a<;>rfl)).trans
   ((iV k DC).trans
    {toFun:=fun g ⟨i,hi⟩=>match i with
      | 0=>g ⟨0,hi⟩ | 1=>g ⟨1,hi⟩ | 2=>g ⟨2,hi⟩|_+3=>g ⟨3,by omega⟩
     invFun:=fun g ⟨i,hi⟩=>match i with
      | 0=>g ⟨0,hi⟩ | 1=>g ⟨1,hi⟩ | 2=>g ⟨2,hi⟩|_+3=>g ⟨3,by omega⟩
     map_add':=fun _ _=>ay fun⟨i,hi⟩=>by
      match i with | 0 | 1 | 2=>rfl|m+3=>cases(show m=0 by omega);rfl
     map_smul':=fun _ _=>ay fun⟨i,hi⟩=>by
      match i with | 0 | 1 | 2=>rfl|m+3=>cases(show m=0 by omega);rfl
     left_inv:=fun _=>ay fun⟨i,hi⟩=>by
      match i with | 0 | 1 | 2=>rfl|m+3=>cases(show m=0 by omega);rfl
     right_inv:=fun _=>ay fun⟨i,hi⟩=>by
      match i with | 0 | 1 | 2=>rfl|m+3=>cases(show m=0 by omega);rfl})
 have oo:IsIndecomposable (CA.m k):=by
  have nQ:∀ z:CA.ix,CA.sp (.leftStep 0) z=some ⟨ai 1⟩→z=⟨ai 0⟩:=by
   rintro⟨⟨n,hn⟩|_⟩ h
   · match n,hn with
     | 0,_=>rfl | 1,_ | 2,_ | 3,_=>cases h|_+4,_=>omega
   · cases h
  have qJ:∀ z:CA.ix,CA.sp .bridge z=some ⟨ai 1⟩→z=⟨ai 2⟩:=by
   rintro⟨⟨n,hn⟩|_⟩ h
   · match n,hn with
     | 2,_=>rfl | 0,_ | 1,_ | 3,_=>cases h|_+4,_=>omega
   · cases h
  have qe:∀ z:CA.ix,CA.sp (.rightStep 0) z=some ⟨ai 3⟩→z=⟨ai 2⟩:=by
   rintro⟨⟨n,hn⟩|_⟩ h
   · match n,hn with
     | 2,_=>rfl | 0,_ | 1,_ | 3,_=>cases h|_+4,_=>omega
   · cases h
  have ro:∀(r:Fin ak) (z:CA.ix),CA.sp (.leftLoop r) z=some ⟨aj r⟩→z=⟨ai 0⟩:=by
   rintro r ⟨⟨n,hn⟩|_⟩ h
   · match n,hn with
     | 0,_=>rfl | 1,_ | 2,_ | 3,_=>cases h|_+4,_=>omega
   · cases h
  exact go k CA ⟨ai 0⟩ ⟨ai 2⟩ ⟨ai 1⟩ (.leftStep 0) .bridge (fun⟨y⟩ hd=>by
    rcases y with⟨n,hn⟩|r
    · match n,hn with
      | 0,_=>exact Or.inl rfl | 1,_ | 2,_ | 3,_=>cases hd|_+4,_=>omega
    · exact Or.inr ⟨.leftLoop r,rfl,ro r⟩)
   (fun⟨y⟩ hd=>by
    rcases y with⟨n,hn⟩|_
    · match n,hn with
      | 2,_=>rfl | 0,_ | 1,_ | 3,_=>cases hd|_+4,_=>omega
    · cases hd)
   rfl nQ rfl qJ (fun⟨y⟩ h0 h2=>by
    rcases y with⟨n,hn⟩|r
    · match n,hn with
      | 0,_=>exact absurd rfl h0 | 1,_=>exact Or.inl ⟨.leftStep 0,rfl,nQ⟩
      | 2,_=>exact absurd rfl h2 | 3,_=>exact Or.inr ⟨.rightStep 0,rfl,qe⟩
      | _+4,_=>omega
    · exact Or.inl ⟨.leftLoop r,rfl,ro r⟩)
 have qs:projectiveDimension (CA.m k)≤(1 : ℕ):=by
  let v0:ChainVert.{u} 1 1:=bd 0 (by omega)
  let v2:ChainVert.{u} 1 1:=bd 2 (by omega)
  let a0:{a:ChainArr.{u} 1 1 ak al//Q.src a=v0}:=⟨.leftStep 0,rfl⟩
  let ab:{a:ChainArr.{u} 1 1 ak al//Q.src a=v2}:=⟨.bridge,rfl⟩
  let ar:{a:ChainArr.{u} 1 1 ak al//Q.src a=v2}:=⟨.rightStep 0,rfl⟩
  have lA:∀ b:{a//Q.src a=v0},b=a0∨∃ r,b=⟨.leftLoop r,rfl⟩:=by
   rintro⟨b,hb⟩;have:=ac (fun z:aN 1 1=>z.down.1) hb
   cases b with
   | leftLoop r=>exact Or.inr ⟨r,rfl⟩
   | leftStep i=>
    exact Or.inl (aK (ac ce (br i 0)))
   | _=>dsimp [Q,chainQuiver,v0,bd]at this;omega
  refine le_of_eq (gM k CA ⟨ai 0⟩ ⟨ai 2⟩ ⟨ai 1⟩ v0 v2 rfl rfl a0 ab
   (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) rfl rfl
   (fun b hb=>by
    rcases lA b with rfl|⟨r,rfl⟩
    · rfl
    · cases hb)
   (fun b hb=>(jJ b).resolve_right fun h=>by rw[h]at hb;cases hb)
   (fun b=>by rcases lA b with rfl|⟨r,rfl⟩<;>
    exact⟨(fun h=>by cases h),fun h=>by cases h⟩)
   (fun b=>by rcases jJ b with h|h<;>rw[h]<;>
    exact⟨(fun h=>by cases h),fun h=>by cases h⟩)
   (fun b hb=>by
    rcases lA b with rfl|⟨r,rfl⟩
    · exact absurd rfl hb
    · refine⟨⟨aj r⟩,(fun h=>by cases h),(fun h=>by cases h),(fun h=>by cases h),
       rfl,fun b' hb'=>?_,fun b'=>by rcases jJ b' with h|h<;>rw[h]<;>(intro hc;cases hc)⟩
      rcases lA b' with rfl|⟨r',rfl⟩
      · cases hb'
      · exact aK (ac ChainArr.leftLoop (ct (cE (bg hb')))))
   (fun b hb=>by
    rcases jJ b with h|h
    · exact absurd h hb
    · rw[h];exact⟨⟨ai 3⟩,(fun h=>by cases h),(fun h=>by cases h),(fun h=>by cases h),
       rfl,
       (fun b' hb'=>(jJ b').resolve_left fun h=>by rw[h]at hb';cases hb'),
       fun b'=>by rcases lA b' with rfl|⟨r,rfl⟩<;>(intro hc;cases hc)⟩)
   (fun⟨y⟩ h0 h2 h1=>by
    rcases y with⟨n,hn⟩|r
    · match n,hn with
      | 0,_=>exact absurd rfl h0 | 1,_=>exact absurd rfl h1 | 2,_=>exact absurd rfl h2
      | 3,_=>exact Or.inr ⟨ar,(fun h=>by cases ac Subtype.val h),rfl⟩
      | _+4,_=>omega
    · exact Or.inl ⟨⟨.leftLoop r,rfl⟩,(fun h=>by cases ac Subtype.val h),rfl⟩)
   (dT k Q (Q.tgt a0.1) fun a ha=>by
    have hv:=ac (fun z:aN 1 1=>z.down.1) ha
    cases a<;>dsimp [Q,chainQuiver,a0,bd]at hv<;>omega))
 have hind:∀ i:Fin 4,IsIndecomposable (F i):=fun⟨i,hi⟩=>by
  match i with
  | 0=>exact oo
  | 1=>exact b8 k Q _
  | 2=>exact ey (aa:=1) (ad:=1) (ak:=ak) (al:=al) k (by omega)
  | 3=>exact c7 (ex k 1 1 ak al (by omega)).symm (b8 k Q _)
  | _+4=>omega
 have kK:∀ i:Fin 4,(0<Module.finrank k (bb k Q (bd 0 (by omega)) (F i))↔i.1=0) ∧
   (0<Module.finrank k (bb k Q (bd 1 (by omega)) (F i))↔i.1=0∨i.1=1) ∧
   (0<Module.finrank k (bb k Q (bd 2 (by omega)) (F i))↔i.1≠3):=by
  have jw:∀(D:bf Q) (v:aN 1 1) (x:D.ix),D.dg x=v →
    0<Module.finrank k (bb k Q v (D.m k)):=fun D v x hx=>by
   let _:=D.fin;rw[dk];exact @Fintype.card_pos _ _ ⟨⟨x,hx⟩⟩
  have kY:∀(D:bf Q) (v:aN 1 1),(∀ x:D.ix,D.dg x≠v) →
    ¬ 0<Module.finrank k (bb k Q v (D.m k)):=fun D v h=>by
   let _:=D.fin;rw[dk, @Fintype.card_eq_zero _ _ ⟨fun⟨x,hx⟩=>h x hx⟩];omega
  have lw:∀(n : ℕ) (hn:n<4),n=0 →∀ x:CP2.ix,CP2.dg x≠bd n hn:=fun n hn h0 x hc=>by
   subst h0;rcases x with⟨⟩|b
   · cases hc
   · rcases jJ b with h|h<;>(rw[h]at hc;cases hc)
  intro⟨i,hi⟩;match i with
  | 0=>exact⟨iff_of_true (jw CA _ ⟨ai 0⟩ rfl) rfl,iff_of_true (jw CA _ ⟨ai 1⟩ rfl) (Or.inl rfl),
       iff_of_true (jw CA _ ⟨ai 2⟩ rfl) (by dsimp;omega)⟩
  | 1=>exact⟨iff_of_false (lw 0 _ rfl |> kY CP2 _) (by dsimp;omega),
       iff_of_true (jw CP2 _ (aj ⟨.bridge,rfl⟩) rfl) (Or.inr rfl),
       iff_of_true (jw CP2 _ (ai af) rfl) (by dsimp;omega)⟩
  | 2=>
   have q1:∀(v:aN 1 1),v.down.1<2→∀ x:CS.ix,CS.dg x≠v:=fun v hv ⟨⟨m,hm⟩⟩ hc=>by
     have:=ac (fun z:aN 1 1=>z.down.1) hc
     match m with | 0 | 1=>dsimp [CS,cw,bd]at this;omega|_+2=>omega
   exact⟨iff_of_false (kY CS _ (q1 _ (by dsimp [bd];omega))) (by dsimp;omega),
      iff_of_false (kY CS _ (q1 _ (by dsimp [bd];omega))) (by dsimp;omega),
      iff_of_true (jw CS _ ⟨0⟩ rfl) (by dsimp;omega)⟩
  | 3=>
   have pu:∀(v:aN 1 1),v.down.1<3→∀ x:CE.ix,CE.dg x≠v:=fun v hv ⟨_⟩ hc=>by
     have:=ac (fun z:aN 1 1=>z.down.1) hc
     dsimp [CE,dI,bd]at this;omega
   exact⟨iff_of_false (kY CE _ (pu _ (by dsimp [bd];omega))) (by dsimp;omega),
      iff_of_false (kY CE _ (pu _ (by dsimp [bd];omega))) (by dsimp;omega),
      iff_of_false (kY CE _ (pu _ (by dsimp [bd];omega))) (by dsimp;omega)⟩
  | _+4=>omega
 have hne:∀ i j:Fin 4,i≠j→fp (F i≅F j):=fun i j jD=>⟨fun iso=>by
  have eqv:∀ v,(0<Module.finrank k (bb k Q v (F i))) ↔
    (0<Module.finrank k (bb k Q v (F j))):=fun v=>by
   rw[dz k Q v iso.toLinearEquiv]
  have h0:=(kK i).1.symm.trans ((eqv _).trans (kK j).1)
  have h1:=(kK i).2.1.symm.trans ((eqv _).trans (kK j).2.1)
  have h2:=(kK i).2.2.symm.trans ((eqv _).trans (kK j).2.2);exact jD (aX (by omega))⟩
 have qu:∀ i:Fin 4,HasProjectiveDimensionLT (F i) 2:=fun⟨i,hi⟩=>by
  have iU:∀ v,HasProjectiveDimensionLT (aC k Q v) 2:=fun v=>by
   have _:bP A (aC k Q v):=b7 k Q v
   have _:c4 (aC k Q v):=@ModuleCat.projective_of_categoryTheory_projective _ _ _ inferInstance
   have _:HasProjectiveDimensionLT (aC k Q v) 1:=
    projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
   exact hasProjectiveDimensionLT_of_ge _ 1 2 (by omega)
  match i with
  | 0=>exact(projectiveDimension_le_iff _ 1).mp qs
  | 1=>exact iU _
  | 2=>
   have hp:=eJ (aa:=1) (ad:=1) (ak:=ak) (al:=al) k (by omega)
    (by omega)
   exact(projectiveDimension_le_iff _ 1).mp (le_of_eq hp)
  | 3=>
   have _:=iU (bd 3 (by omega))
   exact hasProjectiveDimensionLT_of_iso (ex k 1 1 ak al (by omega)).symm.toModuleIso 2
  | _+4=>omega
 have kn:projectiveDimension (C.m k)=(1 : ℕ):=by
  refine le_antisymm ?_ ?_
  · rw[projectiveDimension_le_iff];let eu:(∀ i:ULift.{u} (Fin 4),F i.down)≃ₗ[A]C.m k:=
     ({toFun:=fun f i=>f ⟨i⟩,invFun:=fun g i=>g i.down,
       map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
       left_inv:=fun _=>rfl,right_inv:=fun _=>rfl} :
      (∀ i:ULift.{u} (Fin 4),F i.down)≃ₗ[A]∀ i:Fin 4,F i).trans eSplit.symm
    have _:=dP (fun i:ULift.{u} (Fin 4)=>(F i.down:Type u)) 2 fun⟨i⟩=>by
     have _:=qu i;exact hasProjectiveDimensionLT_of_iso (LinearEquiv.refl A (F i)).toModuleIso 2
    exact hasProjectiveDimensionLT_of_iso eu.toModuleIso 2
  · rw[← eJ (aa:=1) (ad:=1) (ak:=ak) (al:=al) k (by omega) (by omega)]
    exact(cF (eSplit.symm.toLinearMap.comp (cp A (fun i=>(F i:Type u)) 2))
     ((bE (2:Fin 4)).comp eSplit.toLinearMap)
     fun x=>by simp).projectiveDimension_le
 have _:=b3;have _:=b2;exact⟨dE F hind hne eSplit,kn⟩

/-- **Sharpness of the `2 ≤ d` threshold**: at `d₁ = d₂ = 1` (`finitisticDimension A =
finitisticDimension Aᵐᵒᵖ = 1`), for **all** `1 ≤ q₁` and `1 ≤ q₂` (including every asymmetric
pair `q₁ ≠ q₂`), `A = ChainAlg k 1 1 q₁ q₂` admits a `(10 + q₁ + q₂)`-dimensional indecomposable
two-sided-basic bridge bimodule realising both finitistic dimensions simultaneously. -/
private theorem jT {ak al : ℕ} (a : ChainArr.{u} 1 1 ak al) (j i : Fin 10)
 (h : (a = .leftStep 0 ∧ j = 1 ∧ i = 0) ∨ (a = .bridge ∧ j = 1 ∧ i = 3) ∨
 (a = .bridge ∧ j = 2 ∧ i = 4) ∨ (a = .rightStep 0 ∧ j = 6 ∧ i = 3) ∨
 (a = .rightStep 0 ∧ j = 7 ∧ i = 4) ∨ (a = .rightStep 0 ∧ j = 8 ∧ i = 5)) (x : (cr.{u} ak al).ix)
 (hc : (cr.{u} ak al).sp a x = some ⟨ai j⟩) : x = ⟨ai i⟩ := by
 rcases x with⟨⟨m,hm⟩|(_|_)⟩
 · rcases h with⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;>
    (match m with
     | 0|1|2|3|4|5|6|7|8|9=>(first|rfl|nomatch hc)|_+10=>omega)
 · rcases h with⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;>nomatch hc
 · rcases h with⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;>nomatch hc
private theorem jU {ak al : ℕ} (b : ChainArr.{u} 1 1 al ak) (j i : Fin 10)
 (h : (b = .leftStep 0 ∧ j = 8 ∧ i = 9) ∨ (b = .bridge ∧ j = 5 ∧ i = 4) ∨
 (b = .rightStep 0 ∧ j = 3 ∧ i = 4)) (x : (cr.{u} ak al).ix)
 (hc : (em.{u} ak al).sp b x = some ⟨ai j⟩) : x = ⟨ai i⟩ := by
 rcases x with⟨⟨m,hm⟩|(_|_)⟩
 · rcases h with⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;> (match m with
     | 0|1|2|3|4|5|6|7|8|9=>(first|rfl|nomatch hc)|_+10=>omega)
 · rcases h with⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;>nomatch hc
 · rcases h with⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;>nomatch hc
private theorem g7 (ak al : ℕ) : let CL:=cr.{u} ak al;let CR:=em.{u} ak al
 (∀ a (x y:CL.ix),CL.sp a x=some y→CR.dg x=CR.dg y) ∧
 (∀ b (x y:CR.ix),CR.sp b x=some y→CL.dg x=CL.dg y) ∧
 (∀ a b (x:CL.ix),((CR.sp b x).map id).bind (CL.sp a) =
 ((CL.sp a x).map id).bind (fun y=>(CR.sp b y).map id)):=by
 refine⟨?_,?_,?_⟩
 · intro a ⟨x⟩ y hc;rcases x with⟨n,hn⟩|(_|_)
   · match n with
     | 0 | 3 | 4 | 5 | 9=>cases a<;>cases hc<;>rfl
     | 1 | 2 | 6 | 7 | 8=>cases a<;>cases hc
     | _+10=>omega
   · cases a<;>cases hc
   · cases a<;>cases hc
 · intro b x y hc;rcases Option.map_eq_some_iff.mp hc with⟨z,hz,rfl⟩
   have h:(em al ak).dg (c2 ak al x)=(em al ak).dg z:=by
    rcases x with⟨⟨n,hn⟩|(_|_)⟩
    · match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8=>cases b<;>cases hz<;>rfl
      | m+9=>cases(show m=0 by omega);cases b<;>cases hz<;>rfl
    · cases b<;>cases hz
    · cases b<;>cases hz
   change gx x=gx (c2 al ak z);rw[← dW ak al x];exact h
 · intro a b ⟨x⟩;rcases x with⟨n,hn⟩|(_|_)
   · match n with
     | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8=>cases a<;>cases b<;>rfl
     | m+9=>cases(show m=0 by omega);cases a<;>cases b<;>rfl
   · cases a<;>cases b<;>rfl
   · cases a<;>cases b<;>rfl

/-- **Sharpness of `2 ≤ d` — the `d₁ = d₂ = 1` threshold bridge bimodule**: for every pair of
positive loop multiplicities `1 ≤ q₁`, `1 ≤ q₂` (including all asymmetric choices `q₁ ≠ q₂`), the
`(8 + q₁ + q₂)`-dimensional connected basic algebra `A = ChainAlg k 1 1 q₁ q₂` has
`findim A = Findim A = findim Aᵐᵒᵖ = Findim Aᵐᵒᵖ = 1` and admits a `(10 + q₁ + q₂)`-dimensional
indecomposable two-sided-basic `(A, A)`-bimodule `W` simultaneously satisfying both the direct and
the cross realisation conditions. -/
theorem thresholdOne_bridgeBimodule_exists (k : Type u) [Field k] {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    let A := ChainAlg k 1 1 q₁ q₂
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      IsDirectRealisingBimodule k A W ∧
        IsCrossRealisingBimodule k A W ∧
        algebraFinrank k A (leftRestrict k A W) = 10 + q₁ + q₂ := by
 let A:=ChainAlg k 1 1 q₁ q₂;let B:=ChainAlg k 1 1 q₂ q₁
 let QL:=chainQuiver.{u} 1 1 q₁ q₂;let QR:=chainQuiver.{u} 1 1 q₂ q₁;let eR:=aT k 1 1 q₁ q₂
 let CL:=cr.{u} q₁ q₂;let CR:=em.{u} q₁ q₂;obtain⟨lN,ml,kp⟩:=g7.{u} q₁ q₂
 let S:=d9 k CL CR rfl lN ml kp;let W:=S.m eR;obtain⟨iL,iR⟩:=dZ k CL CR rfl lN ml kp eR
 let σR:CR.ix≃(cr.{u} q₂ q₁).ix:=
  {toFun:=c2 q₁ q₂,invFun:=c2 q₂ q₁,
   left_inv:=dW q₁ q₂,right_inv:=dW q₂ q₁}
 let eRB:(cr.{u} q₂ q₁).m k≃ₗ[B]CR.m k:=gQ k CR (cr q₂ q₁) σR (fun _=>rfl) fun b x=>by
   change gf b (c2 q₁ q₂ x) =((gf b (c2 q₁ q₂ x)).map (c2 q₂ q₁)).map (c2 q₁ q₂);rw[Option.map_map]
   have nG:c2 q₁ q₂∘c2 q₂ q₁=id:=ay (dW q₂ q₁);rw[nG,Option.map_id];rfl
 obtain⟨hbL,hpL⟩:=fP k hq₁ hq₂;obtain⟨kC,hpR⟩:=fP k hq₂ hq₁;have hind:IsIndecomposable W:=by
  let δ : CL.ix→(CL.ix→k):=fun z=>Pi.single z 1;have hδs:∀ x:CL.ix,δ x x=1:=fun x=>aG x 1
  have hδn:∀(x y:CL.ix),y≠x→δ x y=0:=fun _ _ h=>au h 1
  refine S.isIndecomposable_of_end eR ⟨(fun _=>0:CL.ix→k),(fun _=>1:CL.ix→k),
    fun h=>zero_ne_one (aS h ⟨ai 0⟩)⟩ ?_
  intro(f:(CL.ix→k)→(CL.ix→k)) gB hL hR lf;have iE:∀(c:k) (m:CL.ix→k),f (c•m)=c•f m:=fun c m=>by
   have h1:=hL (aF k A c) m;have i8:∀ x:CL.ix→k,CL.smulFun k (aF k A c) x=c•x:=fun x=>ay fun y=>by
     change c*x y+∑ a,∑ z,(if CL.sp a z=some y then(0:k)*x z else 0)=_;simp
   exact(ac f (i8 m)).symm.trans (h1.trans (i8 (f m)))
  let fK:(CL.ix→k)→ₗ[k](CL.ix→k):={toFun:=f,map_add':=fun x y=>(gB x y).symm,map_smul':=iE}
  have hbid:∀ z y:CL.ix,(CL.dg y≠CL.dg z∨CR.dg y≠CR.dg z)→f (δ z) y=0:=by
   rintro z y (h1|h2)
   · have he:CL.smulFun k (aE k QL (CL.dg z)) (δ z)=δ z:=ay fun w=>
      (CL.vs k (CL.dg z) (δ z) w).trans (by
       by_cases h:w=z
       · subst h;exact aw rfl
       · dsimp only[δ];rw[Pi.single_eq_of_ne h,ite_self])
     have h:=aS (hL (aE k QL (CL.dg z)) (δ z)) y
     exact(ac (fun u=>f u y) he).symm.trans
      (h.trans ((CL.vs k (CL.dg z) (f (δ z)) y).trans (am h1)))
   · have he:CR.smulFun k (aE k QR (CR.dg z)) (δ z)=δ z:=ay fun w=>
      (CR.vs k (CR.dg z) (δ z) w).trans (by
       by_cases h:(w:CL.ix)=z
       · subst w;exact aw rfl
       · rw[hδn z w h,ite_self])
     have h:=aS (hR (aE k QR (CR.dg z)) (δ z)) y
     exact(ac (fun u=>f u y) he).symm.trans
      (h.trans ((CR.vs k (CR.dg z) (f (δ z)) y).trans (am h2)))
  have hbdEq:∀ z y:CL.ix,CL.dg y=CL.dg z→CR.dg y=CR.dg z →(∀ n:Fin 10,1≤n.1→n.1≤8→z=⟨ai n⟩→y=z) ∧
    (z=⟨ai 0⟩→y=⟨ai 0⟩∨∃ r,y=⟨aj (ai r)⟩) ∧
    (z=⟨ai 9⟩→y=⟨ai 9⟩∨∃ s,y=⟨aj (aj s)⟩):=by
   intro z ⟨y⟩ h1 h2;have v1:=ac (fun w:aN 1 1=>w.down.1) h1;have v2:=ac (fun w:aN 1 1=>w.down.1) h2
   have gE:∀ m : ℕ,(hm:m<10) →(CL.dg ⟨ai ⟨m,hm⟩⟩).down.1 =
      (if m=0 then 0 else if m≤2 then 1 else if m≤5 then 2 else 3) ∧
     (CR.dg ⟨ai ⟨m,hm⟩⟩).down.1 =(if m=9 then 0 else if m=5∨m=8 then 1 else if m=2∨m=4∨m=7 then 2
      else 3):=fun m hm=>by
    match m with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9=>exact⟨rfl,rfl⟩|_+10=>omega
   refine⟨fun⟨n,hn⟩ g1 g2 hz=>?_,fun hz=>?_,fun hz=>?_⟩
   · subst hz;obtain⟨zn1,zn2⟩:=gE n hn;dsimp at g1 g2;rcases y with⟨m,hm⟩|(_|_)
     · obtain⟨ym1,ym2⟩:=gE m hm;rw[ym1,zn1]at v1;rw[ym2,zn2]at v2
       exact ac (fun t=>(⟨ai t⟩:CL.ix)) (aX (by dsimp;split_ifs at v1 v2<;>omega))
     · change 0=(CL.dg ⟨ai ⟨n,hn⟩⟩).down.1 at v1;rw[zn1]at v1;split_ifs at v1;omega
     · change 3=(CL.dg ⟨ai ⟨n,hn⟩⟩).down.1 at v1;change 0=(CR.dg ⟨ai ⟨n,hn⟩⟩).down.1 at v2
       rw[zn1]at v1;rw[zn2]at v2;split_ifs at v1 v2<;>omega
   · subst hz;rcases y with⟨m,hm⟩|(r|_)
     · obtain⟨ym1,_⟩:=gE m hm;change(CL.dg ⟨ai ⟨m,hm⟩⟩).down.1=0 at v1;rw[ym1]at v1
       exact Or.inl (ac (fun t=>(⟨ai t⟩:CL.ix)) (aX (by dsimp;split_ifs at v1;omega)))
     · exact Or.inr ⟨r,rfl⟩
     · change 3=0 at v1;omega
   · subst hz;rcases y with⟨m,hm⟩|(_|s)
     · obtain⟨_,ym2⟩:=gE m hm;change(CR.dg ⟨ai ⟨m,hm⟩⟩).down.1=0 at v2;rw[ym2]at v2
       exact Or.inl (ac (fun t=>(⟨ai t⟩:CL.ix)) (aX (by dsimp;split_ifs at v2;omega)))
     · change 0=3 at v1;omega
     · exact Or.inr ⟨s,rfl⟩
  let lam:Fin 10→k:=fun n=>f (δ ⟨ai n⟩) ⟨ai n⟩
  have hdiag:∀(n:Fin 10),1≤n.1→n.1≤8→f (δ ⟨ai n⟩)=lam n•δ ⟨ai n⟩:=fun n g1 g2=>ay fun y=>by
    change f (δ ⟨ai n⟩) y=lam n * δ ⟨ai n⟩ y;by_cases hy:y=⟨ai n⟩
    · rw[hy];exact((ac (_ * ·) (hδs _)).trans (bQ _)).symm
    · rw[hbid _ _ (Decidable.byContradiction fun h=>hy ((hbdEq _ y
       (Decidable.not_not.mp (not_or.mp h).1)
       (Decidable.not_not.mp (not_or.mp h).2)).1 n g1 g2 rfl)),hδn _ _ hy,a2]
  have hrelL:∀(a:ChainArr.{u} 1 1 q₁ q₂) (bx dG:CL.ix),
    CL.sp a bx=some dG→(∀ x,CL.sp a x=some dG→x=bx) →
    f (δ dG) dG=f (δ bx) bx:=fun a bx dG h0 hxu=>by
   have h1:=aS (hL (aW k QL a) (δ bx)) dG
   have oJ:CL.smulFun k (aW k QL a) (δ bx)=δ dG:=ay fun y=>(CL.as k a (δ bx) y).trans (by
     dsimp only[δ]
     rw[Finset.sum_eq_single bx (fun x _ hx=>by rw[Pi.single_eq_of_ne hx,ite_self])
      (fun h=>absurd (aI _) h),aG]
     by_cases hy:y=dG
     · subst hy;rw[if_pos h0,Pi.single_eq_same]
     · rw[if_neg (fun hc=>hy (Option.some.inj (hc.symm.trans h0))),Pi.single_eq_of_ne hy])
   refine(ac (fun u=>f u dG) oJ).symm.trans (h1.trans ?_)
   exact(CL.as k a (f (δ bx)) dG).trans (by
    rw[az bx (fun x _ hx=>am fun hc=>hx (hxu x hc)) (fun h=>absurd (aI _) h),aw h0])
  have hrelR:∀(b:ChainArr.{u} 1 1 q₂ q₁) (bx dG:CL.ix),
    CR.sp b bx=some dG→(∀ x,CR.sp b x=some dG→x=bx) →
    f (δ dG) dG=f (δ bx) bx:=fun b bx dG h0 hxu=>by
   have h1:=aS (hR (aW k QR b) (δ bx)) dG;let _:=CR.fin;let _:=CR.dec
   have oJ:CR.smulFun k (aW k QR b) (δ bx)=δ dG:=ay fun y=>(CR.as k b (δ bx) y).trans
     ((Finset.sum_eq_single (a:=(bx:CR.ix)) (fun x _ hx=>(ac (if CR.sp b x=some y then · else 0)
       (hδn bx x hx)).trans (ite_self _))
      (fun h=>absurd (aI _) h)).trans
      ((ac (if CR.sp b bx=some y then · else 0) (hδs bx)).trans (by
       by_cases hy:(y:CL.ix)=dG
       · rw[hy];exact(aw h0).trans (hδs dG).symm
       · exact(am fun hc=>hy (bg (hc.symm.trans h0))).trans (hδn dG y hy).symm)))
   refine(ac (fun u=>f u dG) oJ).symm.trans (h1.trans ?_)
   exact(CR.as k b (f (δ bx)) dG).trans ((Finset.sum_eq_single (a:=(bx:CR.ix))
     (fun x _ hx=>am fun hc=>hx (hxu x hc))
     (fun h=>absurd (aI _) h)).trans (aw h0))
  have hlL:∀(a:ChainArr.{u} 1 1 q₁ q₂) (i j:Fin 10),CL.sp a ⟨ai i⟩=some ⟨ai j⟩ →
    (∀ x:CL.ix,CL.sp a x=some ⟨ai j⟩→x=⟨ai i⟩) →
    lam j=lam i:=fun a i j h0 hu=>hrelL a _ _ h0 hu
  have huL:=@jT.{u} q₁ q₂;have huR:=@jU.{u} q₁ q₂;let c:=lam 0
  have e1:lam 1=c:=hlL (.leftStep 0) 0 1 rfl (huL _ 1 0 (Or.inl ⟨rfl,rfl,rfl⟩))
  have e3:lam 3=c:=(hlL .bridge 3 1 rfl (huL _ 1 3 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))).symm.trans e1
  have e6:lam 6=c:=(hlL (.rightStep 0) 3 6 rfl
    (huL _ 6 3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))).trans e3
  have e4:lam 4=c:=(hrelR (.rightStep 0) ⟨ai 4⟩ ⟨ai 3⟩ rfl
    (huR _ 3 4 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))).symm.trans e3
  have e2:lam 2=c:=
   (hlL .bridge 4 2 rfl (huL _ 2 4 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))).trans e4
  have e7:lam 7=c:=(hlL (.rightStep 0) 4 7 rfl
    (huL _ 7 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))).trans e4
  have e5:lam 5=c:=(hrelR .bridge ⟨ai 4⟩ ⟨ai 5⟩ rfl
    (huR _ 5 4 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))).trans e4
  have e8:lam 8=c:=(hlL (.rightStep 0) 5 8 rfl
    (huL _ 8 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))))).trans e5
  have e9:lam 9=c:=(hrelR (.leftStep 0) ⟨ai 9⟩ ⟨ai 8⟩ rfl
    (huR _ 8 9 (Or.inl ⟨rfl,rfl,rfl⟩))).symm.trans e8
  have hc_idem:c*c=c:=by
   have h:=aS (lf (δ ⟨ai 1⟩)) ⟨ai 1⟩;have mG:1≤(1:Fin 10).1:=Nat.le_refl 1
   have h1b:(1:Fin 10).1≤8:=Nat.le_add_right 1 7;rw[hdiag 1 mG h1b,iE,hdiag 1 mG h1b]at h
   have h1s : δ ⟨ai 1⟩ ⟨ai 1⟩=1:=hδs ⟨ai 1⟩
   have h':lam 1*(lam 1 * δ ⟨ai 1⟩ ⟨ai 1⟩)=lam 1 * δ ⟨ai 1⟩ ⟨ai 1⟩:=h
   have h'':lam 1*lam 1=lam 1:=by rw[h1s,mul_one]at h';exact h'
   exact(a7 (· * ·) e1.symm e1.symm).trans (h''.trans e1)
  have jX:c=0∨c=1:=(mul_eq_zero.mp (show c*(c-1)=0 by rw[mul_sub,mul_one,hc_idem,sub_self])).imp id
    sub_eq_zero.mp
  have h2c:∀ x:k,c*x+x*c=x→x=0:=fun x hx=>by
   rcases jX with h0|h1
   · rw[h0,zero_mul,mul_zero,add_zero]at hx;exact hx.symm
   · rw[h1,one_mul,mul_one]at hx;exact add_left_cancel (a:=x) (hx.trans (a3 x).symm)
  have hloop_eval:∀(a:ChainArr.{u} 1 1 q₁ q₂) (bx z₀:CL.ix),
    CL.sp a bx=some z₀→(∀ x y,CL.sp a x=some y→x=bx∧y=z₀) →
    f (δ bx) bx=c→f (δ z₀)=c•δ z₀:=fun a bx z₀ h0 hall0 oD=>by
   have h1:CL.smulFun k (aW k QL a) (δ bx)=δ z₀:=ay fun y=>(CL.as k a (δ bx) y).trans
     ((az bx (fun x _ hx=>by rw[hδn bx x hx,ite_self])
      (fun h=>absurd (aI _) h)).trans (by
      rw[hδs];by_cases hy:y=z₀
      · rw[hy,if_pos h0,hδs]
      · rw[if_neg fun hc=>hy (hall0 bx y hc).2,hδn z₀ y hy]))
   refine(ac f h1).symm.trans ((hL (aW k QL a) (δ bx)).trans (ay fun y=>
    (CL.as k a (f (δ bx)) y).trans ?_))
   change _=c * δ z₀ y;by_cases hy:y=z₀
   · rw[hy,hδs,mul_one,← oD]
     exact(az bx (fun x _ hx=>am fun hc=>hx (hall0 x z₀ hc).1)
      (fun h=>absurd (aI _) h)).trans (aw h0)
   · rw[hδn z₀ y hy,mul_zero];exact aq fun x _=>am fun hc=>hy (hall0 x y hc).2
  have hfl:∀ r,f (δ ⟨aj (ai r)⟩)=c•δ ⟨aj (ai r)⟩:=fun r=>
   hloop_eval (.leftLoop r) ⟨ai 0⟩ ⟨aj (ai r)⟩ rfl (fun⟨x⟩ y hc=>by
    rcases x with⟨m,hm⟩|(_|_)
    · match m with
      | 0=>exact⟨rfl,(bg hc).symm⟩
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9=>nomatch hc
      | _+10=>omega
    · nomatch hc
    · nomatch hc) rfl
  have hfr:∀ s,f (δ ⟨aj (aj s)⟩)=c•δ ⟨aj (aj s)⟩:=fun s=>
   hloop_eval (.rightLoop s) ⟨ai 9⟩ ⟨aj (aj s)⟩ rfl (fun⟨x⟩ y hc=>by
    rcases x with⟨m,hm⟩|(_|_)
    · match m with
      | 9=>exact⟨rfl,(bg hc).symm⟩
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8=>nomatch hc
      | _+10=>omega
    · nomatch hc
    · nomatch hc) e9
  have hend_eval:∀{ι : Type} [a5 ι] [aH ι] (bx:CL.ix) (emb : ι→CL.ix),cl emb→(∀ t,emb t≠bx) →
    (∀ t,CL.dg (emb t)=CL.dg bx∧CR.dg (emb t)=CR.dg bx) →
    (∀ y,CL.dg y=CL.dg bx→CR.dg y=CR.dg bx→y=bx∨∃ t,y=emb t) →
    f (δ bx) bx=c→(∀ t,f (δ (emb t))=c•δ (emb t)) →
    f (δ bx)=c•δ bx:=fun{ι} _ _ bx emb i5 hne hdg hcl oD qz=>by
   have hsum:∀(g : ι→(CL.ix→k)) (y:CL.ix),
     (∑ t : ι,g t) y=∑ t : ι,g t y:=fun g y=>Finset.sum_apply y _ g
   have hex:f (δ bx)=c•δ bx+∑ t : ι,f (δ bx) (emb t)•δ (emb t):=ay fun y=>by
    change f (δ bx) y=c * δ bx y+(∑ t : ι,f (δ bx) (emb t)•δ (emb t)) y;rw[hsum]
    by_cases hbd:CL.dg y=CL.dg bx∧CR.dg y=CR.dg bx
    · rcases hcl y hbd.1 hbd.2 with hy|⟨t,hy⟩
      · rw[hy,hδs,bQ,oD,aq fun s _=>by
         change _ * δ (emb s) bx=0;rw[hδn _ _ (hne s).symm,mul_zero],a3]
      · rw[hy,hδn _ _ (hne t),a2,bI,az t (fun s _ hs=>by
          change _ * δ (emb s) (emb t)=0;rw[hδn _ _ (fun hc=>hs (i5 hc.symm)),mul_zero])
          (fun h=>absurd (aI _) h)]
        exact((ac (_ * ·) (hδs (emb t))).trans (bQ _)).symm
    · have kt:CL.dg y≠CL.dg bx∨CR.dg y≠CR.dg bx:=
       Decidable.or_iff_not_imp_left.mpr fun g1 g2=>hbd ⟨Decidable.not_not.mp g1,g2⟩
      rw[hbid _ _ kt,hδn _ _ (fun hc=>hbd (by subst hc;exact⟨rfl,rfl⟩)),a2,
       bI,
       aq fun s _=>by
        change _ * δ (emb s) y=0;rw[hδn _ _ (fun hc=>hbd (by subst hc;exact hdg s)),mul_zero]]
   have hffx:c•f (δ bx)+∑ t : ι,(f (δ bx) (emb t)*c)•δ (emb t)=f (δ bx):=
    ((a7 (· + ·) rfl (aJ rfl fun t _=>((smul_smul (f (δ bx) (emb t)) c (δ (emb t))).symm.trans
      (ac (f (δ bx) (emb t) • ·) (qz t).symm)).trans
      (fK.map_smul (f (δ bx) (emb t)) (δ (emb t))).symm)).trans
     ((a7 (· + ·) (fK.map_smul c (δ bx)).symm (map_sum fK _ _).symm).trans
      ((fK.map_add _ _).symm.trans (ac f hex.symm)))).trans (lf (δ bx))
   rw[hex];refine add_eq_left.mpr (aq fun t _=>?_)
   have h:=aS hffx (emb t)
   change c*f (δ bx) (emb t)+(∑ s : ι,(f (δ bx) (emb s)*c)•δ (emb s)) (emb t) =
    f (δ bx) (emb t) at h
   rw[hsum,az t (fun s _ hs=>by
     change _ * δ (emb s) (emb t)=0;rw[hδn _ _ (fun hc=>hs (i5 hc.symm)),mul_zero])
     (fun u=>absurd (aI _) u)]at h
   change c*_+(_*c) * δ (emb t) (emb t)=_ at h;rw[hδs,mul_one]at h;rw[h2c _ h,zero_smul]
  have hf0:f (δ ⟨ai 0⟩)=c•δ ⟨ai 0⟩:=hend_eval ⟨ai 0⟩ (fun r:Fin q₁=>⟨aj (ai r)⟩)
    (fun _ _ hc=>by cases hc;rfl) (fun _ hc=>by cases hc) (fun _=>⟨rfl,rfl⟩)
    (fun y g1 g2=>(hbdEq _ y g1 g2).2.1 rfl) rfl hfl
  have hf9:f (δ ⟨ai 9⟩)=c•δ ⟨ai 9⟩:=hend_eval ⟨ai 9⟩ (fun s:Fin q₂=>⟨aj (aj s)⟩)
    (fun _ _ hc=>by cases hc;rfl) (fun _ hc=>by cases hc) (fun _=>⟨rfl,rfl⟩)
    (fun y g1 g2=>(hbdEq _ y g1 g2).2.2 rfl) e9 hfr
  have nY:∀ z:CL.ix,f (δ z)=c•δ z:=fun⟨z⟩=>by
   rcases z with⟨n,hn⟩|(r|s)
   · match n with
     | 0=>exact hf0
     | 1=>
      exact(hdiag 1 (Nat.le_add_left 1 0) (Nat.le_add_right 1 7)).trans (ac (· • _) e1)
     | 2=>
      exact(hdiag 2 (Nat.le_add_left 1 1) (Nat.le_add_right 2 6)).trans (ac (· • _) e2)
     | 3=>
      exact(hdiag 3 (Nat.le_add_left 1 2) (Nat.le_add_right 3 5)).trans (ac (· • _) e3)
     | 4=>
      exact(hdiag 4 (Nat.le_add_left 1 3) (Nat.le_add_right 4 4)).trans (ac (· • _) e4)
     | 5=>
      exact(hdiag 5 (Nat.le_add_left 1 4) (Nat.le_add_right 5 3)).trans (ac (· • _) e5)
     | 6=>
      exact(hdiag 6 (Nat.le_add_left 1 5) (Nat.le_add_right 6 2)).trans (ac (· • _) e6)
     | 7=>
      exact(hdiag 7 (Nat.le_add_left 1 6) (Nat.le_add_right 7 1)).trans (ac (· • _) e7)
     | 8=>
      exact(hdiag 8 (Nat.le_add_left 1 7) (Nat.le_add_right 8 0)).trans (ac (· • _) e8)
     | m+9=>cases(show m=0 by omega);exact hf9
   · exact hfl r
   · exact hfr s
  have j1:∀ m:CL.ix→k,f m=c•m:=fun m=>by
   have hsum:∀(g:CL.ix→(CL.ix→k)) (y:CL.ix),
     (∑ z:CL.ix,g z) y=∑ z:CL.ix,g z y:=fun g y=>Finset.sum_apply y _ g
   have hm:m=∑ z:CL.ix,m z•δ z:=ay fun y=>((hsum _ y).trans ((az y (fun z _ hz=>by
      change m z * δ z y=0;rw[hδn z y hz.symm,mul_zero])
     (fun h=>absurd (aI _) h)).trans
     (by change m y * δ y y=m y;rw[hδs,mul_one]))).symm
   have hf1:f m=∑ z:CL.ix,m z•(c•δ z):=
    (ac fK hm).trans ((map_sum fK _ _).trans (aJ rfl fun z _=>
     (fK.map_smul (m z) (δ z)).trans (ac (m z • ·) (nY z))))
   exact hf1.trans (ay fun y=>(hsum _ y).trans ((az y (fun z _ hz=>by
      change m z*(c * δ z y)=0;rw[hδn z y hz.symm,mul_zero,mul_zero])
     (fun h=>absurd (aI _) h)).trans
     (by change m y*(c * δ y y)=c*m y;rw[hδs,mul_one,mul_comm])))
  rcases jX with hc|hc
  · exact Or.inl fun m=>(j1 m).trans (ay fun y=>by change c*m y=0;rw[hc,zero_mul])
  · exact Or.inr fun m=>(j1 m).trans (ay fun y=>by change c*m y=m y;rw[hc,one_mul])
 obtain⟨hfL,_,hfR,_⟩:=chainAlg_finitisticDimension k (d₁:=1) (d₂:=1) (by omega) (by omega) hq₁ hq₂
 have hD:IsDirectRealisingBimodule k A W:=⟨hind,bV iL.symm hbL,bV iR.symm
    (cL eR.toRingEquiv _ (bV eRB.toModuleIso kC)),
   (projectiveDimension_eq_of_iso iL).trans (hpL.trans hfL.symm),
   (projectiveDimension_eq_of_iso iR).trans ((cC eR.toRingEquiv _).trans
     ((projectiveDimension_eq_of_iso eRB.symm.toModuleIso).trans (hpR.trans hfR.symm)))⟩
 have hC:cn k A W:=⟨hD.1,hD.2.1,hD.2.2.1,hD.2.2.2.2.trans (hfR.trans hfL.symm),
   hD.2.2.2.1.trans (hfL.trans hfR.symm)⟩
 refine⟨W,hD,hC,(d3 k iL).trans ((dp k CL).trans ?_)⟩
 change Fintype.card (ULift.{u} (Fin 10⊕(Fin q₁⊕Fin q₂)))=10+q₁+q₂
 simp only[Fintype.card_ulift,Fintype.card_sum,Fintype.card_fin];omega

/-- **Negative resolution of MathOverflow 320543 under both one-sided pairing conventions**: in
every universe `u`, not every nontrivial connected finite-dimensional left- and right-basic
`k`-algebra admits an indecomposable two-sided-basic `(A, A)`-bimodule realising the little
finitistic dimensions of `A` and `Aᵐᵒᵖ`, under either the cross-paired or the direct-paired
convention. -/
theorem not_every_connected_basic_algebra_realises :
    ¬ (∀ (k A : Type u) [Field k] [Ring A] [Nontrivial A] [Algebra k A] [Module.Finite k A],
        IsConnectedRing A →
        IsBasicModule (ModuleCat.of A A) →
        IsBasicModule (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) →
        ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
          IsCrossRealisingBimodule k A W) ∧
    ¬ (∀ (k A : Type u) [Field k] [Ring A] [Nontrivial A] [Algebra k A] [Module.Finite k A],
        IsConnectedRing A →
        IsBasicModule (ModuleCat.of A A) →
        IsBasicModule (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) →
        ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
          IsDirectRealisingBimodule k A W) := by
 obtain⟨hdim,hconn,hbL,kC,_,_,_,_,hnoD,hnoC⟩:=minimalWitness_counterexample (ULift.{u} ℚ)
 have _:Nontrivial (ChainAlg (ULift.{u} ℚ) 2 2 2 1):=
  Module.nontrivial_of_finrank_pos (by rw[hdim];omega)
 exact⟨fun h=>hnoC (h (ULift.{u} ℚ) (ChainAlg (ULift.{u} ℚ) 2 2 2 1) hconn hbL kC),
  fun h=>hnoD (h (ULift.{u} ℚ) (ChainAlg (ULift.{u} ℚ) 2 2 2 1) hconn hbL kC)⟩

end Mathoverflow320543

end
