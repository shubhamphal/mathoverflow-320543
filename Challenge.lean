module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Mathoverflow320543

open CategoryTheory Limits ModuleCat Algebra.TensorProduct

universe u

noncomputable def finitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  sSup {d : WithBot ℕ∞ | ∃ M : ModuleCat.{u} A,
    Module.Finite A M ∧ projectiveDimension M ≠ ⊤ ∧ projectiveDimension M = d}

noncomputable def bigFinitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  sSup {d : WithBot ℕ∞ | ∃ M : ModuleCat.{u} A,
    projectiveDimension M ≠ ⊤ ∧ projectiveDimension M = d}

def IsIndecomposable {C : Type*} [Category* C] [Abelian C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ Y Z : C, Nonempty (X ≅ biprod Y Z) → IsZero Y ∨ IsZero Z

def IsBasicModule {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∃ (n : ℕ) (S : Fin n → ModuleCat.{u} A),
    (∀ i, IsIndecomposable (S i)) ∧
      (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
        Nonempty (M ≅ ∐ S)

def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  ∀ (B C : Type u) [Ring B] [Ring C],
    Nonempty (A ≃+* B × C) → Subsingleton B ∨ Subsingleton C

noncomputable def leftRestrict (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : ModuleCat.{u} A :=
  (restrictScalars (includeLeftRingHom : A →+* TensorProduct k A (MulOpposite A))).obj W

noncomputable def rightRestrict (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : ModuleCat.{u} Aᵐᵒᵖ :=
  (restrictScalars
    (includeRight : Aᵐᵒᵖ →ₐ[k] TensorProduct k A (MulOpposite A)).toRingHom).obj W

def IsDirectRealisingBimodule (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : Prop :=
  IsIndecomposable W ∧
    IsBasicModule (leftRestrict k A W) ∧
    IsBasicModule (rightRestrict k A W) ∧
    projectiveDimension (leftRestrict k A W) = finitisticDimension A ∧
    projectiveDimension (rightRestrict k A W) = finitisticDimension Aᵐᵒᵖ

def IsCrossRealisingBimodule (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))) : Prop :=
  IsIndecomposable W ∧
    IsBasicModule (leftRestrict k A W) ∧
    IsBasicModule (rightRestrict k A W) ∧
    projectiveDimension (rightRestrict k A W) = finitisticDimension A ∧
    projectiveDimension (leftRestrict k A W) = finitisticDimension Aᵐᵒᵖ

def IsFaithfulModule {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∀ a : A, (∀ m : M, a • m = 0) → a = 0

def IsGeneralisedTiltingModule {A : Type u} [Ring A] (T : ModuleCat.{u} A) : Prop :=
  projectiveDimension T ≠ ⊤ ∧
    (∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext.{u} T T i)) ∧
    ∃ (r : ℕ) (f : ModuleCat.of A A ⟶ ModuleCat.of A (Fin r → T)), Mono f

theorem regularBimodule_realises_zero (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (hconn : IsConnectedRing A)
    (hbasL : IsBasicModule (ModuleCat.of A A))
    (hbasR : IsBasicModule (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ))
    (hfdL : finitisticDimension A = (0 : ℕ))
    (hfdR : finitisticDimension Aᵐᵒᵖ = (0 : ℕ)) :
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      IsDirectRealisingBimodule k A W ∧ IsCrossRealisingBimodule k A W := sorry

structure QuiverSpec (V E : Type u) where
  /-- Source (tail) vertex of each arrow. -/
  src : E → V
  /-- Target (head) vertex of each arrow. -/
  tgt : E → V

def QuiverSpec.opp {V E : Type u} (Q : QuiverSpec V E) : QuiverSpec V E where
  src := Q.tgt
  tgt := Q.src

def QuiverSpec.IsConnected {V E : Type u} (Q : QuiverSpec V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen
    (fun x y => ∃ a : E, (Q.src a = x ∧ Q.tgt a = y) ∨ (Q.src a = y ∧ Q.tgt a = x)) u v

structure RadSqZeroAlg (k : Type u) {V E : Type u} (Q : QuiverSpec V E) where
  /-- Coordinates on the vertex idempotents `e_v`. -/
  vert : V → k
  /-- Coordinates on the arrows `a : E`. -/
  arr : E → k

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

theorem radSqZeroAlg_finrank (k : Type u) [Field k] {V E : Type u} [Fintype V] [Fintype E]
    (Q : QuiverSpec V E) :
    Module.finrank k (RadSqZeroAlg k Q) = Fintype.card V + Fintype.card E := sorry

theorem radSqZeroAlg_isConnectedRing (k : Type u) [Field k] {V E : Type u}
    (Q : QuiverSpec V E) (hQ : Q.IsConnected) :
    IsConnectedRing (RadSqZeroAlg k Q) := sorry

theorem radSqZeroAlg_isBasicModule (k : Type u) [Field k] {V E : Type u}
    [Finite V] [Finite E] (Q : QuiverSpec V E) :
    IsBasicModule (ModuleCat.of (RadSqZeroAlg k Q) (RadSqZeroAlg k Q)) := sorry

noncomputable def algebraFinrank (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (M : Type u) [AddCommGroup M] [Module A M] : ℕ :=
  @Module.finrank k M _ _ (Module.compHom M (algebraMap k A))

abbrev ChainVert (d₁ d₂ : ℕ) : Type u :=
  ULift.{u} (Fin (d₁ + d₂ + 2))

inductive ChainArr (d₁ d₂ q₁ q₂ : ℕ) : Type u
  | leftLoop : Fin q₁ → ChainArr d₁ d₂ q₁ q₂
  | leftStep : Fin d₁ → ChainArr d₁ d₂ q₁ q₂
  | bridge : ChainArr d₁ d₂ q₁ q₂
  | rightStep : Fin d₂ → ChainArr d₁ d₂ q₁ q₂
  | rightLoop : Fin q₂ → ChainArr d₁ d₂ q₁ q₂
  deriving DecidableEq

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

instance instFintypeChainArr.{v} (d₁ d₂ q₁ q₂ : ℕ) : Fintype (ChainArr.{v} d₁ d₂ q₁ q₂) :=
  Fintype.ofEquiv (ULift.{v} ((Fin q₁ ⊕ Fin d₁) ⊕ (PUnit.{1} ⊕ (Fin d₂ ⊕ Fin q₂))))
    (chainArrEquiv.{v} d₁ d₂ q₁ q₂).symm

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

abbrev ChainAlg (k : Type u) (d₁ d₂ q₁ q₂ : ℕ) : Type u :=
  RadSqZeroAlg k (chainQuiver d₁ d₂ q₁ q₂)

theorem chainAlg_finrank (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    Module.finrank k (ChainAlg k d₁ d₂ q₁ q₂) = 2 * (d₁ + d₂) + 3 + q₁ + q₂ := sorry

theorem chainAlg_opp_algEquiv (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    Nonempty ((ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ ≃ₐ[k] ChainAlg k d₂ d₁ q₂ q₁) := sorry

theorem chainAlg_isConnectedRing (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    IsConnectedRing (ChainAlg k d₁ d₂ q₁ q₂) := sorry

theorem chainAlg_isBasicModule (k : Type u) [Field k] (d₁ d₂ q₁ q₂ : ℕ) :
    IsBasicModule (ModuleCat.of (ChainAlg k d₁ d₂ q₁ q₂) (ChainAlg k d₁ d₂ q₁ q₂)) ∧
      IsBasicModule (ModuleCat.of (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ) := sorry

theorem chainAlg_finitisticDimension (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    finitisticDimension (ChainAlg k d₁ d₂ q₁ q₂) = (d₁ : ℕ) ∧
      bigFinitisticDimension (ChainAlg k d₁ d₂ q₁ q₂) = (d₁ : ℕ) ∧
      finitisticDimension (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ = (d₂ : ℕ) ∧
      bigFinitisticDimension (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ = (d₂ : ℕ) := sorry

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
        IsIndecomposable M → projectiveDimension M ≠ ⊤ → ∃ i, Nonempty (M ≅ Ind i)) := sorry

theorem chainAlg_direct_realising_iff (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    (∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d₁ d₂ q₁ q₂) (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ),
      IsDirectRealisingBimodule k (ChainAlg k d₁ d₂ q₁ q₂) W) ↔ q₁ = q₂ := sorry

theorem chainAlg_cross_realising_iff (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    (∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d₁ d₂ q₁ q₂) (ChainAlg k d₁ d₂ q₁ q₂)ᵐᵒᵖ),
      IsCrossRealisingBimodule k (ChainAlg k d₁ d₂ q₁ q₂) W) ↔ d₁ = d₂ ∧ q₁ = q₂ := sorry

theorem chainAlg_symmetric_realising_iff (k : Type u) [Field k] {d q₁ q₂ : ℕ}
    (hd : 2 ≤ d) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    ((∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d d q₁ q₂) (ChainAlg k d d q₁ q₂)ᵐᵒᵖ),
      IsDirectRealisingBimodule k (ChainAlg k d d q₁ q₂) W) ↔ q₁ = q₂) ∧
    ((∃ W : ModuleCat.{u}
        (TensorProduct k (ChainAlg k d d q₁ q₂) (ChainAlg k d d q₁ q₂)ᵐᵒᵖ),
      IsCrossRealisingBimodule k (ChainAlg k d d q₁ q₂) W) ↔ q₁ = q₂) := sorry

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
        IsCrossRealisingBimodule k A W) := sorry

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
      ¬ IsGeneralisedTiltingModule (rightRestrict k A W) := sorry

theorem decomposableRealiser_exists (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    let A := ChainAlg k d₁ d₂ q₁ q₂
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      ¬ IsIndecomposable W ∧
        algebraFinrank k A (leftRestrict k A W) = 2 + q₁ + q₂ ∧
        IsBasicModule (leftRestrict k A W) ∧
        IsBasicModule (rightRestrict k A W) ∧
        projectiveDimension (leftRestrict k A W) = finitisticDimension A ∧
        projectiveDimension (rightRestrict k A W) = finitisticDimension Aᵐᵒᵖ := sorry

theorem rickardTensorRealiser_exists (k : Type u) [Field k] {d₁ d₂ q₁ q₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    let A := ChainAlg k d₁ d₂ q₁ q₂
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      IsIndecomposable W ∧
        algebraFinrank k A (leftRestrict k A W) = (1 + q₁) * (1 + q₂) ∧
        projectiveDimension (leftRestrict k A W) = finitisticDimension A ∧
        projectiveDimension (rightRestrict k A W) = finitisticDimension Aᵐᵒᵖ ∧
        ¬ IsBasicModule (leftRestrict k A W) ∧
        ¬ IsBasicModule (rightRestrict k A W) := sorry

theorem thresholdOne_bridgeBimodule_exists (k : Type u) [Field k] {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    let A := ChainAlg k 1 1 q₁ q₂
    ∃ W : ModuleCat.{u} (TensorProduct k A (MulOpposite A)),
      IsDirectRealisingBimodule k A W ∧
        IsCrossRealisingBimodule k A W ∧
        algebraFinrank k A (leftRestrict k A W) = 10 + q₁ + q₂ := sorry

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
          IsDirectRealisingBimodule k A W) := sorry

end Mathoverflow320543

end
