/-
  CMP.Holon — Priority 1: Holon and Exchange structures

  Defines the core types for CMP's exchange criterion:
  - Holon: a structured proposition with claim, compresses, predicts, falsifies
  - HolonMorphism: structure-preserving map between holons
  - ExactSquare: commutation condition for two transformation paths
  - Key theorem: implication preservation + perturbation stability => reconstruction fidelity

  No Mathlib dependency — standalone definitions for readability.
-/

-- Use (Prop → Prop) as our "set of propositions" to avoid Mathlib dependency.
-- A PropSet is a predicate: `s p` means `p ∈ s`.
abbrev PropSet := Prop → Prop

namespace PropSet

def empty : PropSet := fun _ => False
def singleton (p : Prop) : PropSet := fun q => q = p
def inter (s₁ s₂ : PropSet) : PropSet := fun p => s₁ p ∧ s₂ p
def isEmpty (s : PropSet) : Prop := ∀ p, ¬(s p)

end PropSet

/-- A Holon is the minimal unit of structured exchange in CMP.
    Each holon carries a claim together with its epistemic context:
    what it compresses, what it predicts, and what would falsify it. -/
structure Holon where
  /-- The proposition itself -/
  claim : Prop
  /-- Prior complexity this claim synthesizes -/
  compresses : PropSet
  /-- Observable consequences if the claim holds -/
  predicts : PropSet
  /-- Evidence that would invalidate the claim -/
  falsifies : PropSet

/-- Structural equivalence of holons: all four fields agree extensionally. -/
def Holon.structurallyEquiv (h₁ h₂ : Holon) : Prop :=
  h₁.claim = h₂.claim ∧
  h₁.compresses = h₂.compresses ∧
  h₁.predicts = h₂.predicts ∧
  h₁.falsifies = h₂.falsifies

/-- Structural equivalence is reflexive. -/
theorem Holon.structurallyEquiv_refl (h : Holon) : h.structurallyEquiv h :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Structural equivalence is symmetric. -/
theorem Holon.structurallyEquiv_symm {h₁ h₂ : Holon}
    (heq : h₁.structurallyEquiv h₂) : h₂.structurallyEquiv h₁ :=
  ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩

/-- Structural equivalence is transitive. -/
theorem Holon.structurallyEquiv_trans {h₁ h₂ h₃ : Holon}
    (h12 : h₁.structurallyEquiv h₂) (h23 : h₂.structurallyEquiv h₃) :
    h₁.structurallyEquiv h₃ :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
   h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩

/-- A HolonMorphism is a representational transformation between holons.
    It maps each structural field and carries evidence of what it preserves. -/
structure HolonMorphism (source target : Holon) where
  /-- The morphism preserves the Predicts field (implication preservation) -/
  preserves_predicts : source.predicts = target.predicts
  /-- The morphism preserves the Falsifies field (epistemic vulnerability) -/
  preserves_falsifies : source.falsifies = target.falsifies
  /-- The morphism preserves the Compresses field (context preservation) -/
  preserves_compresses : source.compresses = target.compresses
  /-- The morphism preserves the Claim (reconstruction fidelity) -/
  preserves_claim : source.claim = target.claim

/-- A weaker morphism that only preserves Predicts and Falsifies.
    This is what "implication preservation" gives you in practice. -/
structure ImplicationMorphism (source target : Holon) where
  preserves_predicts : source.predicts = target.predicts
  preserves_falsifies : source.falsifies = target.falsifies

/-- Every full morphism induces an implication morphism. -/
def HolonMorphism.toImplication {s t : Holon} (f : HolonMorphism s t) :
    ImplicationMorphism s t :=
  { preserves_predicts := f.preserves_predicts
    preserves_falsifies := f.preserves_falsifies }

/-- Identity morphism: every holon maps to itself. -/
def HolonMorphism.id (h : Holon) : HolonMorphism h h :=
  { preserves_predicts := rfl
    preserves_falsifies := rfl
    preserves_compresses := rfl
    preserves_claim := rfl }

/-- Composition of holon morphisms. -/
def HolonMorphism.comp {h₁ h₂ h₃ : Holon}
    (f : HolonMorphism h₁ h₂) (g : HolonMorphism h₂ h₃) : HolonMorphism h₁ h₃ :=
  { preserves_predicts := f.preserves_predicts.trans g.preserves_predicts
    preserves_falsifies := f.preserves_falsifies.trans g.preserves_falsifies
    preserves_compresses := f.preserves_compresses.trans g.preserves_compresses
    preserves_claim := f.preserves_claim.trans g.preserves_claim }

/-- An ExactSquare for holon exchange.

    Given a holon H and two cognitive systems S₁, S₂:
    - Path A: S₁ encodes H → transmits → S₂ decodes
    - Path B: H is transformed → S₂ encodes → S₁ decodes

    The square commutes when both paths produce structurally equivalent
    terminal holons. -/
structure ExactSquare where
  /-- The source holon being exchanged -/
  source : Holon
  /-- Terminal holon via Path A -/
  pathA_terminal : Holon
  /-- Terminal holon via Path B -/
  pathB_terminal : Holon
  /-- Path A morphism from source to terminal -/
  pathA : HolonMorphism source pathA_terminal
  /-- Path B morphism from source to terminal -/
  pathB : HolonMorphism source pathB_terminal
  /-- Commutation: both terminals are structurally equivalent -/
  commutes : pathA_terminal.structurallyEquiv pathB_terminal

/-! ## The Key Theorem: Independence of Operational Tests

    The paper's three operational tests for the exact-square criterion:
    1. Reconstruction fidelity — both paths reconstruct structural fields
    2. Implication preservation — both paths preserve predictions/falsifiers
    3. Perturbation stability — small changes don't break commutation

    Question: does (2) + (3) entail (1)?
-/

/-- A perturbation of a holon: same Predicts and Falsifies, potentially
    different Claim and Compresses. Models "surface-level changes that
    preserve meaning." -/
structure Perturbation (h : Holon) where
  /-- The perturbed holon -/
  perturbed : Holon
  /-- Perturbation preserves prediction structure -/
  same_predicts : h.predicts = perturbed.predicts
  /-- Perturbation preserves falsification structure -/
  same_falsifies : h.falsifies = perturbed.falsifies

/-- An exchange path: a transformation on holons that preserves
    Predicts and Falsifies (implication preservation by construction). -/
structure ExchangePath where
  /-- The transformation -/
  transform : Holon → Holon
  /-- Preserves Predicts -/
  preserves_predicts : ∀ h : Holon, h.predicts = (transform h).predicts
  /-- Preserves Falsifies -/
  preserves_falsifies : ∀ h : Holon, h.falsifies = (transform h).falsifies

/-- Perturbation stability: the path produces structurally equivalent
    terminals for any perturbation of the source. -/
def ExchangePath.perturbationStable (p : ExchangePath) (h : Holon) : Prop :=
  ∀ (pert : Perturbation h),
    (p.transform h).structurallyEquiv (p.transform pert.perturbed)

/-! ### Negative result: the tests ARE independent -/

/-- **Theorem**: Implication preservation + perturbation stability do NOT
    entail reconstruction fidelity in general.

    Counterexample: a "projection path" that preserves Predicts/Falsifies
    perfectly but maps all Claims to True and all Compresses to empty.
    This path is perturbation-stable (all perturbations map to the same
    terminal) and preserves implications, but destroys claims. -/
theorem tests_are_independent :
    ∃ (p : ExchangePath) (h : Holon),
      p.perturbationStable h ∧
      ¬(h.claim = (p.transform h).claim) := by
  -- The projection path: keep Predicts/Falsifies, project Claim to True
  refine ⟨{
    transform := fun h => {
      claim := True
      compresses := PropSet.empty
      predicts := h.predicts
      falsifies := h.falsifies
    }
    preserves_predicts := fun _ => rfl
    preserves_falsifies := fun _ => rfl
  }, {
    claim := False
    compresses := PropSet.singleton True
    predicts := PropSet.empty
    falsifies := PropSet.empty
  }, ?_, ?_⟩
  · -- Perturbation stability: transform sends everything to the same
    -- Claim and Compresses, and preserves Predicts/Falsifies from the
    -- perturbed input, which equals the source's by the perturbation condition
    intro pert
    exact ⟨rfl, rfl, pert.same_predicts, pert.same_falsifies⟩
  · -- Claim not preserved: False ≠ True
    simp

/-! ### Positive result: exact square commutes on implication structure -/

/-- **Theorem**: Any two exchange paths automatically produce terminals with
    the same Predicts and Falsifies fields. Implication preservation is a
    consequence of the exchange path definition, not an independent test.

    This means the exact square ALWAYS commutes on the implication structure
    (Predicts/Falsifies) — commutation on full structural equivalence is
    what requires the additional reconstruction fidelity test. -/
theorem exact_square_implication_commutes
    (pA pB : ExchangePath) (h : Holon) :
    (pA.transform h).predicts = (pB.transform h).predicts ∧
    (pA.transform h).falsifies = (pB.transform h).falsifies := by
  constructor
  · calc (pA.transform h).predicts
        = h.predicts := (pA.preserves_predicts h).symm
      _ = (pB.transform h).predicts := pB.preserves_predicts h
  · calc (pA.transform h).falsifies
        = h.falsifies := (pA.preserves_falsifies h).symm
      _ = (pB.transform h).falsifies := pB.preserves_falsifies h

/-- This commutation is perturbation-stable. -/
theorem exact_square_implication_perturbation_stable
    (pA pB : ExchangePath) (h : Holon) (pert : Perturbation h) :
    (pA.transform pert.perturbed).predicts = (pB.transform pert.perturbed).predicts ∧
    (pA.transform pert.perturbed).falsifies = (pB.transform pert.perturbed).falsifies :=
  exact_square_implication_commutes pA pB pert.perturbed

/-! ### The dependency structure

    Combining the positive and negative results:

    - **Implication preservation**: AUTOMATIC from exchange path definition.
      Not an independent test — it's baked into what "exchange path" means.

    - **Perturbation stability on implications**: AUTOMATIC (proven above).

    - **Reconstruction fidelity (Claim/Compresses preservation)**: INDEPENDENT.
      Cannot be derived from implication preservation + perturbation stability.
      The projection counterexample proves this.

    **Conclusion for the paper**: The three operational tests decompose into
    a dependent pair (implication preservation + perturbation stability on
    implications, which are consequences of the exchange definition) and
    one independent test (reconstruction fidelity). The paper should present
    reconstruction fidelity as the genuinely non-trivial operational test.

    This is a genuine structural finding: two of the three tests are
    entailed by the definition of structure-preserving exchange, and the
    third (reconstruction fidelity) is what distinguishes genuine exchange
    from "implication-preserving projection" — a formal characterization
    of the appeasement failure mode.

    **Appeasement characterized formally**: An exchange path that preserves
    Predicts/Falsifies but not Claim/Compresses is performing implication
    preservation without reconstruction fidelity. This is exactly what
    appeasement looks like: the surface implications match (agreement on
    predictions and falsifiers) but the underlying structural content
    (what the claim actually IS, what prior complexity it synthesizes)
    has been replaced. -/

/-- An appeasement path: preserves implications but not structure. -/
def ExchangePath.isAppeasement (p : ExchangePath) : Prop :=
  ∃ h : Holon,
    -- Predictions and falsifiers are preserved (automatic)
    -- but claim or compresses are NOT preserved
    (h.claim ≠ (p.transform h).claim ∨
     h.compresses ≠ (p.transform h).compresses)

/-- The projection path from our counterexample is an appeasement path. -/
theorem projection_is_appeasement :
    let p : ExchangePath := {
      transform := fun h => {
        claim := True
        compresses := PropSet.empty
        predicts := h.predicts
        falsifies := h.falsifies
      }
      preserves_predicts := fun _ => rfl
      preserves_falsifies := fun _ => rfl
    }
    p.isAppeasement := by
  simp only [ExchangePath.isAppeasement]
  refine ⟨{ claim := False, compresses := PropSet.singleton True,
             predicts := PropSet.empty, falsifies := PropSet.empty }, ?_⟩
  left
  simp
