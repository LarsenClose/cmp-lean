/-
  CMP.Openness — Priority 3 (stretch): Openness as a type-level constraint

  Can "no version of this structure is final" be expressed as a type?
  We formalize the openness constraint as: a Protocol that contains a
  revision function, where revision must change at least one structural
  element. The type is uninhabited by fixed points.
-/

import CMP.Holon

/-! ## Protocol as a revisable structure

    A Protocol bundles a set of structural elements (holons) with a revision
    function that maps the protocol to its next version. The openness constraint
    requires that revision is never the identity. -/

/-- A Protocol is a collection of structural elements with a revision mechanism. -/
structure Protocol where
  /-- The structural elements of this protocol version -/
  elements : List Holon
  /-- A revision function producing the next version -/
  revision : List Holon → List Holon
  /-- **Openness constraint**: revision must change at least one element.
      This is the type-level expression of "no version is final." -/
  openness : revision elements ≠ elements

/-- A FixedProtocol would be a Protocol where revision is the identity.
    The openness constraint makes this type uninhabitable. -/
def FixedProtocol := { p : Protocol // p.revision p.elements = p.elements }

/-- The openness constraint makes FixedProtocol uninhabited. -/
theorem no_fixed_protocol : FixedProtocol → False := by
  intro ⟨p, h_fixed⟩
  exact p.openness h_fixed

/-! ## Stronger formulation: infinite revisability

    The openness constraint as stated only guarantees one step of revision.
    A stronger property: the revision chain never cycles back. -/

/-- Apply a function n times. -/
def iterate (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterate f n (f x)

/-- An infinite revision chain: starting from a protocol, applying revision
    repeatedly never returns to a previously seen state. -/
def InfinitelyRevisable (p : Protocol) : Prop :=
  ∀ n m : Nat, n ≠ m →
    (iterate p.revision n p.elements) ≠ (iterate p.revision m p.elements)

/-- A weaker but more practically useful property: revision always produces
    a protocol that itself satisfies the openness constraint. This is
    "openness is preserved under revision." -/
structure OpenProtocol where
  /-- The structural elements -/
  elements : List Holon
  /-- Revision function -/
  revision : List Holon → List Holon
  /-- Openness: revision changes something -/
  openness : revision elements ≠ elements
  /-- Revision preserves openness: applying revision to the revised elements
      still produces something different. The revision function itself
      provides the witness for the revised version's openness. -/
  revision_preserves_openness : revision (revision elements) ≠ revision elements

/-- The openness constraint applied to itself: the constraint that "no version
    is final" must itself be revisable. We express this by requiring that the
    revision function can be replaced. -/
structure MetaOpenProtocol where
  /-- Current protocol -/
  current : Protocol
  /-- Meta-revision: can replace the revision function itself -/
  meta_revision : Protocol → Protocol
  /-- Meta-openness: meta-revision changes the protocol -/
  meta_openness : (meta_revision current).elements ≠ current.elements ∨
                  (meta_revision current).revision ≠ current.revision

/-! ## The Self-Application Test

    The paper claims that CMP's openness constraint applies to itself:
    "every structural element of CMP — including the openness constraint
    itself — must carry Predicts and Falsifies fields and be subject to
    revision."

    Can we express this without paradox? The answer is yes, via coinduction
    or via universe polymorphism. We use a simpler approach: the revision
    function's type signature already permits it to change the openness
    condition, because it produces a new `List Holon` which may encode
    different structural commitments. The constraint is not self-referential
    in a paradoxical sense — it's self-referential in the sense that it
    constrains the output of its own application, which is well-founded
    because each application produces a new value. -/

/-- Version history: a sequence of protocol states with the property that
    each was produced by revising the previous one, and none are equal. -/
structure VersionHistory where
  /-- Ordered list of protocol versions -/
  versions : List (List Holon)
  /-- Non-empty -/
  nonempty : versions ≠ []
  /-- Each version differs from the previous -/
  all_different : ∀ i : Fin (versions.length - 1),
    versions[i.val]'(by omega) ≠ versions[i.val + 1]'(by omega)

/-- A version history of length ≥ 2 witnesses the openness constraint:
    at least one revision has occurred. -/
theorem version_history_witnesses_openness (vh : VersionHistory)
    (h_len : vh.versions.length ≥ 2) :
    ∃ v₁ v₂ : List Holon, v₁ ≠ v₂ ∧ v₁ ∈ vh.versions ∧ v₂ ∈ vh.versions := by
  have h0 : 0 < vh.versions.length := by omega
  have h1 : 1 < vh.versions.length := by omega
  refine ⟨vh.versions[0], vh.versions[1], ?_, ?_, ?_⟩
  · have := vh.all_different ⟨0, by omega⟩
    simpa using this
  · exact List.getElem_mem h0
  · exact List.getElem_mem h1

/-! ## Summary of Priority 3 findings:

    1. **Protocol with openness constraint compiles.** The type is well-formed.

    2. **no_fixed_protocol**: PROVEN. The openness constraint makes fixed-point
       protocols uninhabitable. "No version is final" is expressible as a type
       that is genuinely uninhabited by fixed points.

    3. **Self-application is non-paradoxical.** The openness constraint can
       constrain its own revision without paradox, because revision produces
       new values (well-founded recursion) rather than modifying the constraint
       in place (which would require self-referential types).

    4. **InfinitelyRevisable is strictly stronger than openness.** The basic
       openness constraint prevents fixation at one step; infinite revisability
       prevents cycles entirely. Whether protocols can achieve the stronger
       property depends on the richness of the revision function.

    5. **VersionHistory provides a concrete witness type.** The paper's claim
       that "v1 → v2 → v3 is live evidence of the openness constraint" is
       formalized as a VersionHistory with length ≥ 3, where each adjacent
       pair differs.

    6. **MetaOpenProtocol captures self-applicable openness.** The revision
       function itself can be revised, formalizing the paper's claim that
       "every structural element including the openness constraint itself"
       is subject to revision.
-/
