import TaxLaw.CheckConformity

namespace TaxLaw.CheckLaterLaw
open Lean StatutoryCheck

inductive Reference where
  | noStatutoryReference
  | ordinary (laterThanReference : Bool)
  | expressAsOf (cutoff enactment : California.Date)
  | referredFederalAmendment (corporation : Bool) (facts : CheckConformity.Amendment)
  | otherContraryContext
  deriving Repr, ToJson, FromJson

inductive Effect where
  | includesAmendmentOrAddition | outsideExpressCutoff
  | federalReading (reply : ConstructionLaw.Reply)
  deriving DecidableEq, Repr, ToJson

def onFederal : Outcome ConstructionLaw.Reply → Outcome Effect
  | .ordinary a | .special a => .special (.federalReading a)
  | .needs s => .needs s
  | .outside => .outside

def resolve : Reference → Outcome Effect
  | .noStatutoryReference => .outside
  | .ordinary _ => .ordinary .includesAmendmentOrAddition
  | .expressAsOf cutoff enactment =>
    if !cutoff.valid || !enactment.valid then .needs "Invalid cutoff or enactment date."
    else if enactment.stamp > cutoff.stamp then .special .outsideExpressCutoff
    else .special .includesAmendmentOrAddition
  | .referredFederalAmendment co x => onFederal (CheckConformity.run co (.amendment x))
  | .otherContraryContext => .needs "Identify the special version rule."

def Law (x : Reference) (y : Outcome Effect) : Prop :=
  match x with
  | .noStatutoryReference => y = .outside
  | .ordinary _ => y = .ordinary .includesAmendmentOrAddition
  | .expressAsOf through enacted =>
    (¬(through.valid ∧ enacted.valid) ∧ y = .needs "Invalid cutoff or enactment date.") ∨
    (through.valid ∧ enacted.valid ∧
      ((enacted.stamp ≤ through.stamp ∧ y = .special .includesAmendmentOrAddition) ∨
       (through.stamp < enacted.stamp ∧ y = .special .outsideExpressCutoff)))
  | .referredFederalAmendment co amendment =>
    ∃ v, CheckConformity.reading co (.amendment amendment) v ∧ y = onFederal v
  | .otherContraryContext => y = .needs "Identify the special version rule."

theorem agrees (x : Reference) (y) : resolve x = y ↔ Law x y := by
  cases x <;> simp [Law,resolve,← CheckConformity.conformity_agrees] <;> grind

def section9 : Rule :=
  let change : CheckConformity.Amendment := ⟨⟨2025,7,4⟩,.ordinary,.codified,.ordinary,
    ⟨2025,1,1⟩,⟨2025,12,31⟩,CheckEffective.annual 2025⟩
  rule Law resolve agrees (.referredFederalAmendment false change)

end TaxLaw.CheckLaterLaw
