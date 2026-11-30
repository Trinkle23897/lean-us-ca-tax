import TaxLaw.DisputedSettlementRules
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive FranchiseCharge where
  | tax | interest | penalty | additionToTax | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive AgreementCapacity where
  | own | forAnotherPerson | forEstate | outside
  deriving Repr, DecidableEq, ToJson, FromJson
structure ClosingInstrument where
  chargePart : String
  charge : FranchiseCharge
  capacity : AgreementCapacity
  boardItselfContracts : Bool
  contractingPartyAuthorizedByBoardInWriting : Bool
  instrumentInWriting : Bool
  dateEntered : Date
  statedDeadline : Option Date
  laterAgreedDeadline : Option Date
  boardItselfApprovedOn : Option Date
  fraudShown : Bool
  malfeasanceShown : Bool
  materialMisrepresentationShown : Bool
  deriving Repr, ToJson, FromJson
def authorityForClosing (q : ClosingInstrument) :=
  ["10","10.2","11"].contains q.chargePart && q.charge != .other && q.capacity != .outside &&
    (q.boardItselfContracts || q.contractingPartyAuthorizedByBoardInWriting)
def conclusiveInstrument (q : ClosingInstrument) :=
  let deadline := q.laterAgreedDeadline <|> q.statedDeadline
  authorityForClosing q && q.instrumentInWriting && q.dateEntered.valid &&
    q.boardItselfApprovedOn.any (fun d => d.valid && q.dateEntered.stamp ≤ d.stamp &&
       deadline.all (fun last => last.valid && d.stamp ≤ last.stamp))
def groundsToReopen (q : ClosingInstrument) :=
  q.fraudShown || q.malfeasanceShown || q.materialMisrepresentationShown
def closingInstrumentRows (src : String) (q : ClosingInstrument) : Plan Effect :=
  let final := conclusiveInstrument q
  let exception := groundsToReopen q
  ⟨src,[
    directRow (authorityForClosing q) "FTB or its delegate authorized in writing may enter a written agreement with the person or a represented person or estate for any taxable period.",
    [clause final False (.instruction "Timely approval by the Franchise Tax Board itself makes the agreement final and conclusive."),
     clause (final && exception) False (.instruction "Fraud, malfeasance or material misrepresentation exception shown.")],
    [clause final exception (.instruction "No state officer, employee or agent may reopen the agreed matters or modify the agreement.")],
    [clause final exception (.instruction "In any proceeding honor the agreement and conforming determinations, assessments, collections, payments, abatements, refunds and credits without annulment, modification or disregard.")]]⟩
def closingExample : ClosingInstrument :=
  ⟨"10.2",.additionToTax,.forEstate,false,true,true,⟨2025,3,15⟩,some ⟨2025,4,1⟩,
   some ⟨2025,4,10⟩,some ⟨2025,4,10⟩,false,false,false⟩
theorem authorized_closing_and_exception :
    let q := closingExample
    conclusiveInstrument q ∧ !conclusiveInstrument {q with laterAgreedDeadline := none} ∧
    !conclusiveInstrument {q with contractingPartyAuthorizedByBoardInWriting := false} ∧
    groundsToReopen {q with malfeasanceShown := true} := by decide +kernel
end TaxLaw.StateProcedureLaw
