import TaxLaw.SellerDefense
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, FromJson, ToJson for Basis, Request, ReliefFacts, BadDelay, Advice

inductive DelayFacts where
  | request (q : Request)
  | area (q : Emergency)
  | accident (q : ReliefFacts) (disasterCausedDefault : Bool)
       (statementExceptionUnderCriteria6592d : Bool)
  | error (q : BadDelay)
  | federalLease (unpaidDuringCV79Injunction : Bool) (endDay paidOn : Nat)
  | relied (q : Advice)
  deriving Repr, FromJson, ToJson

inductive Power where
  | noReliefHere
  | mayExtend (through interestFrom : Date) (interestPrincipal : Nat)
  | emergencyOrder (d : Extension)
  | relievePenalty (mandatoryOnFinding emergencyPermitted statementOutstanding : Bool)
  | mayRelieveInterest (onFinding emergencyPermitted statementOutstanding : Bool)
  | noInterestOrPenalty
  | boardMayCancel6051or6201AndAdditions (mustSupplyDocuments : Bool)
  deriving Repr, DecidableEq, ToJson

def announcementOk (q : Emergency) :=
  q.issued.valid && q.decision.valid &&
    !q.endedExclusive.any (fun d => !d.valid || d.stamp ≤ q.issued.stamp)

def lateBudget (q : Request) :=
  match q.basis with
  | .stateCreditorUnpaidBecauseLateBudget d _ => d.valid && d.stamp>d.year*10000+701
  | _ => true

def access (k : String) : ProcedureRule DelayFacts Power
  | .request q => do
    guard (k=="6459" && q.due.valid && q.filed.valid && lateBudget q)
    let (last,amount) := maxExtension q
    -- The creditor provision in (b) sets a separate expiry.
    return .onlyWhen (q.filed.stamp≤last.stamp) .noReliefHere (.mayExtend last q.due amount)
  | .area q => do
    guard (k=="6459.5")
    let e ← (extend q).toOption
    return .onlyWhen e.departmentMayExtend .noReliefHere (.emergencyOrder e)
  | .accident q disasterCause criteria => do
    guard (!q.event.governorStateOfEmergencyInArea || announcementOk q.event)
    let area := q.event.governorStateOfEmergencyInArea && window q.event
    if k="6592" then
      return ⟨canExcuse q,area,.noReliefHere,
          .relievePenalty (excused q.cause) false (filingOutstanding q.cause && !criteria),
          .relievePenalty (excused q.cause) true false⟩
    else if k="6593" then
      let inScope := q.failureTimelyReturnOrPay &&
        ["6459","6480.4","6480.8","6513","6591","6592.5"].contains q.penaltyNumber
      let possible := disasterCause && q.cause.ordinaryCare && !q.cause.willfulNeglect
      return ⟨inScope,area,.noReliefHere,.mayRelieveInterest possible false (filingOutstanding q.cause),
               .mayRelieveInterest possible true false⟩
    else none
  | .error q => do
    guard (k=="6593.5" && q.periodBegan.valid)
    let ok := q.periodBegan.stamp≥19990701 &&
      (q.officialEmployeeUnreasonableErrorOrDelayCausedEvenInPart ||
       q.collectingStateAgencyErrorOrDelayDirectCause)
    return ⟨ok,q.significantTaxpayerContribution,.noReliefHere,
            .mayRelieveInterest true false (!q.swornFactsAndRequiredInfo),.noReliefHere⟩
  | .federalLease underOrder stop paid => do
    guard (k=="6594")
    return .onlyWhen (underOrder && withinDays stop 60 paid) .noReliefHere .noInterestOrPenalty
  | .relied q => do
    guard (k=="6596" && !q.requester.isEmpty && !q.claimant.isEmpty)
    return .onlyWhen (personal q) .noReliefHere
         (.boardMayCancel6051or6201AndAdditions (!q.bothCopiesSwornFactsAndInformation))

def springRelief (year : Nat) : DelayFacts :=
  .accident ⟨"6591",true,false,⟨true,true,false,true,false⟩,
    {spring false with decision:=⟨year,1,7⟩}⟩ true false

theorem emergency_anniversary :
    resolve (access "6592") (springRelief 2025)=some (.relievePenalty true true false) ∧
    resolve (access "6592") (springRelief 2026)=some (.relievePenalty true false true) ∧
    resolve (access "6593") (springRelief 2025)=some (.mayRelieveInterest true true false) :=
    by decide +kernel

def budgetDelay : DelayFacts :=
  .request ⟨⟨2025,7,31⟩,⟨2025,8,31⟩,500000,.stateCreditorUnpaidBecauseLateBudget ⟨2025,9,15⟩ 320000⟩
theorem budget_interest_base :
   resolve (access "6459") budgetDelay=some (.mayExtend ⟨2025,10,31⟩ ⟨2025,7,31⟩ 180000) :=
   by decide +kernel

theorem authority_and_relief (k : String) (x : DelayFacts) (v : Power) :
    resolve (access k) x=some v ↔ permits (access k) x v :=
  prescribed_effect (access k) x v
end TaxLaw.ReturnsAndCollectionLaw
