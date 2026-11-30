import TaxLaw.ClosingStatements
import TaxLaw.ReturnDates
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open ReturnsData

inductive SecurityClass where
 | stock | investmentCompany | optionOrFuture | firstTierDebt | laterDebt
 | digitalOnly | other
 deriving Repr, ToJson, FromJson

def issuerStart : SecurityClass → Option Nat
 | .stock => some 2011
 | .investmentCompany => some 2012
 | .optionOrFuture | .firstTierDebt => some 2014
 | .laterDebt => some 2016
 | .other | .digitalOnly => none

structure SecurityMovement where
  transferorBroker : Bool
  prescribedTransferor : Bool
  toBroker : Bool
  coveredInTransferorHands : Bool
  digitalOnly : Bool
  excludedByRegulation : Bool
  settled : Date
  alternativeDeadline : Option Date
  holidays : List Date
  deriving Repr, ToJson, FromJson

def coveredMovement (q : SecurityMovement) :=
  (q.transferorBroker || q.prescribedTransferor) && q.toBroker && q.coveredInTransferorHands &&
     !q.digitalOnly && !q.excludedByRegulation

theorem ordinary_transfer_iff (q : SecurityMovement) :
   coveredMovement q ↔
      (q.transferorBroker ∨ q.prescribedTransferor) ∧ q.toBroker ∧
      q.coveredInTransferorHands ∧ !q.digitalOnly ∧ !q.excludedByRegulation := by
  simp [coveredMovement,and_assoc]

inductive AlternativeReporting where
 | allHoldersExempt | rule2a7Fund
 | k1 (sCorp timelyFiledAndDeliveredEverywhere : Bool)
 | form2439 (ricOrReit undistributedCapitalGain timelyFiledAndDeliveredEverywhere : Bool)
 | publicReport (dedicatedAccessibleSite signedComplete : Bool) (posted : Date)
     (yearsAvailableOnIssuerOrSuccessorSite : Nat)
 | ordinary
 deriving Repr, ToJson, FromJson

inductive IssuerRelief where
 | exempt | throughK1 | through2439AdjustBasis | publicForTenYears
 deriving Repr, ToJson, DecidableEq

def issuerRelief (deadline : Date) : AlternativeReporting → Option IssuerRelief
 | .allHoldersExempt | .rule2a7Fund => some .exempt
 | .k1 true true => some .throughK1
 | .form2439 true true true => some .through2439AdjustBasis
 | .publicReport true true p years =>
   if p.valid && p.stamp ≤ deadline.stamp && years≥10 then some .publicForTenYears else none
 | _ => none

theorem public_report_iff (accessible signed : Bool) (posted due : Date) (years : Nat) :
  issuerRelief due (.publicReport accessible signed posted years) = some .publicForTenYears ↔
  accessible ∧ signed ∧ posted.valid ∧ posted.stamp ≤ due.stamp ∧ 10 ≤ years := by
  cases accessible <;> cases signed <;> simp [issuerRelief,and_assoc]

structure IssuerEvent where
  security : SecurityClass
  basisAffectingAction : Bool
  day : Date
  independentNominee : Bool
  substitute : AlternativeReporting
  holidays : List Date
  deriving Repr, ToJson, FromJson

inductive BasisQuery where
 | movement (x : SecurityMovement)
 | action (x : IssuerEvent)
 | correctQuantitativeEffect (differentBasis : Bool) (determined : Date) (holidays : List Date)
 deriving Repr, ToJson, FromJson

inductive BasisRequirement where
 | outOfScope
 | brokerStatement (byDay : Date)
 | form8937 (irs recipient : Date) (toNominee : Bool)
 | alternative (relief : IssuerRelief)
 | correct8937 (byDay : Date)
 deriving Repr, ToJson, DecidableEq

def securitiesFiling (k : String) : BasisQuery → Option (Resolution BasisRequirement)
 | .movement q => do
   guard (k=="US:6045A" && q.settled.valid && q.settled.year==2025 && q.holidays.all Date.valid)
   guard (!(q.digitalOnly && q.coveredInTransferorHands))
   let last := q.alternativeDeadline.getD (California.Statute.plusDays 15 q.settled)
   let day ← Returns.following last q.holidays
   return .onlyWhen (coveredMovement q) .outOfScope (.brokerStatement day)
 | .action q => do
   guard (k=="US:6045B" && q.day.valid && q.day.year==2025 && q.holidays.all Date.valid)
   let applies := q.basisAffectingAction && (issuerStart q.security).any (· ≤ q.day.year)
   let (a,b) := issuerDue q.day
   let irs ← Returns.following a q.holidays
   let recipients ← Returns.following b q.holidays
   let relief := issuerRelief irs q.substitute
   return ⟨applies,relief.isSome,.outOfScope,.form8937 irs recipients q.independentNominee,
           .alternative (relief.getD .exempt)⟩
 | .correctQuantitativeEffect changed facts holidays => do
   guard (k=="US:6045B" && facts.valid && holidays.all Date.valid)
   let d ← Returns.following (California.Statute.plusDays 45 facts) holidays
   return .onlyWhen changed .outOfScope (.correct8937 d)

theorem nominal_basis_deadlines (d : Date) :
   (issuerDue d).1.stamp = min (California.Statute.plusDays 45 d).stamp
                               (issuerDue d).2.stamp := by
  simp only [issuerDue]; split <;> omega

def onlineIssuer (years : Nat) : BasisQuery :=
  .action ⟨.stock,true,⟨2025,12,12⟩,true,
      .publicReport true true ⟨2026,1,15⟩ years,[]⟩

theorem security_messages (k : String) (x : BasisQuery) (v : BasisRequirement) :
    resolve (securitiesFiling k) x=some v ↔ permits (securitiesFiling k) x v :=
  prescribed_effect (securitiesFiling k) x v
end TaxLaw.RealEstateLaw
