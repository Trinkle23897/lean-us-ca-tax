import TaxLaw.DisclosureAuthority
import TaxLaw.RecordsDemandConsequences
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure ForeignReportingPerson where
  corporation : Bool
  bank23039 : Bool
  domestic7701a4 : Bool
  taxable23101or23400or23501 : Bool
  noncorporateUSPerson7701a30 : Bool
  deriving Repr, ToJson, FromJson
def statePerson6038 (q : ForeignReportingPerson) :=
  q.taxable23101or23400or23501 && ((q.corporation && q.domestic7701a4) || q.bank23039)
def stateUSPerson (q : ForeignReportingPerson) :=
  if q.corporation then q.domestic7701a4 && q.taxable23101or23400or23501 else q.noncorporateUSPerson7701a30
structure ForeignEntityDuty where
  -- For a chain, apply the vote-or-value test at each level after attribution.
  foreignCorporateControlChainBP : List (Nat × Nat)
  prescribedCFCShareholderReport : Bool
  partnershipCapitalOrProfitsOrApplicableLossBP : Nat
  prescribedReportOnPartnershipControlledByTenPercentGroup : Bool
  regulatoryExemptionIncludingOtherFiler : Bool
  deriving Repr, ToJson, FromJson
def information6038 (f : ForeignEntityDuty) :=
  let chain := f.foreignCorporateControlChainBP
  let partnership := f.partnershipCapitalOrProfitsOrApplicableLossBP
  !f.regulatoryExemptionIncludingOtherFiler &&
    ((!chain.isEmpty && chain.all (fun (vote,value) => Preparers.controlBps vote value)) ||
      f.prescribedCFCShareholderReport || partnership > 5000 ||
      (f.prescribedReportOnPartnershipControlledByTenPercentGroup && partnership ≥ 1000))
structure StateForeignCopy where
  yearBegan : Nat
  person : ForeignReportingPerson
  control : ForeignEntityDuty
  failedToSupply : Bool
  default : ContinuingDefault
  reasonableCauseWithoutWillfulNeglect : Bool
  originalFiledWithoutCopy : Bool
  unsolicitedCure : Bool
  requirementsNotification : Option Date
  agreesAttachSubsequentOriginals : Bool
  agreement : Option DisclosureAccount
  boardWaivedCents : Nat
  deriving Repr, ToJson, FromJson
def suppliedCopyTimely (q : StateForeignCopy) :=
  q.default.firstCured.any (fun d => d.valid && d.stamp ≤ q.default.asOf.stamp &&
    (q.unsolicitedCure || q.requirementsNotification.any (fun n =>
      withinProgram n (California.Statute.plusDays 90 n) d)))
def disclosureForTaxYear (year : Nat) (q : DisclosureAccount) :=
  bindingDisclosure q && q.profile.queriedYearStart.valid && q.profile.queriedYearStart.year == year
def copyRequired6038 (p : StateForeignCopy) :=
  statePerson6038 p.person && p.yearBegan ≥ 1997 && information6038 p.control
def copyPenaltyCents (p : StateForeignCopy) :=
  let required := copyRequired6038 p && !p.reasonableCauseWithoutWillfulNeglect
  let clock := defaultClock required p.failedToSupply p.default
  let info : Preparers.Copies := ⟨p.yearBegan,statePerson6038 p.person,information6038 p.control,
    p.originalFiledWithoutCopy && suppliedCopyTimely p,p.agreesAttachSubsequentOriginals,0,clock⟩
  let vda := p.agreement.filter (disclosureForTaxYear p.yearBegan)
  if vda.any oldAssessmentWaived then 0
  else 100 * Preparers.abroadCopies info - (if vda.isSome then p.boardWaivedCents else 0)
def ownedEntityRows (src : String) (p : StateForeignCopy) : Plan Effect :=
  let required := copyRequired6038 p
  let charged := required && p.yearBegan ≥ 1998 && defaultDatesOK p.default
  let cure := p.originalFiledWithoutCopy && suppliedCopyTimely p && p.agreesAttachSubsequentOriginals
  let row := directRow
  ⟨src,[
    row required "Apply the incorporated section 6038 foreign entity reporting requirements.",
    row required "State modifications to subsection (a).",
    row required "Furnish FTB a copy of the required IRS information.",
    row (statePerson6038 p.person) "Within the limited domestic corporation or bank definition.",
    row charged "Net monetary charge after reasonable cause, correction and authorized waiver." ++
      [clause charged False (.cents (copyPenaltyCents p)),
       clause (required && !defaultDatesOK p.default) False (.review "Check the continuing failure dates.")],
    row charged "$1,000 initial and per additional 30 days or fraction after 90 days.",
    row charged "Cap additional penalty, excluding the initial amount, at $24,000.",
    row (required && cure) "No penalty for this corrected missing attachment.",
    row (suppliedCopyTimely p) "Voluntary or timely corrective copy.",
    row p.agreesAttachSubsequentOriginals "Agrees to attach copies to subsequent original returns.",
    row (p.agreement.any (disclosureForTaxYear p.yearBegan)) "FTB may waive any or all of this penalty under an Article 8 agreement.",
    row (p.yearBegan < 1998) "Penalty excluded for this earlier year.",
    row (p.yearBegan ≥ 1997) "Reporting law applies from 1997."]⟩
def stateDomesticFiler : ForeignReportingPerson := ⟨true,false,true,true,false⟩
def controlChainCase : StateForeignCopy :=
  ⟨2024,stateDomesticFiler,⟨[(5001,0),(0,5001)],false,0,false,false⟩,true,
   ⟨⟨2025,4,15⟩,none,some ⟨2025,5,1⟩,some ⟨2025,7,31⟩,⟨2025,8,1⟩⟩,false,true,false,
   some ⟨2025,5,1⟩,true,none,0⟩
theorem foreign_ownership_and_copy_deadline :
    let q := controlChainCase
    information6038 q.control ∧
    !information6038 {q.control with foreignCorporateControlChainBP := [(5001,0),(5000,5000)]} ∧
    copyPenaltyCents q = 200000 ∧ copyPenaltyCents {q with yearBegan := 1997} = 0 ∧
    copyPenaltyCents {q with default := {q.default with firstCured := some ⟨2025,7,30⟩}} = 0 :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
