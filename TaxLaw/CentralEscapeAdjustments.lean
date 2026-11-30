import TaxLaw.StatementsOfCentralProperty
import TaxLaw.FinancePopulationBasis
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure EscapedUtility where
  year : Nat
  assessed : Date
  entered : Date
  writtenWaivers : List (Date × Date)
  additionalUnitDollars : Nat
  additionalNonunitDollars : Nat
  willfulEvasiveConcealmentCausedEscape : Bool
  fraudOrBoardCollusionCausedEscape : Bool
  inaccurateReportCausedEscape : Bool
  reportWillfulOrFraud : Bool
  boardNonValueError : Bool
  reportingReliefCents : Nat
  deriving Repr, ToJson, FromJson
def escapeCause (p : EscapedUtility) : BoardRoll.ErrorBasis :=
  if p.willfulEvasiveConcealmentCausedEscape || p.fraudOrBoardCollusionCausedEscape then .conceal863
  else if p.inaccurateReportCausedEscape then if p.reportWillfulOrFraud then .deliberateReport else .reporting
  else if p.boardNonValueError then .boardNonValue else .boardOpinionOrOther
def writtenWaiverEnd (due : Date) (waivers : List (Date × Date)) :=
  waivers.foldl (fun last (consented,extended) => BoardRoll.extendWindow last consented extended true) due
def decemberPeriods (year : Nat) (d : Date) :=
  d.year*12+d.month+(if d.day>10 then 1 else 0)-(year*12+12)
def escapeAudit (x : EscapedUtility) : BoardRoll.Audit :=
  let kind := escapeCause x
  let due := writtenWaiverEnd ⟨x.year + BoardRoll.outerYears kind,7,1⟩ x.writtenWaivers
  let timely := x.assessed.valid && x.entered.valid && x.assessed.stamp≤due.stamp && x.entered.stamp≥x.assessed.stamp
  ⟨kind,x.additionalUnitDollars+x.additionalNonunitDollars,decemberPeriods x.year x.entered,
   0,false,0,x.reportingReliefCents,timely,false⟩
structure UtilityExcess where
  year : Nat
  originallyAssessed : Date
  corrected : Date
  credited : Date
  writtenWaivers : List (Date × Date)
  samePartyAndAuditPeriod : Bool
  excessDollars : Nat
  boardNonJudgmentError : Bool
  deriving Repr, ToJson, FromJson
def creditAudit (x : UtilityExcess) : BoardRoll.Audit :=
  let due := writtenWaiverEnd (Procedure.months x.originallyAssessed 48) x.writtenWaivers
  let covered := x.samePartyAndAuditPeriod && x.corrected.valid &&
    CountyEqualization.within x.corrected x.originallyAssessed due && x.credited.valid
  ⟨.boardOpinionOrOther,0,0,if covered then x.excessDollars else 0,x.boardNonJudgmentError,
    decemberPeriods x.year x.credited,0,true,false⟩
def concealedValueRows (src : String) (x : EscapedUtility) : Plan RegionalEffect :=
  let a := escapeAudit x
  let concealed := a.reason == .conceal863 && (BoardRoll.audit a).isOk
  ⟨src,[regionalRow concealed "Add escape penalty.",regionalRow concealed "Add to unallocated unit." ++
      regionalAmount concealed (25*x.additionalUnitDollars),
    regionalRow concealed "Add to nonunitary assessment." ++ regionalAmount concealed (25*x.additionalNonunitDollars)]⟩
structure UtilityAudit where
  escapeItems : List EscapedUtility
  byAudit : Bool
  excessiveItems : List UtilityExcess
  discoveredFiscal : Nat
  defer : Bool
  receivingRatePPM : Nat
  deriving Repr, ToJson, FromJson
def utilityAuditRows (src : String) (p : UtilityAudit) : Plan RegionalEffect :=
  let allItems := p.escapeItems.map escapeAudit
  let included := allItems.filter (fun a => (BoardRoll.audit a).isOk)
  let credits := if p.byAudit then p.excessiveItems.map creditAudit else []
  let debit := (included.map BoardRoll.debit).sum
  let credit := (credits.map BoardRoll.credit).sum
  let net := ((debit : Rat)-credit)/4
  let applies := !included.isEmpty
  ⟨src,[seek (included.length != allItems.length) "Exclude or reconcile invalid/untimely escape entries." ++
      startsOn applies ⟨p.discoveredFiscal+(if p.defer then 1 else 0),7,1⟩ ++
      regionalRow applies "Total before offsets including penalties and interest-equivalent assessment." ++ measured applies ((debit : Rat)/4),
    regionalRow applies "Signed net assessment on selected roll, then tax at that roll's rate." ++ measured applies net ++
      measured applies (net*p.receivingRatePPM/1000000),
    regionalRow (applies && p.byAudit) "Offset includes December 10 interest equivalent only on nonjudgment board overassessment." ++
      measured (applies && p.byAudit) ((credit : Rat)/4)]⟩
def escapedEnergy : EscapedUtility :=
  ⟨2021,⟨2025,3,7⟩,⟨2025,4,9⟩,[],50000,10000,false,true,false,false,false,0⟩
theorem december_tenth_cycle :
    decemberPeriods 2021 ⟨2022,1,10⟩ = 1 ∧ decemberPeriods 2021 ⟨2022,1,11⟩ = 2 ∧
    BoardRoll.grossPenalty (escapeAudit escapedEnergy) = 1500000 := by decide

structure EscapeCertificate where
  escapeRealty : Bool
  assessed : Date
  securedShownDated : Date
  bonaFidePurchaseOrAttachedEncumbranceForValue : Option Date
  originalAssesseeAndAmountsCertificateRecorded : Option Date
  originalPartyOwnsLandInCounty : Bool
  supervisorsApproved : Bool
  otherPropertySecures : Bool
  collectionSafe : Bool
  writtenCertificateOfReleaseOrSubordination : Bool
  bonaFidePurchaserEncumbrancerOrLessee : Bool
  deriving Repr, ToJson, FromJson
def escapeCertificateRows (src : String) (x : EscapeCertificate) : Plan RegionalEffect :=
  let protectedBuyer := x.escapeRealty && x.bonaFidePurchaseOrAttachedEncumbranceForValue.any
    (fun d => d.stamp<x.assessed.stamp && d.stamp<x.securedShownDated.stamp)
  let record := x.originalAssesseeAndAmountsCertificateRecorded
  let lien := protectedBuyer && record.isSome && x.originalPartyOwnsLandInCounty
  let release := lien && x.supervisorsApproved && (x.otherPropertySecures || x.collectionSafe)
  ⟨src,[regionalRow protectedBuyer "No escape lien on that realty. Collector may record original debtor, assessments and penalties in any county." ++
      regionalRow lien "Judgment-lien force and priority against debtor's realty in recording county." ++
      startsOn lien (record.getD x.assessed),
    regionalRow release "Collector may release all or part or subordinate at any time.",
    regionalRow x.writtenCertificateOfReleaseOrSubordination "Certificate may be recorded in any county." ++
      regionalRow (x.writtenCertificateOfReleaseOrSubordination && x.bonaFidePurchaserEncumbrancerOrLessee)
      "Conclusive evidence to extent certified."]⟩
end TaxLaw.StateProcedureLaw
