import TaxLaw.MathCorrections
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Roll where
  eligibleIndividualsCorporationsDeceasedEstates : Nat
  sCorporationShareholderStatementCounts : List Nat
  otherIneligibleOwners : Nat
  electedOnTimelyCompleteReturn : Bool
  allPartnerAndRelevantShareholderDetailsDisclosed : Bool
  noticeToEachPartnerAsRequired : Bool
  deriving Repr,ToJson,FromJson
def statements (r : Roll) :=
  r.eligibleIndividualsCorporationsDeceasedEstates+r.otherIneligibleOwners+
    r.sCorporationShareholderStatementCounts.length+r.sCorporationShareholderStatementCounts.sum
def optOut (r : Roll) :=
  r.electedOnTimelyCompleteReturn && r.allPartnerAndRelevantShareholderDetailsDisclosed &&
  r.noticeToEachPartnerAsRequired && r.otherIneligibleOwners==0 && statements r≤100
theorem counts_owners (r : Roll) (tooMany : 100 < statements r) : optOut r = false := by
  simp [optOut,Nat.not_le.mpr tooMany]
def election : Article "US:6221" := ⟨onFacts (fun r => (statements r,optOut r))⟩
def partnersInconsistent : Article "US:6222" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (inconsistentOrNotFiled,filedStatement,provedConformsToCopy,elected) := q
    inconsistentOrNotFiled && !(filedStatement || (provedConformsToCopy && elected)))⟩
def designated : Article "US:6223" :=
  ⟨onFacts (fun hasValidUSRepresentative : Bool =>
     (if hasValidUSRepresentative then "Sole representative" else "Secretary may designate",
      "Partnership and all partners bound."))⟩
def proceeds (x : Date × Date) := Remedy.laterDate x.1 x.2
def requestLast (filed due : Date) := months (proceeds (filed,due)) 36
def request : Article "US:6227" :=
  ⟨direct (fun q : Date × Date × Bool => !q.2.2)
    (fun (filed,unextendedDue,_afterAdministrativeNotice) => requestLast filed unextendedDue)⟩
structure ProcedureDates where
  filed : Option Date
  due : Date
  falseFraudulentIntent : Bool
  latestAAR : Option Date
  proposedMailed : Option Date
  completedModification : Option Date
  agreedExtensionDays : Nat
  omitted6501e1AOrC : Bool
  extensionThrough : Option Date
def ordinaryEnd (x : ProcedureDates) (actual : Date) :=
  let base := extend (Remedy.laterDate x.due actual) x.latestAAR
  let limit := months base (if x.omitted6501e1AOrC then 72 else 36)
  let proposed := extend limit (x.proposedMailed.map (days (330+x.agreedExtensionDays)))
  let modified := extend proposed (x.completedModification.map (days (270+x.agreedExtensionDays)))
  extend modified x.extensionThrough
def endDate (x : ProcedureDates) : Remedy.Expiry :=
  if x.falseFraudulentIntent then .noGeneralLimit
  else match x.filed with
  | none => .noGeneralLimit
  | some actual => .finite (ordinaryEnd x actual)
def adjustmentDeadline : Article "US:6235" := ⟨onFacts endDate⟩
def initialToFinal : Article "US:6231" :=
  ⟨direct (fun q : Date × Bool => !q.2) (fun (proposed,_waived) => days 270 proposed)⟩
def pause : Article "US:6241" :=
  ⟨direct (fun q : Bool × Date => q.1)
    (fun (_title11Preclusion,prohibitionEnds) => (days 60 prohibitionEnds,months prohibitionEnds 6))⟩
def hold : Article "US:6232" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool =>
    let (finalMailed,asOfDate,suitPending,exceptionApplies) := q
    !exceptionApplies && (asOfDate.stamp≤(days 90 finalMailed).stamp || suitPending))⟩
def hearingDeposit : Article "US:6234" :=
  ⟨onFacts (fun q : Date × Bool × Nat × Nat =>
    let (finalMailed,taxCourt,depositRequiredOtherwise,alreadyDeposited) := q
    (days 90 finalMailed, taxCourt || alreadyDeposited≥depositRequiredOtherwise))⟩
def defaultInterest : Article "US:6233" :=
  ⟨onFacts (fun q : Date × Date × Date =>
    let (reviewedDue,adjustmentDue,paid) := q
    (days 1 reviewedDue,if paid.stamp<adjustmentDue.stamp then paid else adjustmentDue))⟩
end TaxLaw.Disputes
