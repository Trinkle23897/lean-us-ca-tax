import TaxLaw.PropertySecurity
import TaxLaw.FranchiseOverpaymentInterest
import TaxLaw.JudgmentsSecuringTaxes

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FranchiseDischarge where
  assessment : LienSubordination
  onTaxpayerProperty : Bool
  sufficientForTaxes : Bool
  safeForTaxes : Bool
  lienUnder : String
  releaseRecordedUnder : Option String
  releaseCostCents : Nat
  deriving Repr,ToJson,FromJson
def ordinaryDischargePower (src : String) (x : FranchiseDischarge) :=
  let q := x.assessment
  if src == "11496" then canSubordinate src q
  else q.coveredLien && (x.safeForTaxes ||
     (x.sufficientForTaxes && q.alternativeLien && q.otherProperty && x.onTaxpayerProperty))
def agencySecurityRows (src : String) (x : FranchiseDischarge) : Plan Effect :=
  let q := x.assessment
  let grant := (src == "11496" || src == "19206") && ordinaryDischargePower src x
  let cost := src == "19209" && x.releaseRecordedUnder.any ["19206","19207"].contains
  ⟨src,[[
     clause grant False (.instruction (if src == "11496" then "Board may release any or all property or subordinate to other liens and encumbrances."
                            else "FTB may release any or all property or subordinate to other liens.")),
     clause (src == "19207" && ["19203","19204"].contains x.lienUnder && unenforceableLien src q) False
       (.instruction "FTB may release this legally unenforceable lien."),
     clause (src == "19208" && q.boardCertificateOfRelease) False (.instruction "FTB certificate conclusively establishes release as stated."),
     clause (src == "19208" && q.boardCertificateOfSubordination) False (.instruction "FTB certificate conclusively establishes subordination as stated."),
     clause cost False (.instruction "Release recording cost is the taxpayer's obligation collectible by authorized tax collection methods."),
     clause cost False (.cents x.releaseCostCents)]]⟩

structure OwnerSecurityReview where
  requested : Date
  securedUnder : String
  security : DueProcess.OwnerRequest
  unsatisfiedCents : Nat
  otherSourceAvailableCents : Nat
  lowerFTBValuation : Option Nat
  releaseIssued : Option Date
  reviewRequested : Option Date
  reviewedValue : Option Nat
  today : Date
  facilitatesCollection : Bool
  bestForPayerAndState : Bool
  account : AccountType
  depositReceived : Option Date
  depositRefunded : Option Date
  deriving Repr,ToJson,FromJson
def securityActOperative (q : OwnerSecurityReview) :=
  q.requested.valid && q.requested.stamp ≥ 19991010
def ownerRelease (q : OwnerSecurityReview) :=
  securityActOperative q && q.securedUnder == "19221" && DueProcess.mustDischarge q.security
def reliefByAgencyValue (q : OwnerSecurityReview) :=
  let original := q.security.furnished
  let left := if q.otherSourceAvailableCents > 0 then q.unsatisfiedCents-q.otherSourceAvailableCents else original
  DueProcess.agencyReduction original left (q.lowerFTBValuation.getD original)
def ownerNoticeTerm (q : OwnerSecurityReview) : Option Date := do
  let d ← q.releaseIssued
  guard (ownerRelease q && d.valid && q.requested.stamp ≤ d.stamp)
  return California.Statute.plusDays (DueProcess.reviewDays false) d
def ownerAppealTimely (q : OwnerSecurityReview) :=
  (ownerNoticeTerm q).any fun last => q.reviewRequested.any fun filed =>
     filed.valid && filed.stamp ≤ last.stamp && q.releaseIssued.any (fun first => first.stamp ≤ filed.stamp)
def opinionExcess (q : OwnerSecurityReview) :=
  let remaining := q.security.furnished-reliefByAgencyValue q
  if ownerAppealTimely q then remaining - q.reviewedValue.getD remaining else 0
def compulsoryDischargeRows (src : String) (q : OwnerSecurityReview) : Plan Effect :=
  let operative := securityActOperative q
  let required := ownerRelease q
  let deposit := q.security.substitute == .deposit
  let last := ownerNoticeTerm q
  let timely := ownerAppealTimely q
  let final := last.any (fun day => q.today.valid && day.stamp < q.today.stamp) &&
     q.reviewRequested.all Date.valid && !timely
  let reduction := reliefByAgencyValue q
  let remaining := q.security.furnished - reduction
  let collect := min remaining (q.unsatisfiedCents-q.otherSourceAvailableCents)
  let reviewExcess := opinionExcess q
  let interest := q.depositReceived.bind fun received =>
     q.depositRefunded.bind fun paid => adjustedRefundInterest q.account reviewExcess received paid
  let reduceBy (amount : Nat) := [
    clause (required && amount > 0) False (Effect.instruction
      (if deposit then "Refund this excess deposit with §19521 overpayment interest."
       else "Release the bond to this extent.")),
    clause (required && amount > 0) False (.cents amount)]
  ⟨src,[
     directRow required "FTB shall release the nondebtor owner's property from the §19221 lien.",
     directRow (required && deposit) "Deposited the amount of the state's assessed interest.",
     directRow (required && !deposit) "Furnished an acceptable bond for that amount.",
     reduceBy reduction,
     directRow (required && q.otherSourceAvailableCents > 0) "FTB finds another source of payment available.",
     directRow (required && q.lowerFTBValuation.any (· < q.security.agencyValue)) "FTB finds lower value of its interest.",
     [clause final False (.instruction "Apply and refund within 60 days after expiration of the review period."),
      clause final False (.deadline (California.Statute.plusDays 60 (last.getD q.requested)))],
     [clause final False (.instruction "Apply deposit or collect on the bond to satisfy the remaining liability."),
      clause final False (.cents collect)],
     [clause (final && deposit) False (.instruction "Return unused deposit with §19521 overpayment interest."),
      clause (final && deposit) False (.cents (remaining-collect))],
     [clause last.isSome False (.instruction "Owner's exclusive valuation challenge is review by FTB within 60 days of release."),
      clause last.isSome False (.deadline (last.getD q.requested)),
      clause timely False (.instruction "Timely administrative valuation challenge.")],
     [clause (operative && q.facilitatesCollection) False (.instruction "Preserve release authority to facilitate collection."),
      clause (operative && q.bestForPayerAndState) False (.instruction "FTB may take associated action it deems appropriate.")],
     [clause operative False (.instruction "Advocate must establish independent departmental review exempt from Government Code §11400 ff."),
      clause (timely && deposit && reviewExcess > 0) False (.instruction "Pay interest from receipt to refund on the further refund resulting from review."),
      clause (timely && deposit && reviewExcess > 0 && interest.isSome) False (.cents (interest.getD 0)),
      clause (timely && deposit && reviewExcess > 0 && interest.isNone) False (.review "Check deposit, refund and published rates.")] ++
       reduceBy reviewExcess,
     directRow operative "Operative upon the adding act's effective date."]⟩
def depositedSecurity : OwnerSecurityReview :=
  ⟨⟨2025,5,20⟩,"19221",⟨true,false,.deposit,9000,9000⟩,9000,2000,none,
    some ⟨2025,6,1⟩,some ⟨2025,7,31⟩,some 6000,⟨2025,8,2⟩,false,false,.personal,
    some ⟨2025,5,19⟩,none⟩
theorem owner_security_not_returned_twice :
    ownerAppealTimely depositedSecurity ∧
    ownerAppealTimely {depositedSecurity with reviewRequested := some ⟨2025,8,1⟩} = false ∧
    reliefByAgencyValue depositedSecurity = 2000 ∧ opinionExcess depositedSecurity = 1000 := by decide +kernel
end TaxLaw.StateProcedureLaw
