import TaxLaw.ChoosingBadDebts
namespace TaxLaw.DamageLaw
open Lean
open California
-- One fully appraised, nonbusiness home. Personal-use realty is
-- one unit on Form 4684. Land and improvements are separate on
-- the county roll. Dollar loss and cash payments are distinct.
structure DisasterHouse where
 county : Parcel.BothStages
 incomeBefore : Personal.Input
 unrelatedPaid : SALT.Ledger
 receiptsOnFiscalBill : List Parcel.Remitted
 adjustedFederalBasis : Nat
 adjustedStateBasis : Nat
 fullSettledCompensation : Nat
 federalAttribution : Casualty.FederalFinding
 federallyDesignatedArea : Bool
 localGovernorEmergency : Bool
 federalUnextendedDue : Date
 completePrecedingFederalReturn : Option Date
 stateExtendedDue : Date
 completePrecedingStateReturn : Option Date
 verifiedNoCompetingReliefOrInconsistentFiling : Bool
 deriving Repr,FromJson,ToJson
def dayOf (x : DisasterHouse) := x.county.filing.claim.damage.day
def propertyLoss (x : DisasterHouse) : Casualty.UnitLoss :=
 ⟨x.adjustedFederalBasis,x.adjustedStateBasis,Calamity.actual x.county.filing.components,
  x.fullSettledCompensation,0,false⟩
def netDecline (ca : Bool) (x : DisasterHouse) := Casualty.measured ca (propertyLoss x)
def previousUS (x : DisasterHouse) : FederalElection :=
 let u:=netDecline false x
 ⟨x.federalAttribution != .notFederal && x.federallyDesignatedArea,x.federalUnextendedDue,
   x.completePrecedingFederalReturn,false,none,none,none,u,u⟩
def previousState (x : DisasterHouse) : StateLoss :=
 let n:=netDecline true x
 let c:Disaster.CAElection :=
   ⟨2025,x.localGovernorEmergency,n,x.completePrecedingStateReturn.map Date.stamp,x.stateExtendedDue.stamp,false⟩
 ⟨c,2025,n,max x.stateExtendedDue.stamp (c.validElectionReturnOrAmendmentDay.getD 0),"17276.24"⟩
def fireEvent (x : DisasterHouse) (us : Timing) (ca : Local) : Casualty.Loss :=
 ⟨1,dayOf x,x.federalAttribution,x.federallyDesignatedArea,x.localGovernorEmergency,
    us.priorYearAndMost.isSome,ca.priorYearAndCeiling.isSome,[propertyLoss x]⟩
def wholeHome (x : DisasterHouse) (t : Casualty.Loss) : Personal.Input :=
 {x.incomeBefore with
   localTaxes?:=some (Parcel.addProperty x.receiptsOnFiscalBill x.unrelatedPaid),
   casualties?:=some ⟨false,false,0,[t]⟩}
def appraisedHouse (x : DisasterHouse) (b : Parcel.ChangedBill) :=
 let c:=x.county
 let paid:=(x.receiptsOnFiscalBill.map Parcel.ordinaryPaid).sum
 let y:=dayOf x
 x.verifiedNoCompetingReliefOrInconsistentFiling && y.valid2025 && x.localGovernorEmergency &&
 c.actualEligibleParcelClaimantAndCountyThisDisaster &&
 x.incomeBefore.casualties?.isNone && x.incomeBefore.localTaxes?.isNone &&
 x.federalUnextendedDue.year==2026 && x.stateExtendedDue.year==2026 && x.stateExtendedDue.valid &&
 [x.completePrecedingFederalReturn,x.completePrecedingStateReturn].all
   (·.all (fun d=>d.valid && y.stamp≤d.stamp && d.year≤2026)) &&
 x.receiptsOnFiscalBill.all (fun r=>r.paidToCollector.valid &&
    r.paidToCollector.stamp≥(if y.month<7 then 20240701 else 20250701) &&
    r.deductibleMaintenanceInterestCents+r.nondeductibleChargesCents==0) &&
 (b.reassessment.revised.any (fun q=>q.refundCents==0 && c.filing.paidCents≤paid && paid≤q.liabilityCents))
structure RecoveryReturn where
 county : Parcel.ChangedBill
 realPaidForIncomeTaxes : Nat
 earlierFederal : Timing
 earlierState : Local
 casualty : Casualty.Both
 owner : Personal.Output
 deriving Repr,ToJson
def yearOfHome (t : Casualty.Loss) (owner : Personal.Output) : YearNet :=
 ⟨[t],0,owner.federal.line.agi.toNat⟩
def claimOnHome (t : Casualty.Loss) (owner : Personal.Output) : Casualty.Both :=
 ⟨thisUnit false (yearOfHome t owner),thisUnit true (yearOfHome t owner)⟩
-- No disputed filing. The confirmation includes all 2025 cash
-- disbursements, timely insurance and no different AMT basis.
def damagedResidence (x : DisasterHouse) : Except String RecoveryReturn := do
 let b←Parcel.reassessAndPostpone x.county
 if !(appraisedHouse x b && readFiling x.county.filing==some b.reassessment &&
     b.payment==postponePay (Parcel.parcelFor x.county,Parcel.requestFor x.county)) then
   throw "Need a §170-appraised personal parcel in a Governor emergency, consistent dates, no other orders, accurate basis, settled compensation, unique net receipts and a complete, separate SALT ledger."
 let some us:=transferLoss (previousUS x) | throw "Review federal election dates"
 let ca:=electedLocally false (previousState x)
 let t:=fireEvent x us ca
 let o←Personal.calculate (wholeHome x t)
 let k:=claimOnHome t o
 let paid:=Parcel.paidDollars x.receiptsOnFiscalBill
 if !(o.events.casualties?==some k && o.events.localTaxes?==some (SALT.split (Parcel.addProperty x.receiptsOnFiscalBill x.unrelatedPaid))) then
    throw "Check Form 4684 AGI and taxes actually paid"
 return ⟨b,paid,us,ca,k,o⟩
end TaxLaw.DamageLaw
