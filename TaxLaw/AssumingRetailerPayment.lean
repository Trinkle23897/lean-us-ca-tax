import TaxLaw.DirectUseTaxPermits
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

-- One row per locality or district on the §7051.1(e) return schedule.
-- Compare each recipient's required and actual allocation. Counting
-- shortfalls once avoids duplicating a transfer to the wrong locality.
structure LocalScheduleRow where
  allocatedIfPaidByRetailerCents : Nat
  actualCents : Nat
  shortageDueToNegligenceOrIntentionalDisregard : Bool
  deriving Repr, ToJson, FromJson
structure RetailerDirectPay where
  validSellerPermit : Bool
  agreesToReportAndPay : Bool
  facilitatesCollection : Bool
  convenientBoard : Bool
  convenientHolder : Bool
  convenientRetailers : Bool
  noTotalLoss : Bool
  noCashFlowLoss : Bool
  proposedAccelerationDays : Nat
  permitIssued : Bool
  gaveCertificateToPayRetailerLiability : Bool
  retailerLiabilityCents : Nat
  paidTimelyCents : Nat
  schedule : List LocalScheduleRow
  deriving Repr, ToJson, FromJson
def mutuallyConvenient (q : RetailerDirectPay) :=
  q.convenientBoard && q.convenientHolder && q.convenientRetailers
def qualifiesToAssumeTax (q : RetailerDirectPay) :=
  q.validSellerPermit && q.agreesToReportAndPay && q.facilitatesCollection &&
    mutuallyConvenient q && q.noTotalLoss && q.noCashFlowLoss
def culpableMisallocation (q : RetailerDirectPay) :=
  (q.schedule.map (fun r => if r.shortageDueToNegligenceOrIntentionalDisregard
     then r.allocatedIfPaidByRetailerCents-r.actualCents else 0)).sum
def directSalesRows (key : String) (q : RetailerDirectPay) : Plan Effect :=
  ⟨key,[
    directRow (qualifiesToAssumeTax q)
      "May authorize a permit for purchases without the retailer remitting tax or the buyer reimbursing the retailer.",
    directRow q.agreesToReportAndPay "Purchaser agrees to report and remit retailer liability directly.",
    directRow q.facilitatesCollection "Board finds collection facilitated.",
    directRow (mutuallyConvenient q) "Board finds mutual convenience of the agency, holder and retailers.",
    [clause (q.noTotalLoss && q.noCashFlowLoss) False (.instruction "Board finds no total or cash-flow loss."),
     clause ((q.permitIssued || qualifiesToAssumeTax q) && q.proposedAccelerationDays > 0)
       (q.proposedAccelerationDays > 10)
       (.days q.proposedAccelerationDays)],
    directRow q.permitIssued "With each return allocate all applicable local and district taxes on a schedule as if paid by the retailers."]⟩
def retailerSubstituteRows (key : String) (q : RetailerDirectPay) : Plan Effect :=
  let late := q.permitIssued && q.gaveCertificateToPayRetailerLiability &&
     q.paidTimelyCents < q.retailerLiabilityCents
  let missing := culpableMisallocation q
  ⟨key,[
    [clause late False (.cents (q.retailerLiabilityCents-q.paidTimelyCents)),
     clause late False (.instruction "The holder additionally incurs retailer penalties on untimely payment.")],
    [clause (q.permitIssued && missing > 0) False (.cents (Merchants.nearest missing 10))]]⟩
structure MixedGrocer where
  retailGrocer : Bool
  sellsTaxableItems : Bool
  sellsExemptFood : Bool
  reportsUnderRules : Bool
  deriving Repr, ToJson, FromJson
def groceryMethodRows (key : String) (q : MixedGrocer) : Plan Effect :=
  ⟨key,[[clause (q.retailGrocer && q.sellsTaxableItems && q.sellsExemptFood) False
      (.instruction "Board shall prescribe one or more reporting methods as simple as the law permits."),
    clause (q.retailGrocer && q.reportsUnderRules) False
      (.instruction "Apply the reporting rules equally to grocers using them.")]]⟩
def substituteSalesExample : RetailerDirectPay :=
  ⟨true,true,true,true,true,true,true,true,10,true,true,100000,70000,
    [⟨6000,1500,true⟩,⟨0,4500,true⟩,⟨600,500,false⟩]⟩
theorem substitution_and_allocation_penalty :
    qualifiesToAssumeTax substituteSalesExample ∧
    claimAt (decidePlan (directSalesRows "7051.1"
      {substituteSalesExample with proposedAccelerationDays := 11})) 4 1 = some .excepted ∧
    claimAt (decidePlan (retailerSubstituteRows "7051.2" substituteSalesExample)) 1 0 =
      some (.enacted (.cents 450)) := by decide +kernel
end TaxLaw.StateProcedureLaw
