import TaxLaw.BeverageLiability
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
inductive EndUse where
  | food | flavorOrExtract | pharmaceutical | perfume | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure Drawback where
  paidOrDeterminedUsCentsPerProofGallon : Nat
  proofGallons : Nat
  usedFor : EndUse
  unfitForBeverage : Bool
  periodEndQuarter : Date
  filed : Date
  validMonthlyElection : Bool
  failuresWithoutReasonableCause : Nat
  requirementsSatisfiedOrTreasurySatisfiedOfActualUse : Bool
  stateTaxPaidBySellerCents : Nat
  buyerHoldsSpecifiedFederalPermitAndNumber : Bool
  independentTimelinessPermitsAndSellerClaimValidityVerified : Bool
  deriving Repr,ToJson,FromJson
def refundable (x : Drawback) :=
 x.paidOrDeterminedUsCentsPerProofGallon>0 && x.usedFor != EndUse.other && x.unfitForBeverage
def lastMonth (month : Nat) := if month==6 || month==9 then 30 else 31
def quarterDue (d : Date) :=
 let m := months d 6
 {m with day := lastMonth m.month}
def federalCredit (x : Drawback) :=
 if refundable x && x.filed.stamp≤(quarterDue x.periodEndQuarter).stamp then
    x.proofGallons*(x.paidOrDeterminedUsCentsPerProofGallon-100)
 else 0
def technicalPenalty (x : Drawback) :=
 min (federalCredit x) (x.failuresWithoutReasonableCause*100000)
theorem penalty_capped (x : Drawback) :
 technicalPenalty x ≤ federalCredit x := Nat.min_le_left _ _
def localCredit (x : Drawback) :=
 if x.usedFor==.food && x.buyerHoldsSpecifiedFederalPermitAndNumber then x.stateTaxPaidBySellerCents else 0
structure TwoClaims where
  paymentMonths : Nat
  nominalFilingEnd : Date
  userDrawbackCents : Nat
  userFailureChargeCents : Nat
  caCreditToStateTaxpayerCents : Nat
  deriving Repr,DecidableEq,ToJson
def bothClaims (x : Drawback) : Except String TwoClaims :=
 let d := x.periodEndQuarter
 if !x.independentTimelinessPermitsAndSellerClaimValidityVerified ||
    !x.requirementsSatisfiedOrTreasurySatisfiedOfActualUse || !d.valid2025 || !x.filed.valid ||
    d.month%3 != 0 || lastMonth d.month != d.day || x.filed.stamp<d.stamp ||
    (x.failuresWithoutReasonableCause>0 && federalCredit x==0) then
    .error "Confirm listed end use, tax paid, statutory filing terms, eligible procedural failures and separate seller credit."
 else .ok ⟨if x.validMonthlyElection then 1 else 3,quarterDue d,federalCredit x,technicalPenalty x,localCredit x⟩
def soldTo (useType : EndUse) (failures : Nat) : Drawback :=
 ⟨1350,100,useType,true,⟨2025,6,30⟩,⟨2025,12,31⟩,false,failures,true,33000,true,true⟩
def receiptRecords (quantitySupplierDate allInvoices : Bool) := quantitySupplierDate || allInvoices
def inspection (reason : String) := direct (fun p : Bool × Bool => p.1 && p.2)
  (fun (_regulatedPerson,_authorityCondition) => reason)
def notice : Article "US:5101" :=
  ⟨inspection "If required, give written notice before removal."⟩
def deemedMaker : Article "US:5102" :=
  ⟨onFacts (fun q : Bool × Bool => let (coveredStill,coveredCondenser) := q; coveredStill || coveredCondenser)⟩
def eligible : Article "US:5111" :=
  ⟨onFacts refundable⟩
def claimant : Article "US:5112" :=
  ⟨Construction.binds "Annual claimant registration, records substantiating use, and specified compliance."⟩
def verifyClaim : Article "US:5113" :=
  ⟨Construction.binds "Secretary may examine relevant records, require attendance and testimony."⟩
def rateAndPenalty : Article "US:5114" :=
  ⟨onFacts bothClaims⟩
def wholesaleRecords : Article "US:5121" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool =>
   let (sameCustomerAtOneTimeGallons,wholesaleSpiritSalesToDealers,properReceipts,allInvoices) := q
   (decide (sameCustomerAtOneTimeGallons≥20),wholesaleSpiritSalesToDealers,receiptRecords properReceipts allInvoices))⟩
def retailRecords : Article "US:5122" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
   let (properReceiptBooks,allInvoices,additionalReportsRequired) := q
   (receiptRecords properReceiptBooks allInvoices,additionalReportsRequired))⟩
def businessHours : Article "US:5123" :=
  ⟨inspection "Preserve dealer records. Secretary may inspect business and storage during business hours."⟩
def registerDealer : Article "US:5124" :=
  ⟨direct (fun q : Bool × Bool => q.1)
   (fun (_subject5121Or5122,isFirm) => ("Identify name, residence, trade and place. Constituent names and residences if firm.",isFirm))⟩
def industrialPackage : Article "US:5131" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1 && 1000<q.2.2 && q.2.2≤5000)
    (fun (_industrialDealer,_paidOrDetermined,_milliGallons) => "Authorization discretionary under regulations.")⟩
def supplier : Article "US:5132" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
   let (qualifiedWholesaleSeller,limitedRetailBuyer,liquorRetailSeller,exceptionByRegulation) := q
   qualifiedWholesaleSeller || (limitedRetailBuyer && liquorRetailSeller) || exceptionByRegulation)⟩
end TaxLaw.DrinkTaxes
