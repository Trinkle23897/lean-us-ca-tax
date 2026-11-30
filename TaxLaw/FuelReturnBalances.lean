import TaxLaw.CaliforniaTransportReports
import TaxLaw.FuelClassification

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure GovernmentFuel where
  stateOfCalifornia : Bool
  subdivision : Bool
  onlyAnExemptBusOperator : Bool
  boughtAllTaxPaidFromSupplierOrRetailer : Bool
  solelyCaliforniaDieselHighwayUse : Bool
  filing : PeriodicFiling
  dieselTaxPaidToRetailVendorCents : Nat
  grossPeriodLiabilityCents : Nat
  deriving Repr, ToJson, FromJson
def publicDieselBuyer (q : GovernmentFuel) :=
  FuelSale.govQualifies q.stateOfCalifornia q.subdivision q.onlyAnExemptBusOperator
def publicDieselReporting (q : GovernmentFuel) :=
  FuelSale.govNeedsLicenseAndReturn (publicDieselBuyer q)
    q.boughtAllTaxPaidFromSupplierOrRetailer q.solelyCaliforniaDieselHighwayUse
def governmentFuelRows (src : String) (q : GovernmentFuel) : Plan Effect :=
  let subject := publicDieselBuyer q
  let active := publicDieselReporting q
  let credit := q.dieselTaxPaidToRetailVendorCents
  ⟨src,if src == "60043" then [
    directRow subject "This buyer is a government entity.",
    directRow (subject && !active) "Sections 60146 and 60205.5 do not apply.",
    directRow (subject && q.boughtAllTaxPaidFromSupplierOrRetailer) "Purchased the fuel tax-paid from suppliers or vendors.",
    directRow (subject && q.solelyCaliforniaDieselHighwayUse) "Use is exclusively for California diesel-powered highway operation."]
    else [
      filingDuty active false q.filing ++
        [clause active False (.instruction "Report dyed and undyed highway-use gallons and required details. Remit unpaid tax to the board."),
         clause active False (.cents (q.grossPeriodLiabilityCents-credit))],
      [clause active False (.instruction "Allow credit for this entity's diesel tax paid to its retail vendor."),
       clause active False (.cents credit)]]⟩
def governmentFuelExample : GovernmentFuel := ⟨false,true,false,false,true,filingExample,7500,10000⟩
theorem government_license_return_exception :
    publicDieselReporting governmentFuelExample ∧
    !publicDieselBuyer {governmentFuelExample with onlyAnExemptBusOperator := true} ∧
    !publicDieselReporting {governmentFuelExample with boughtAllTaxPaidFromSupplierOrRetailer := true} := by decide +kernel

def applyFuelPaymentRows (src : String) (q : Nat × ExciseSecurity.Amounts) : Plan Effect :=
  let result := ExciseAssessment.applyPayment q.1 q.2
  let part := fun (label : String) (n : Nat) => directRow true label ++ [clause True False (.cents n)]
  ⟨src,[part "Payment on delinquent motor fuel tax. Amount remaining unapplied after these steps." result.2.2.2,
      part "First pay interest." result.1,part "Then penalties." result.2.1,
      part "Credit remaining payment against tax." result.2.2.1]⟩
theorem fuel_payment_conserved (p : Nat) (a : ExciseSecurity.Amounts) :
    let v := ExciseAssessment.applyPayment p a
    v.1+v.2.1+v.2.2.1+v.2.2.2 = p := ExciseAssessment.residual p a

structure DieselBadDebt where
  supplierDieselSales : Bool
  worthless : Bool
  incomeTaxChargedOff : Bool
  attributableTaxCents : Nat
  previouslyPaidCents : Nat
  attributableTaxRecoveredCents : Nat
  recoveredSales : Bool
  daysDelinquent : Nat
  customerFailedToPay : Bool
  creditAllowedCents : Nat
  claimedCreditPeriodEnd : Option Date
  taxRefundPaidOn : Option Date
  noticeGiven : Option Date
  deriving Repr, ToJson, FromJson
def badDieselClaim (q : DieselBadDebt) := q.supplierDieselSales && q.worthless && q.incomeTaxChargedOff
def badDieselCeiling (q : DieselBadDebt) :=
  if badDieselClaim q then min q.previouslyPaidCents q.attributableTaxCents else 0
def creditNoticeWindows (q : DieselBadDebt) : List (Date × Date) :=
  ((q.claimedCreditPeriodEnd.filter Date.valid).map (fun d =>
    (d,Procedure.months (Procedure.monthEndAfter d 1) 36))).toList ++
    ((q.taxRefundPaidOn.filter Date.valid).map (fun d => (d,Procedure.months d 36))).toList
def badDieselNoticeTimely (q : DieselBadDebt) :=
  q.noticeGiven.any fun d => d.valid && (creditNoticeWindows q).any (fun w =>
    w.1.stamp ≤ d.stamp && d.stamp ≤ w.2.stamp)
def supplierDebtRows (src : String) (q : DieselBadDebt) : Plan Effect :=
  let bad := badDieselClaim q
  let buyer := q.supplierDieselSales && q.customerFailedToPay && q.creditAllowedCents > 0
  let recovered := bad && q.recoveredSales
  let windows := creditNoticeWindows q
  ⟨src,[
    directRow bad "Relieve unpaid tax on the written-off diesel sale. Credit previously paid tax under board rules." ++
    [clause bad False (.cents (badDieselCeiling q)),
     clause recovered False (.instruction "Include recovered gallons and pay their tax with the first return filed after collection."),
     clause recovered False (.cents q.attributableTaxRecoveredCents),
     clause (q.supplierDieselSales && q.daysDelinquent ≥ 90) False (.instruction "The board may require periodic reports on this delinquent account.")],
    directRow buyer "Tax, applicable penalties and interest are immediately due from the defaulting customer as an unlicensed supplier. Give section 60361 notice within three years." ++
      [clause (buyer && (windows.isEmpty || q.creditAllowedCents > badDieselCeiling q)) False
         (.review "Verify the allowed credit and applicable credit period or refund date."),
       clause (buyer && badDieselNoticeTimely q) False (.instruction "The notice is within the applicable outer limit."),
       clause (buyer && q.noticeGiven.isSome && !windows.isEmpty && !badDieselNoticeTimely q) False
         (.review "The notice does not meet the stated time limit.")] ++
       windows.map (fun w => clause buyer False (.deadline w.2))]⟩
def dieselDebtCase : DieselBadDebt :=
  ⟨true,true,true,50000,50000,0,false,91,true,50000,some ⟨2022,2,28⟩,none,some ⟨2025,3,31⟩⟩
theorem bad_diesel_credit_clock :
    badDieselNoticeTimely dieselDebtCase ∧
    !badDieselNoticeTimely {dieselDebtCase with noticeGiven := some ⟨2025,4,1⟩} ∧
    !badDieselNoticeTimely {dieselDebtCase with claimedCreditPeriodEnd := none, taxRefundPaidOn := some ⟨2025,4,1⟩} ∧
    badDieselCeiling {dieselDebtCase with previouslyPaidCents := 10000} = 10000 ∧
    badDieselCeiling {dieselDebtCase with incomeTaxChargedOff := false} = 0 := by decide +kernel

structure TobaccoPayment where
  cigaretteDistribution : Option Date
  saleOnCarrier30104 : Option Date
  cigaretteTaxPaidByStampOrMeter : Bool
  tobaccoProductDistributor : Bool
  periodEnd : Date
  articles2and3Cents : Nat
  electronicPrescribedForm : Bool
  authenticated : Bool
  deriving Repr, ToJson, FromJson
def tobaccoDue (d : Date) := {Procedure.months d 1 with day := 25}
def cigarettePaymentDue (q : TobaccoPayment) : Option Date := do
  guard (!q.cigaretteTaxPaidByStampOrMeter)
  let date ← q.saleOnCarrier30104 <|> q.cigaretteDistribution
  guard date.valid
  return tobaccoDue date
def tobaccoPaymentRows (src : String) (q : TobaccoPayment) : Plan Effect :=
  let cigarette := cigarettePaymentDue q
  let tobacco := q.tobaccoProductDistributor
  ⟨src,[
    [clause cigarette.isSome False (.instruction "Cigarette tax due monthly, keyed to distribution or taxable sale on a common carrier."),
     clause cigarette.isSome False (.deadline (cigarette.getD q.periodEnd))],
    [clause tobacco False (.instruction "Report tobacco distributions, wholesale cost and other required information electronically. Remit the period tax."),
     clause tobacco q.electronicPrescribedForm (.review "File in the prescribed electronic form."),
     clause (tobacco && q.periodEnd.valid) False (.deadline (tobaccoDue q.periodEnd)),
     clause tobacco False (.cents q.articles2and3Cents)],
    directRow tobacco "The department may require returns for longer periods.",
    directRow (tobacco && !q.authenticated) "Authenticate the return by the prescribed method."]⟩
def tobaccoPaymentCase : TobaccoPayment :=
  ⟨some ⟨2025,11,20⟩,some ⟨2025,12,12⟩,false,true,⟨2025,12,31⟩,55500,true,true⟩
theorem common_carrier_sale_month :
    cigarettePaymentDue tobaccoPaymentCase = some ⟨2026,1,25⟩ ∧
    cigarettePaymentDue {tobaccoPaymentCase with cigaretteTaxPaidByStampOrMeter := true} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
