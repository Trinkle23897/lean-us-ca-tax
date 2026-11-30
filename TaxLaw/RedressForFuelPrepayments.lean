import TaxLaw.PrepaymentOfRetailFuel
import TaxLaw.MonthlyExciseBalances

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FuelRecordDemand where
  person : RetailFuelEvent
  listNecessaryForEfficientAdministration : Bool
  orderedListMissing : Bool
  requiredAdditionalReportsMissing : Bool
  deriving Repr, ToJson, FromJson
def mustReportFuel (x : RetailFuelEvent) :=
  coveredLiquid x && ReturnsAndCollectionLaw.fuelDealer (prepaidDealer x)
def prepaymentReportRows (src : String) (x : FuelRecordDemand) : Plan FuelEffect :=
  let subject := mustReportFuel x.person
  let list := subject && x.listNecessaryForEfficientAdministration
  ⟨src,[fuelTerm list "Board may require purchaser list.",
    fuelTerm subject "Board may require further sales reports in any required form.",
    fuelTerm ((list && x.orderedListMissing) || (subject && x.requiredAdditionalReportsMissing))
      "Noncompliance is a misdemeanor punishable under §7153."]⟩
structure UnremittedFuel where
  person : RetailFuelEvent
  amountDue6480_1And3 : Nat
  timelyRemittance : Nat
  due : Date
  paid : Date
  knowinglyOrIntentionally : Bool
  observations : Observations
  deriving Repr, ToJson, FromJson
def lateFuelRows (src : String) (x : UnremittedFuel) : Plan FuelEffect :=
  let valid := x.due.valid && x.paid.valid
  let short := x.amountDue6480_1And3 - x.timelyRemittance
  let late := mustReportFuel x.person && valid && x.due.stamp < x.paid.stamp && short > 0
  let interest := chargeByCycle true true (ElectronicExcise.monthEnd x.due == x.due) short x.observations none x.due x.paid
  ⟨src,[fuelTerm (late && !x.knowinglyOrIntentionally) "Ordinary 10 percent charge." ++
      [clause (late && !x.knowinglyOrIntentionally) False (.microDollars (1000*short))] ++
      fuelTerm late "Monthly or fractional-month §6591.5 simple interest." ++
      prepayCents (late && interest.isSome) (interest.getD 0) ++
      [clause (!valid || (late && interest.isNone)) False (.review "Check dates, rates and periods.")],
    fuelTerm (late && x.knowinglyOrIntentionally) "Apply 25 percent penalty." ++
      [clause (late && x.knowinglyOrIntentionally) False (.microDollars (2500*short))]]⟩

inductive LossBeforeSale where
  | fire | flood | theft | leakage | evaporation | shrinkage | spillage | accident | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive FuelReturnGround where
  | exported (forResaleOutside : Bool)
  | soldExempt (underSection : Nat)
  | lost (how : LossBeforeSale) (priorToAnyRetail : Bool)
  | rack (supplierFromApprovedTerminal : Bool) (sameSupplierProvenDuplicatedCents : Nat)
  | worthless (mustFileIncomeReturn incomeChargedOff chargedOffGAAP : Bool) (gross priorPayments subsequentlyCollected : Nat)
  deriving Repr, ToJson, FromJson
structure PrepaymentClaim where
  paidToBoardOrSeller : Nat
  milliGallons : Nat
  reason : FuelReturnGround
  boardAuthorizedCreditInstead : Bool
  deriving Repr, ToJson, FromJson
def prepaymentGround (x : PrepaymentClaim) : Merchants.RefundSource :=
  match x.reason with
  | .exported true => .exportedForSale
  | .soldExempt n => if [6352,6357,6381,6396].contains n then .soldExempt6352_6357_6381Or6396 else .other
  | .lost k true => if k == .other then .other else .enumeratedLossBeforeRetail
  | .rack true n => .approvedTerminalSameSupplierAmountProvedDuplicated n
  | .worthless filer irs gaap total paid later =>
    if (if filer then irs else gaap) && x.paidToBoardOrSeller ≤ total && paid+later ≤ total then
      .worthlessChargedOffForIncomeOrNonfilerGAAP total paid later
    else .other
  | _ => .other
def recoveredUnits (x : PrepaymentClaim) :=
  match prepaymentGround x with
  | .worthlessChargedOffForIncomeOrNonfilerGAAP gross beforeCharge afterCharge =>
    Merchants.portion x.milliGallons (beforeCharge+afterCharge) gross - Merchants.portion x.milliGallons beforeCharge gross
  | _ => 0
def fuelClaimRows (src : String) (x : PrepaymentClaim) : Plan FuelEffect :=
  let cause := prepaymentGround x
  let amounts := Merchants.fuelRefund x.paidToBoardOrSeller cause
  let claim := amounts.1 > 0
  let credit := claim && x.boardAuthorizedCreditInstead
  let recovery := x.paidToBoardOrSeller > 0 && (amounts.2 > 0 || recoveredUnits x > 0)
  ⟨src,[fuelTerm (claim && !credit) "Refund prepayment." ++ prepayCents (claim && !credit) amounts.1,
    fuelTerm (cause matches .exportedForSale) "Export for sale outside California.",
    fuelTerm (cause matches .soldExempt6352_6357_6381Or6396) "Listed exempt sale.",
    fuelTerm (cause matches .enumeratedLossBeforeRetail) "Covered pre-retail loss.",
    fuelTerm (cause matches .approvedTerminalSameSupplierAmountProvedDuplicated _) "Limit to proven duplicate payment.",
    fuelTerm (cause matches .worthlessChargedOffForIncomeOrNonfilerGAAP ..) "Prorate partial payments between fuel and prepayment." ++
      fuelVolumeRow recovery "Include recovered gallons and pay their prepayment on first return filed after collection." (recoveredUnits x) ++
      prepayCents recovery amounts.2 ++
      [clause ((x.reason matches .worthless ..) && (cause matches .other)) False
        (.review "Verify writeoff basis and reconcile payments with the gross account.")],
    fuelTerm claim "Board may authorize credit on prepayment form or sales and use tax return." ++ prepayCents credit amounts.1]⟩

structure FarmCertificateUse where
  request : FarmPrepaymentRequest
  issuedForDiesel : Bool
  grossReceipts : Nat
  grossNotQualifying6357_1 : Nat
  retainedLocalDistrictAndSpecifiedStateRatePPM : Nat
  remainingStateRatePPM : Nat
  knowinglyIneligibleAtPurchase : Bool
  purposeEvadePrepayment : Bool
  personalGainOrOtherTaxEvasion : Bool
  deriving Repr, ToJson, FromJson
def farmPrepaymentRows (src : String) (x : FarmCertificateUse) : Plan FuelEffect :=
  let c := farmPrepaymentCertificate x.request
  let ratio := c.priorQualifiedSalesCents ≤ c.priorTaxableSalesCents && 4*c.priorQualifiedSalesCents > c.priorTaxableSalesCents
  let primarily := c.primarilyBulkAtLeast500GallonsOrUnattended
  let qualifies := ratio && primarily && x.request.ordinaryResaleToDieselConsumers
  let issued := x.issuedForDiesel
  let allowed := issued && Merchants.eligible c && !x.knowinglyIneligibleAtPurchase
  let gain := issued && (x.personalGainOrOtherTaxEvasion || x.purposeEvadePrepayment)
  let liability := issued && x.grossNotQualifying6357_1 ≤ x.grossReceipts
  let tax := fun gross rate => (gross*rate+500000)/1000000
  let retained := tax x.grossReceipts x.retainedLocalDistrictAndSpecifiedStateRatePPM
  let additional := tax x.grossNotQualifying6357_1 x.remainingStateRatePPM
  ⟨src,[fuelTerm qualifies "May give prescribed diesel certificate for reasonably expected exempt volume." ++
      fuelVolumeRow allowed "Seller relieved of collection on this volume." c.coveredMilliGallons,
    fuelTerm qualifies "Qualified issuer.",
    fuelTerm ratio "Prior exempt sales exceed 25 percent.",
    fuelTerm primarily "Bulk or unattended deliveries predominate.",
    fuelTerm liability "Bradley-Burns, district, §§6051.2 or 6201.2 and Article XIII §35 liability." ++ prepayCents liability retained,
    fuelTerm liability "Additional liability on nonqualifying receipts." ++ prepayCents liability additional,
    fuelTerm liability "Report and pay for period of sale." ++ prepayCents liability (retained+additional) ++
      [clause (issued && !liability) False (.review "Check nonqualifying receipts.")],
    fuelTerm (issued && x.knowinglyIneligibleAtPurchase && x.purposeEvadePrepayment) "Misdemeanor punishable under §7153." ++
      fuelTerm gain "Penalty for this certificate." ++ prepayCents gain 100000]⟩
def fuelChargeOff : PrepaymentClaim := ⟨8000,400000,.worthless true true false 100000 25000 50000,false⟩
def farmPrepaymentDemo (bulk : Nat) : FarmPrepaymentRequest :=
  ⟨(25001,100000),[⟨bulk,500,true⟩,⟨50,499,false⟩],true,true,true,true,20000⟩
theorem partial_fuel_recovery_and_thresholds :
    Merchants.fuelRefund 8000 (prepaymentGround fuelChargeOff) = (6000,4000) ∧
    recoveredUnits fuelChargeOff = 200000 ∧
    Merchants.eligible (farmPrepaymentCertificate (farmPrepaymentDemo 50)) = false ∧
    Merchants.eligible (farmPrepaymentCertificate (farmPrepaymentDemo 51)) = true ∧
    Merchants.eligible (farmPrepaymentCertificate
      {(farmPrepaymentDemo 51) with priorYearExemptDieselAndTotalCountyTaxableSales := (25000,100000)}) = false := by decide +kernel
end TaxLaw.StateProcedureLaw
