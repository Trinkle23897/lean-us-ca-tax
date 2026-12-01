import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)

structure Sale where
  day : Date
  retailSaleInCalifornia : Bool
  retailer : Bool
  medicinalDonationNoConsideration26071 : Bool
  designatedTradeSample : Bool
  soldSampleHereByDivision10Licensee : Bool
  grossReceiptsCents : Nat
  excisePaidToCalifornia : Bool
  invoiceOrReceiptSeparatesTax : Bool
  purchaserPaidAtSale : Bool
  deriving Repr, ToJson, FromJson

structure Liability where
  ratePercent : Nat
  exciseHundredthsOfCent : Nat
  retailerMustCollectRemitAndIssueItemizedInvoice : Bool
  paymentAtSaleConditionMet : Bool
  purchaserRelievedOfFurtherLiability : Bool
  licenseeLiableOnSampleSale : Bool
  salesTaxReceiptsIncludingExciseHundredthsOfCent : Nat
  deriving DecidableEq, Repr, ToJson

def price (x : Sale) : Nat := if 7 ≤ x.day.month && x.day.month ≤ 9 then 19 else 15

def priceLaw (d : Date) (n : Nat) : Prop :=
  ((d.month < 7 ∨ d.month ≥ 10) ∧ n = 15) ∨ (7 ≤ d.month ∧ d.month < 10 ∧ n = 19)

theorem price_agrees (x : Sale) (n : Nat) : price x = n ↔ priceLaw x.day n := by
  simp [price,priceLaw]; grind

def exciseRun (x : Sale) : Outcome Liability :=
  let rate := price x
  let amount := x.grossReceiptsCents * rate
  recordWhen (x.day.year == 2025 && !x.medicinalDonationNoConsideration26071 &&
    (if x.designatedTradeSample then x.soldSampleHereByDivision10Licensee else x.retailSaleInCalifornia && x.retailer))
    x.day.valid "Supply the sale date."
    ⟨rate,amount,true,x.purchaserPaidAtSale,x.excisePaidToCalifornia || x.invoiceOrReceiptSeparatesTax,
      x.designatedTradeSample,100*x.grossReceiptsCents+amount⟩

def exciseLaw (x : Sale) :=
  recordLaw (((x.retailer ∧ x.retailSaleInCalifornia ∧ ¬x.designatedTradeSample) ∨
    (x.soldSampleHereByDivision10Licensee ∧ x.designatedTradeSample)) ∧
    ¬x.medicinalDonationNoConsideration26071 ∧ x.day.year = 2025)
    x.day.valid "Supply the sale date." fun (v : Liability) =>
    priceLaw x.day v.ratePercent ∧
    v.exciseHundredthsOfCent = v.ratePercent * x.grossReceiptsCents ∧
    v.retailerMustCollectRemitAndIssueItemizedInvoice ∧
    v.paymentAtSaleConditionMet = x.purchaserPaidAtSale ∧
    (v.purchaserRelievedOfFurtherLiability ↔ x.invoiceOrReceiptSeparatesTax ∨ x.excisePaidToCalifornia) ∧
    v.licenseeLiableOnSampleSale = x.designatedTradeSample ∧
    v.salesTaxReceiptsIncludingExciseHundredthsOfCent = v.exciseHundredthsOfCent+100*x.grossReceiptsCents

theorem excise_agrees (x : Sale) (y : Outcome Liability) :
    exciseRun x = y ↔ exciseLaw x y := by
  apply record_agrees
  · cases x.designatedTradeSample <;> simp <;> grind
  · rfl
  · rintro ⟨p,t,c,m,r,s,b⟩
    rw [Liability.mk.injEq,bool_equivalence _ r]
    simp [←price_agrees]; grind

def shop : Sale := ⟨⟨2025,9,30⟩,true,true,false,false,false,7000,false,true,true⟩
def dispensary : Rule := rule exciseLaw exciseRun excise_agrees shop

theorem rollback_is_october_not_enactment :
    price {shop with day := ⟨2025,9,22⟩} = 19 ∧ price {shop with day := ⟨2025,10,1⟩} = 15 :=
  by decide +kernel

structure SecondaryFunds where
  departmentRevenuesCollected : Nat
  reasonableDepartmentCosts : Nat
  balanceAfterPriorDisbursements : Nat
  deriving Repr, ToJson, FromJson

structure ProgramCents where
  hundredthsForAdministration : Nat
  hundredthsForYouth : Nat
  hundredthsForEnvironment : Nat
  hundredthsForLawEnforcement : Nat
  deriving Repr, ToJson, DecidableEq


def residualRun (x : SecondaryFunds) : Outcome ProgramCents :=
  ordinaryWhen (true)
    (⟨min (100*x.reasonableDepartmentCosts) (4*x.departmentRevenuesCollected),
      60*x.balanceAfterPriorDisbursements,20*x.balanceAfterPriorDisbursements,20*x.balanceAfterPriorDisbursements⟩)

def residualLaw (x : SecondaryFunds) : Outcome ProgramCents → Prop :=
  effectLaw (True)
    fun v => v.hundredthsForAdministration = min (4*x.departmentRevenuesCollected) (100*x.reasonableDepartmentCosts) ∧
      v.hundredthsForEnvironment = v.hundredthsForLawEnforcement ∧
      v.hundredthsForYouth = 3*v.hundredthsForEnvironment ∧
      v.hundredthsForEnvironment + v.hundredthsForLawEnforcement + v.hundredthsForYouth =
        100*x.balanceAfterPriorDisbursements

theorem residual_agrees (x : SecondaryFunds) (y : Outcome ProgramCents) :
    residualRun x = y ↔ residualLaw x y := by
  apply effect_agrees
  · simp
  · rintro ⟨a,y,e,l⟩; simp; omega

def residual : Rule := rule residualLaw residualRun residual_agrees ⟨200000000,10000000,90000000⟩


structure Mineral where
  imperialCounty : Bool
  netCountyShareCents : Nat
  deriving Repr, ToJson, FromJson

structure CountyShare where
  ordinaryAccountHundredths : Nat
  affectedCommunityMinimumWithinOrdinaryHundredths : Nat
  saltonSeaFundHundredths : Nat
  otherCountyAffectedCommunitiesHundredths : Nat
  countyAnnualReportRequired : Bool
  deriving Repr, ToJson, DecidableEq


def lithiumRun (x : Mineral) : Outcome CountyShare :=
  ordinaryWhen (true)
    (⟨80*x.netCountyShareCents,if x.imperialCounty then 24*x.netCountyShareCents else 0,
      if x.imperialCounty then 20*x.netCountyShareCents else 0,
      if x.imperialCounty then 0 else 20*x.netCountyShareCents,x.imperialCounty⟩)

def lithiumLaw (x : Mineral) : Outcome CountyShare → Prop :=
  effectLaw (True)
    fun v => v.ordinaryAccountHundredths = 80*x.netCountyShareCents ∧
      v.countyAnnualReportRequired = x.imperialCounty ∧
      v.ordinaryAccountHundredths + v.saltonSeaFundHundredths +
        v.otherCountyAffectedCommunitiesHundredths = 100*x.netCountyShareCents ∧
      (if x.imperialCounty then v.otherCountyAffectedCommunitiesHundredths = 0 ∧
        10*v.affectedCommunityMinimumWithinOrdinaryHundredths = 3*v.ordinaryAccountHundredths
       else v.saltonSeaFundHundredths = 0 ∧ v.affectedCommunityMinimumWithinOrdinaryHundredths = 0)

theorem lithium_agrees (x : Mineral) (y : Outcome CountyShare) :
    lithiumRun x = y ↔ lithiumLaw x y := by
  apply effect_agrees
  · simp
  · rintro ⟨a,b,c,d,e⟩; cases x.imperialCounty <;> simp <;> grind

def lithium : Rule := rule lithiumLaw lithiumRun lithium_agrees ⟨true,800000⟩


structure InStateTransfer where
  day : Date
  transactionWithin36011 : Bool
  licensedDealerManufacturerOrVendorInState : Bool
  physicalTransferToPurchaserHere : Bool
  onBehalfOfRetailerOutsideState : Bool
  retailerDoesBusinessUnder6203 : Bool
  deriving Repr, ToJson, FromJson


def custodyRun (x : InStateTransfer) : Outcome Bool :=
  ordinaryWhen (x.day.valid && x.day.year == 2025 && x.transactionWithin36011)
    (x.day.month ≥ 10 && x.licensedDealerManufacturerOrVendorInState &&
      x.physicalTransferToPurchaserHere && x.onBehalfOfRetailerOutsideState && x.retailerDoesBusinessUnder6203)

def custodyLaw (x : InStateTransfer) : Outcome Bool → Prop :=
  effectLaw (x.transactionWithin36011 ∧ x.day.year = 2025 ∧ x.day.valid)
    fun v => v ↔ x.retailerDoesBusinessUnder6203 ∧ x.onBehalfOfRetailerOutsideState ∧
      x.physicalTransferToPurchaserHere ∧ x.licensedDealerManufacturerOrVendorInState ∧ 9 < x.day.month

theorem custody_agrees (x : InStateTransfer) (y : Outcome Bool) :
    custodyRun x = y ↔ custodyLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp; grind

def custody : Rule := rule custodyLaw custodyRun custody_agrees ⟨⟨2025,10,1⟩,true,true,true,true,true⟩



def statutoryTitleRun (x : Date) : Outcome String :=
  ordinaryWhen (x.valid && x.stamp ≥ 20250627)
    ("California Firearm Excise Tax Law")

def statutoryTitleLaw (x : Date) : Outcome String → Prop :=
  effectLaw (x.stamp > 20250626 ∧ x.valid)
    fun v => v = "California Firearm Excise Tax Law"

theorem statutoryTitle_agrees (x : Date) (y : Outcome String) :
    statutoryTitleRun x = y ↔ statutoryTitleLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; exact eq_comm

def statutoryTitle : Rule := rule statutoryTitleLaw statutoryTitleRun statutoryTitle_agrees ⟨2025,6,27⟩

end TaxLaw.CheckCalifornia.Recent
