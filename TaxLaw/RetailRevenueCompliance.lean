import TaxLaw.MarketEntries
import TaxLaw.CaliforniaRetailSchedules
import TaxLaw.RetailResponsibility

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace StateRetailDuties
deriving instance Repr, ToJson, FromJson for RetailExcise.Seller
end StateRetailDuties

structure RetailRemittanceFacts where
  examDay : California.Date := ⟨2025,1,1⟩
  paidCents : Nat := 0
  security : Nat := 0
  noticeDays : Nat := 0
  hoursSinceInspection : Nat := 0
  presumedSaleExciseCents : Nat := 0
  presumedInterestCents : Nat := 0
  countyChargeCents : Nat := 0
  reportsRequired : Bool := false
  reportsFiledAndAuthenticated : Bool := false
  paymentDelinquent : Bool := false
  facilitatesCollection : Bool := false
  licensedCommercial : Bool := false
  corporateRegistration : Bool := false
  designatedOfficialWrittenRequest : Bool := false
  necessaryMOU : Bool := false
  distributor : Bool := false
  retailer : Bool := false
  required : Bool := false
  securityShortage : Bool := false
  suspendedSellerOrLicense : Bool := false
  failedExciseRules : Bool := false
  hearingAfterWrittenShowCause : Bool := false
  satisfactoryCompliance : Bool := false
  priorSuspendedOrRevoked : Bool := false
  reissuePending : Bool := false
  collectionThreatened : Bool := false
  officerCredentials : Bool := false
  reasonable : Bool := false
  eligibleSite : Bool := false
  priorInspection : Bool := false
  refusal : Bool := false
  heldOrSold : Bool := false
  taxEvidenceMissing : Bool := false
  insecurePacking : Bool := false
  reportingFailure : Bool := false
  unlicensedPremises : Bool := false
  basisOfPresumption : Bool := false
  lawfulRebuttal : Bool := false
  alternativePresumption22980_6 : Bool := false
  presumedForSale : Bool := false
  falseReport : Bool := false
  defaultOffense : Bool := false
  presumedReliefForm : Bool := false
  reliefGrantedForPresumed : Bool := false
  ordinanceActive : Bool := false
  activitySpecified : Bool := false
  scopeIncludesSite : Bool := false
  voterApproved : Bool := false
  taxOnBusinessOnly : Bool := false
  ledger : Option CommercialRetailFacts := none
  officer : Option RetailExcise.Officer := none
  seller : Option RetailExcise.Seller := none
  deriving Repr, FromJson, ToJson

structure RetailAssessments where
  ledger : Option CommercialRetailTaxes
  overdueCents : Option Nat
  minimumPenaltyCents : Option Nat
  exemptEFT : Bool
  permitRequired : Bool
  suspend : Bool
  reissueCharge : Nat
  officer : Option RetailExcise.Liability
  immediate : Option Nat
  unlicensed : Bool
  presumed : Bool
  presumedAmount : Option Nat
  presumedPenalty : Option Nat
  inspect : Bool
  seize : Bool
  grounds : List Bool
  county : Option Nat
  deriving Repr, DecidableEq, ToJson

def examineRetailCharges (x : RetailRemittanceFacts) : RetailAssessments :=
  let d := x.examDay
  let led := x.ledger.map retailExciseLedger
  let overdue := if !x.required || !x.paymentDelinquent then none
      else (led.bind CommercialRetailTaxes.toPay).map fun t => t - x.paidCents
  let seller := x.seller.filter (fun p => p.d.valid && p.d == d)
  let unlicensed := seller.any (fun q => q.required && !q.licensed && q.forSale)
  let presumed := d.valid && d.year ≥ 2026 && x.basisOfPresumption && !x.lawfulRebuttal
  let triggered := d.valid && d.year ≥ 2028 && x.presumedForSale && (presumed || x.alternativePresumption22980_6)
  let tax := x.presumedSaleExciseCents
  let penalty := if x.presumedReliefForm && x.reliefGrantedForPresumed then 0 else RetailExcise.estimatedAddition tax
  let inspection := x.officerCredentials && x.reasonable && x.eligibleSite &&
    (!x.priorInspection || x.hoursSinceInspection ≥ 24)
  let actions := [d.year < 2023 && x.taxEvidenceMissing,x.insecurePacking,unlicensed,
    d.year ≥ 2023 && x.reportingFailure,presumed && (unlicensed || x.unlicensedPremises)]
  let county := x.ordinanceActive && x.activitySpecified && x.scopeIncludesSite && x.voterApproved && x.taxOnBusinessOnly
  { ledger := led
    overdueCents := overdue
    minimumPenaltyCents := overdue.map (fun n => (n+1)/2)
    exemptEFT := d.valid && ((d.year == 2022 && x.licensedCommercial) || (d.year ≥ 2022 && x.required && x.facilitatesCollection))
    permitRequired := if d.year < 2023 then x.distributor else x.retailer
    suspend := (x.suspendedSellerOrLicense || x.failedExciseRules) && x.hearingAfterWrittenShowCause && x.noticeDays ≥ 10
    reissueCharge := if x.reissuePending && x.priorSuspendedOrRevoked && x.satisfactoryCompliance then 100 else 0
    officer := x.officer.bind fun s => (RetailExcise.personal s).toOption
    immediate := seller.map RetailExcise.immediate
    unlicensed := unlicensed
    presumed := presumed
    presumedAmount := if triggered then some (tax + penalty + x.presumedInterestCents) else none
    presumedPenalty := if triggered then some penalty else none
    inspect := inspection
    seize := x.heldOrSold && actions.any id
    grounds := actions
    county := if county then some x.countyChargeCents else none }

def applyExamineRetailCharges (x : RetailRemittanceFacts) := some (examineRetailCharges x)
def retailerOfficerNotice (knowledge : Bool) : RetailRemittanceFacts :=
  {officer := some (RetailExcise.notice knowledge),ledger := some (quarterSale 7),retailer := true,
   required := true,examDay := ⟨2025,12,1⟩,paymentDelinquent := true,paidCents := 500}

theorem duty_and_personal_notice :
    (examineRetailCharges (retailerOfficerNotice true)).minimumPenaltyCents = some 510 ∧
    (examineRetailCharges (retailerOfficerNotice true)).officer.map (·.assessedCents) = some 0 ∧
    (examineRetailCharges (retailerOfficerNotice false)).officer.map (·.assessedCents) = some 230000 := by decide +kernel

def retailInspection34013Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let yr := x.examDay.year

  [[traceIf x.ledger.isSome "Administer under Fee Collection Procedures Law"],
   [ok (v.exemptEFT && yr == 2022)],
   [ok (v.exemptEFT && x.facilitatesCollection)],
   [traceIf x.ledger.isSome "Adopt enforcement and implementation rules"],
   [traceIf x.ledger.isSome "Adopt enforcement and implementation rules"],
   [ok (yr < 2024)],
   [ok (yr ≥ 2026 && yr < 2030)],
   [centProjection v.minimumPenaltyCents (fun z => z)],
   [centProjection v.overdueCents (fun z => z)]]

def retailInspection34014Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let yr := x.examDay.year

  [[ok (yr < 2023 && v.permitRequired)],
   [ok (yr ≥ 2023 && v.permitRequired)],
   [val x.required x.security],
   [ok x.securityShortage]]

def retailInspection34015Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let due := v.ledger.bind CommercialRetailTaxes.current

  [[day (due.map (·.nominalQuarterDeadline)),ok x.reportsFiledAndAuthenticated],
   [ok x.reportsRequired],
   [ok (x.required || x.licensedCommercial)],
   [dateIf true ⟨2023,1,1⟩]]

def retailInspection34016Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let yr := x.examDay.year
  let grounds (i : Nat) := ok (x.heldOrSold && v.grounds[i]?.getD false)

  [[ok v.inspect],
   [ok x.reasonable],
   [ok x.eligibleSite],
   [ok (!x.priorInspection || x.hoursSinceInspection ≥ 24)],
   [val (v.inspect && x.refusal) 5000],
   [ok v.seize],
   [grounds 0],
   [grounds 1],
   [grounds 2],
   [grounds 3],
   [grounds 4],
   [ok v.presumed],
   [ok (yr ≥ 2026 && x.lawfulRebuttal)],
   [ok (yr ≥ 2026 && v.seize)],
   [traceIf v.seize "Apply forfeiture proceedings under sections 30436 through 30449"],
   [traceIf v.seize "In addition to criminal penalties"],
   [checkIf (yr ≥ 2026 && x.basisOfPresumption) "Apply statutory definitions"],
   [val x.falseReport 1000],
   [ok x.defaultOffense],
   [pay true x.paidCents]]

def retailInspection34013_1Rows (x : RetailRemittanceFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.corporateRegistration],
   [traceIf x.corporateRegistration "Discretionary disclosure limited to specified account records"],
   [ok x.designatedOfficialWrittenRequest],
   [ok x.designatedOfficialWrittenRequest],
   [ok x.necessaryMOU]]

def retailInspection34014_1Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok v.suspend,ok x.satisfactoryCompliance],
   [val x.reissuePending v.reissueCharge]]

def retailInspection34015_1Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let yr := x.examDay.year
  let now := v.immediate.getD 0
  let danger := x.collectionThreatened

  [[pay v.unlicensed now],
   [centProjection (x.seller.filter fun _ => v.unlicensed) (fun t => if RetailExcise.waived t then 0 else RetailExcise.estimatedAddition (t.dutyCents+t.exciseCents))],
   [ok (x.seller.any (fun z => z.signedStatementWithFacts))],
   [ok (danger && v.unlicensed)],
   [pay v.unlicensed now],
   [ok (danger && v.unlicensed)],
   [traceIf v.unlicensed "Cumulative remedies"],
   [traceIf v.unlicensed "Preserve penal provisions"],
   [pay (!v.unlicensed && yr ≥ 2023) now]]

def retailInspection34015_2Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[centProjection v.officer (fun z => z.assessedCents)],
   [centProjection x.officer (fun z => z.balanceIncludingAdditionsInControlPeriodCents)],
   [ok (v.officer.any (fun z => z.basisEstablished))],
   [ok (v.officer.any (fun z => z.timely))],
   [day (v.officer.map (fun z => z.lastMailingDay))],
   [ok (x.officer.any (fun z => z.willfulFailure))]]

def retailInspection34015_3Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let exposed := v.presumedAmount.isSome
  let danger := x.collectionThreatened

  [[centProjection v.presumedAmount (fun z => z)],
   [centProjection v.presumedPenalty (fun z => z)],
   [ok (exposed && x.presumedReliefForm)],
   [ok (danger && exposed)],
   [ok (danger && exposed)],
   [centProjection v.presumedAmount (fun z => z)],
   [traceIf exposed "Cumulative remedies"],
   [traceIf exposed "Preserve penal provisions"]]

def retailInspection34021_5Rows (x : RetailRemittanceFacts) : TradeRows :=
  let v := examineRetailCharges x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection v.county (fun z => z)],
   [ok x.activitySpecified],
   [ok x.scopeIncludesSite],
   [ok x.activitySpecified],
   [ok x.voterApproved],
   [ok x.ordinanceActive],
   [ok x.taxOnBusinessOnly]]

def retailTaxComplianceCalcRule (k : String) (x : RetailRemittanceFacts) : Option (Resolution RetailAssessments) := do
  guard (["CA:34013@RTC34013.202524849","CA:34014@RTC34014.202524850","CA:34015@RTC34015.20225630","CA:34016@RTC34016.202524852","CA:34013.1@RTC34013.1.202247441","CA:34014.1@RTC34014.1.20225628","CA:34015.1@RTC34015.1.20225631","CA:34015.2@RTC34015.2.20225632","CA:34015.3@RTC34015.3.202524851","CA:34021.5@RTC34021.5.201727172"].contains k)
  let r ← applyExamineRetailCharges x
  return .onlyWhen true r r

theorem retailTaxComplianceCalc_exact (k : String) (x : RetailRemittanceFacts) (r : RetailAssessments) :
    resolve (retailTaxComplianceCalcRule k) x = some r ↔ permits (retailTaxComplianceCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RetailTaxComplianceQuestion where
  | retailInspection34013 (facts : RetailRemittanceFacts)
  | retailInspection34014 (facts : RetailRemittanceFacts)
  | retailInspection34015 (facts : RetailRemittanceFacts)
  | retailInspection34016 (facts : RetailRemittanceFacts)
  | retailInspection34013_1 (facts : RetailRemittanceFacts)
  | retailInspection34014_1 (facts : RetailRemittanceFacts)
  | retailInspection34015_1 (facts : RetailRemittanceFacts)
  | retailInspection34015_2 (facts : RetailRemittanceFacts)
  | retailInspection34015_3 (facts : RetailRemittanceFacts)
  | retailInspection34021_5 (facts : RetailRemittanceFacts)
  deriving Repr, ToJson, FromJson

def retailTaxCompliancePlan : RetailTaxComplianceQuestion → Plan TradeEffect
  | .retailInspection34013 x => ⟨"CA:34013@RTC34013.202524849",retailInspection34013Rows x⟩
  | .retailInspection34014 x => ⟨"CA:34014@RTC34014.202524850",retailInspection34014Rows x⟩
  | .retailInspection34015 x => ⟨"CA:34015@RTC34015.20225630",retailInspection34015Rows x⟩
  | .retailInspection34016 x => ⟨"CA:34016@RTC34016.202524852",retailInspection34016Rows x⟩
  | .retailInspection34013_1 x => ⟨"CA:34013.1@RTC34013.1.202247441",retailInspection34013_1Rows x⟩
  | .retailInspection34014_1 x => ⟨"CA:34014.1@RTC34014.1.20225628",retailInspection34014_1Rows x⟩
  | .retailInspection34015_1 x => ⟨"CA:34015.1@RTC34015.1.20225631",retailInspection34015_1Rows x⟩
  | .retailInspection34015_2 x => ⟨"CA:34015.2@RTC34015.2.20225632",retailInspection34015_2Rows x⟩
  | .retailInspection34015_3 x => ⟨"CA:34015.3@RTC34015.3.202524851",retailInspection34015_3Rows x⟩
  | .retailInspection34021_5 x => ⟨"CA:34021.5@RTC34021.5.201727172",retailInspection34021_5Rows x⟩

abbrev retailTaxComplianceRule := readPlan retailTaxCompliancePlan
theorem retailTaxCompliance_cases (k : String) (x : RetailTaxComplianceQuestion) (v : Judgments TradeEffect) :
    resolve (retailTaxComplianceRule k) x = some v ↔ permits (retailTaxComplianceRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
