import TaxLaw.MarketEntries
import TaxLaw.InsurerHousingReturns
import TaxLaw.CarrierTax
import TaxLaw.CarrierScope
import TaxLaw.CarrierPrepay
import TaxLaw.CarrierLate

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
def pensionPremiumRate (year : Nat) : Option Nat :=
  if year < 1960 then none
  else if year < 1965 then some (215-20*(year-1960))
  else if year < 1969 then some 100 else some 50

def insuranceReturnWithAwards (q : Insurers.StateBook) (i : Option InsuranceAwards) :
    Option (Insurers.StateBook × Insurers.StateBill) := do
  let adjusted ← match i with
    | none => pure q
    | some facts => do
      guard (facts.edition == .application && facts.college.all (fun c => c.contribution.year == 2025))
      let a := processInsuranceCredits {facts with premiumTaxCapacity := some 0}
      let housing ← if facts.generated.isSome then do
          guard (q.housingCertifiedAvailableCents == 0)
          let pair ← a.annualUsedAndCarry
          pure (pair.2*100)
        else do
          guard (facts.housingCarryIn == 0 && facts.selling.isNone)
          pure q.housingCertifiedAvailableCents
      match facts.college with
      | none => pure {q with housingCertifiedAvailableCents := housing}
      | some donor => do
        guard (q.collegeDonation == 0 && q.collegeCertifiedCents == 0)
        let grant ← a.college
        pure {q with housingCertifiedAvailableCents := housing,
                     collegeDonation := donor.contribution.paidWithApproval,
                     collegeCertifiedCents := grant.award.earned * 100}
  let bill ← (Insurers.calculateCA adjusted).toOption
  return (adjusted,bill)

structure PremiumInsurerInputs where
  year : Nat := 2025
  health12202_2 : Bool := false
  healthPaymentDue : Option California.Date := none
  serviceDate : Nat := 0
  coveredLifeAgent : Bool := false
  singleInclusiveQuote : Bool := false
  otherwiseUsableHousingCents : Nat := 0
  otherwiseUsableCollegeCents : Nat := 0
  otherwiseUsablePilotCents : Nat := 0
  otherYearsDenied : Nat := 0
  book : Option Insurers.StateBook := none
  awards : Option InsuranceAwards := none
  trip : Option Insurers.Voyage := none
  plan : Option Insurers.Plan := none
  levy : Option Insurers.LocalLevy := none
  deposits : Option Insurers.DepositPlan := none
  payment : Option Insurers.Pay := none
  deriving Repr, FromJson, ToJson

structure PremiumInsurerBooks where
  bill : Option Insurers.StateBill
  calendar : Option Insurers.Calendar
  housingUnusedCents : Option Nat
  collegeUnusedCents : Option Nat
  federalProject : Option HousingCurrent
  sea : Option Insurers.SeaResult
  latest : Option Insurers.PortLine
  ocean : Option Bool
  managed : Option Bool
  levyRemains : Option Bool
  annualBasisPoints : Nat
  pensionBasisPoints : Option Nat
  waived : Bool
  method : Option Insurers.PaidLate
  notify : Bool
  afterLimit : Nat
  deferredPilot : Nat
  deferredCollege : Nat
  carryYears : Nat
  deriving Repr, DecidableEq, ToJson

def insuranceAnnual2025 (x : PremiumInsurerInputs) : PremiumInsurerBooks :=
  let assessed := if x.year == 2025 then x.book.bind (fun b => insuranceReturnWithAwards b x.awards) else none
  let bill := assessed.map Prod.snd
  let payments := if x.year != 2025 then none else x.deposits.bind fun p => do
    guard (x.book.isNone || bill.isSome)
    let t := match assessed with
      | none => p
      | some (b,r) => {p with classOfCompany := b.admitted, transactingCA := b.transactingHere,
                              currentGrossAnnualCents := r.grossCents, currentNetRegularCents := r.netAnnualCents,
                              currentOtherTaxCents := r.marineCents+r.additionalCents}
    (Insurers.schedule t).toOption
  let sea := (x.book.bind Insurers.StateBook.marineHistory).bind (fun s => (Insurers.marineTax s).toOption)
  let usable := Insurers.limitedCredits x.year 0 (x.otherwiseUsablePilotCents + x.otherwiseUsableCollegeCents)
  let collegeDenied := x.otherwiseUsableCollegeCents - (usable-x.otherwiseUsablePilotCents)
  let waived := x.health12202_2 && x.healthPaymentDue.any (fun d =>
        d.valid && d.stamp ≥ 20160701 && d.stamp ≤ 20190630)
  { bill := bill
    calendar := payments
    housingUnusedCents := assessed.map (fun p => p.1.housingCertifiedAvailableCents-p.2.housingUsedCents)
    collegeUnusedCents := assessed.map (fun p => Insurers.campus x.year p.1.collegeDonation p.1.collegeCertifiedCents-p.2.collegeUsedCents)
    federalProject := (x.awards.bind InsuranceAwards.project).bind creditToOwner
    sea := sea
    latest := sea.bind fun t => t.used.head?
    ocean := x.trip.map (Insurers.ocean)
    managed := x.plan.map (Insurers.recognized)
    levyRemains := x.levy.map (Insurers.survives false)
    annualBasisPoints := if x.year ≥ 1982 && x.year ≤ 1985 then 233 else 235
    pensionBasisPoints := pensionPremiumRate x.year
    waived := waived
    method := if waived then none else x.payment.bind fun p => (Insurers.lateCharge p).toOption
    notify := Insurers.notifyClient x.coveredLifeAgent x.singleInclusiveQuote
    afterLimit := usable+x.otherwiseUsableHousingCents
    deferredPilot := x.otherwiseUsablePilotCents-usable
    deferredCollege := collegeDenied
    carryYears := Insurers.campusDuration (x.otherYearsDenied + if collegeDenied > 0 then 1 else 0) }

def applyInsuranceAnnual2025 (x : PremiumInsurerInputs) := some (insuranceAnnual2025 x)
def carrierBooks (prior : Nat) : PremiumInsurerInputs :=
  { book := some (Insurers.pcState 400000), awards := some (carrierAwards .application),
    deposits := some (Insurers.depositExample prior) }

theorem premium_credits_limit_and_prepay :
    let a := insuranceAnnual2025 (carrierBooks 2000000)
    let b := insuranceAnnual2025 (carrierBooks 1999999)
    a.housingUnusedCents = some 110000 ∧
    a.calendar.map Insurers.Calendar.currentQuarterlyCents = some 500000 ∧
    b.calendar.map Insurers.Calendar.currentQuarterlyCents = some 0 := by decide +kernel

def carrierPremium12002Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[ok (v.ocean.any (fun z => z))]],
     List.replicate 3 [ok (x.trip.any (fun z => z.includesUndocumentedHullOrAssociatedRisk))],
     [[ok (x.trip.any (fun z => z.customaryOceanForm && z.boatBusinessRentCharterCommercialBuildOrRepair))]],
     List.replicate 3 [ok (x.trip.any (fun z => z.boatBusinessRentCharterCommercialBuildOrRepair))],
     [[ok (x.trip.any (fun z => z.writtenHere && !Insurers.ocean z))],
      [traceIf x.trip.isSome "Restatement and continuation of existing law"]]]

def carrierPremium12003Rows (x : PremiumInsurerInputs) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.book.any (fun z => Insurers.insurer z.admitted))],
   [ok (x.book.any (fun z => z.admitted == .privateInsurer))],
   [ok (x.book.any (fun z => z.admitted == .exchangeWithAttorneys))],
   [ok (x.book.any (fun z => z.admitted == .compensationFund))],
   [ok (x.book.any (fun z => z.admitted == .privateInsurer))]]

def carrierPremium12009Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.managed.any (fun z => z))],
   [dateIf true ⟨2012,7,1⟩]]

def carrierPremium12073Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let t := (x.book.bind Insurers.StateBook.marineHistory).bind (fun r => r.latestFirst.head?)

  [[fractionProjection v.latest (fun t => (t.profitCents,100))],
   [cashProjection v.latest (fun z => z.lossesNet)],
   [centProjection v.latest (fun z => z.expensesCents)],
   [centProjection v.latest (fun z => z.expensesUsedCents)]]

def carrierPremium12074Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let t := (x.book.bind Insurers.StateBook.marineHistory).bind (fun r => r.latestFirst.head?)

  [[cashProjection v.latest (fun z => z.premiumsEarned)],
   [cashProjection t (fun z => z.returned+z.policyNotTaken+z.cededPremiums)],
   [cashProjection t (·.grossWrittenUS)],
   [cashProjection t (·.unearnedOpen)],
   [cashProjection t (·.unearnedClose)]]

def carrierPremium12104Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"
  let three := v.sea.filter (fun z => z.used.length == 3)

  [[ok three.isSome],
   [fractionProjection three (fun r => (Int.ofNat r.grossCA,r.grossUS))],
   [fractionProjection three (fun r => ((r.used.map Insurers.PortLine.profitCents).sum*r.grossCA,300*r.grossUS))],
   [centProjection three (fun r => r.computedCents)]]

def carrierPremium12201Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let start := dateIf true ⟨2013,7,1⟩

  [[centProjection v.bill (fun z => z.netAnnualCents)],
   [start]]

def carrierPremium12202Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x

  [[ratioIf true v.annualBasisPoints 10000],
   [fractionProjection v.pensionBasisPoints (fun n => (Int.ofNat n,10000))]]

def carrierPremium12204Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"
  let start := dateIf true ⟨2013,7,1⟩
  let exception (k : Insurers.LocalLevy) := ok (x.levy == some k && v.levyRemains.getD false)

  [[ok (v.levyRemains.any (fun z => !z))],
   [exception .realEstate],
   [exception .retaliatory],
   [exception .marine],
   [exception .vehicleRegistrationOrStateVehicleTax],
   [exception .attorneyOther],
   [start]]

def carrierPremium12208Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection v.bill (fun z => z.pilotCents)],
   [ok (x.book.any (fun z => z.pilotProject.any (fun p => p.uninsuredDriverOrOwnerAtFirstIssuance && p.originalOrRenewalUnderSpecifiedArticle)))]]

def carrierPremium12209Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay (x.year == 2020 || x.year == 2021) (v.afterLimit-x.otherwiseUsableHousingCents)],
   [pay true v.deferredCollege],
   [countIf true v.carryYears],
   [pay true v.deferredPilot],
   [pay true x.otherwiseUsableHousingCents]]

def carrierPremium12210Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.notify],
   [ok (x.coveredLifeAgent && x.singleInclusiveQuote)]]

def carrierPremium12231Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let val (b : Bool) (n : Nat) := valueIf b n
  let kind (k : Insurers.TitleKind) := val (x.book.any (·.titleBusiness.isSome)) (((x.book.bind Insurers.StateBook.titleBusiness).getD []).foldl (fun a y => if y.isCaliforniaBusiness && y.kind == k then a+y.amount else a) 0)

  [[cashProjection (v.bill.filter fun _ => x.book.any (·.titleBusiness.isSome)) (fun z => z.ordinaryDollars)],
   [kind .interestDividend],
   [kind .realtyRent],
   [kind .investmentSale],
   [kind .otherInvestment]]

def carrierPremium12251Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"
  let start := dateIf true ⟨2013,7,1⟩
  let pre := x.deposits.any Insurers.obligation && !v.waived

  [[ok pre],
   [start]]

def carrierPremium12253Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let start := dateIf true ⟨2013,7,1⟩
  let pre := x.deposits.any Insurers.obligation && !v.waived

  [[dateIf pre ⟨x.year,4,1⟩,dateIf pre ⟨x.year,6,1⟩,dateIf pre ⟨x.year,9,1⟩,dateIf pre ⟨x.year,12,1⟩],
   [start]]

def carrierPremium12254Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"
  let start := dateIf true ⟨2013,7,1⟩

  [[centProjection v.calendar (fun z => z.currentQuarterlyCents)],
   [centProjection x.deposits (fun z => z.acquiredInsurerRegularReportCents)],
   [ok x.health12202_2],
   [ok v.waived],
   [checkIf (x.health12202_2 && !v.waived) "Use prior liability absent section 12202.2"],
   [start]]

def carrierPremium12257Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let start := dateIf true ⟨2013,7,1⟩

  [[centProjection v.calendar (fun z => z.annualSettlementCents.excessLeftForCreditOrRefund)],
   [start]]

def carrierPremium12258Rows (x : PremiumInsurerInputs) : TradeRows :=
  let v := insuranceAnnual2025 x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection (v.method.filter fun _ => x.payment.any (fun p => p.kind == .installment)) (fun z => z.latePenaltyCents+z.owedInterestCents)],
   [countIf (x.plan.any (fun p => Insurers.lateCoverage p x.serviceDate)) 30],
   [ok v.waived]]

def carrierPremium12260Rows (x : PremiumInsurerInputs) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let start := dateIf true ⟨2013,7,1⟩

  [[ok (x.deposits.any (fun z => Insurers.released z))],
   [start]]

def insurancePremiumBillCalcRule (k : String) (x : PremiumInsurerInputs) : Option (Resolution PremiumInsurerBooks) := do
  guard (["CA:12002@RTC12002.1974311","CA:12003@RTC12003.19671007","CA:12009@RTC12009.2013332","CA:12073@RTC12073.1941113","CA:12074@RTC12074.1941113","CA:12104@RTC12104.1961740","CA:12201@RTC12201.2013335","CA:12202@RTC12202.1982327160","CA:12204@RTC12204.2013338","CA:12208@RTC12208.19998083","CA:12209@RTC12209.202235","CA:12210@RTC12210.20006141","CA:12231@RTC12231.1961740","CA:12251@RTC12251.20143627","CA:12253@RTC12253.20133316","CA:12254@RTC12254.20163201","CA:12257@RTC12257.20133322","CA:12258@RTC12258.2017561229","CA:12260@RTC12260.20143628"].contains k)
  let r ← applyInsuranceAnnual2025 x
  return .onlyWhen true r r

theorem insurancePremiumBillCalc_exact (k : String) (x : PremiumInsurerInputs) (r : PremiumInsurerBooks) :
    resolve (insurancePremiumBillCalcRule k) x = some r ↔ permits (insurancePremiumBillCalcRule k) x r :=
  prescribed_effect _ _ _

inductive InsurancePremiumBillQuestion where
  | carrierPremium12002 (facts : PremiumInsurerInputs)
  | carrierPremium12003 (facts : PremiumInsurerInputs)
  | carrierPremium12009 (facts : PremiumInsurerInputs)
  | carrierPremium12073 (facts : PremiumInsurerInputs)
  | carrierPremium12074 (facts : PremiumInsurerInputs)
  | carrierPremium12104 (facts : PremiumInsurerInputs)
  | carrierPremium12201 (facts : PremiumInsurerInputs)
  | carrierPremium12202 (facts : PremiumInsurerInputs)
  | carrierPremium12204 (facts : PremiumInsurerInputs)
  | carrierPremium12208 (facts : PremiumInsurerInputs)
  | carrierPremium12209 (facts : PremiumInsurerInputs)
  | carrierPremium12210 (facts : PremiumInsurerInputs)
  | carrierPremium12231 (facts : PremiumInsurerInputs)
  | carrierPremium12251 (facts : PremiumInsurerInputs)
  | carrierPremium12253 (facts : PremiumInsurerInputs)
  | carrierPremium12254 (facts : PremiumInsurerInputs)
  | carrierPremium12257 (facts : PremiumInsurerInputs)
  | carrierPremium12258 (facts : PremiumInsurerInputs)
  | carrierPremium12260 (facts : PremiumInsurerInputs)
  deriving Repr, ToJson, FromJson

def insurancePremiumBillPlan : InsurancePremiumBillQuestion → Plan TradeEffect
  | .carrierPremium12002 x => ⟨"CA:12002@RTC12002.1974311",carrierPremium12002Rows x⟩
  | .carrierPremium12003 x => ⟨"CA:12003@RTC12003.19671007",carrierPremium12003Rows x⟩
  | .carrierPremium12009 x => ⟨"CA:12009@RTC12009.2013332",carrierPremium12009Rows x⟩
  | .carrierPremium12073 x => ⟨"CA:12073@RTC12073.1941113",carrierPremium12073Rows x⟩
  | .carrierPremium12074 x => ⟨"CA:12074@RTC12074.1941113",carrierPremium12074Rows x⟩
  | .carrierPremium12104 x => ⟨"CA:12104@RTC12104.1961740",carrierPremium12104Rows x⟩
  | .carrierPremium12201 x => ⟨"CA:12201@RTC12201.2013335",carrierPremium12201Rows x⟩
  | .carrierPremium12202 x => ⟨"CA:12202@RTC12202.1982327160",carrierPremium12202Rows x⟩
  | .carrierPremium12204 x => ⟨"CA:12204@RTC12204.2013338",carrierPremium12204Rows x⟩
  | .carrierPremium12208 x => ⟨"CA:12208@RTC12208.19998083",carrierPremium12208Rows x⟩
  | .carrierPremium12209 x => ⟨"CA:12209@RTC12209.202235",carrierPremium12209Rows x⟩
  | .carrierPremium12210 x => ⟨"CA:12210@RTC12210.20006141",carrierPremium12210Rows x⟩
  | .carrierPremium12231 x => ⟨"CA:12231@RTC12231.1961740",carrierPremium12231Rows x⟩
  | .carrierPremium12251 x => ⟨"CA:12251@RTC12251.20143627",carrierPremium12251Rows x⟩
  | .carrierPremium12253 x => ⟨"CA:12253@RTC12253.20133316",carrierPremium12253Rows x⟩
  | .carrierPremium12254 x => ⟨"CA:12254@RTC12254.20163201",carrierPremium12254Rows x⟩
  | .carrierPremium12257 x => ⟨"CA:12257@RTC12257.20133322",carrierPremium12257Rows x⟩
  | .carrierPremium12258 x => ⟨"CA:12258@RTC12258.2017561229",carrierPremium12258Rows x⟩
  | .carrierPremium12260 x => ⟨"CA:12260@RTC12260.20143628",carrierPremium12260Rows x⟩

abbrev insurancePremiumBillRule := readPlan insurancePremiumBillPlan
theorem insurancePremiumBill_cases (k : String) (x : InsurancePremiumBillQuestion) (v : Judgments TradeEffect) :
    resolve (insurancePremiumBillRule k) x = some v ↔ permits (insurancePremiumBillRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
