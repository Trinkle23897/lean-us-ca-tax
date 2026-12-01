import TaxLaw.ReviewFederalBasics
import TaxLaw.RoadAccountAllocations

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (RoadExcise)

/-- Homogeneous taxable bases after §9503(b) exclusions. One tax can have
    multiple rows, e.g. fuels with different rates. -/
structure ForecastTax where
  tax : RoadExcise
  taxableUnitsOver48Months : Nat
  rateAtEstimateThousandthsOfCentPerUnit : Nat
  receiptsInForecastAtScheduledRatesMilliCents : Nat
  deriving Repr, ToJson, FromJson

structure RoadForecast where
  estimateDay : Date
  taxes : List ForecastTax
  otherReceiptsIncludingInterestCents : Nat
  additionalOtherBReceiptsOnExtensionCents : Nat
  transfersCExceptParagraph1Cents : Nat
  unfundedCommitmentsAtNextYearCloseCents : Nat
  deriving Repr, ToJson, FromJson

def forecastStart (d : Date) : Date := ⟨d.year + (if d.month ≥ 10 then 2 else 1),10,1⟩
def forecastEnd (d : Date) : Date := ⟨(forecastStart d).year + 4,9,30⟩
def extendRoadLaw (d : Date) : Bool := (forecastEnd d).stamp > 20281001

def forecastReceipts (x : RoadForecast) : Nat :=
  let extendB := extendRoadLaw x.estimateDay
  let revenue := (x.taxes.map fun t =>
    if extendB && t.tax != .none
    then t.taxableUnitsOver48Months*t.rateAtEstimateThousandthsOfCentPerUnit
    else t.receiptsInForecastAtScheduledRatesMilliCents).sum
  let other := x.otherReceiptsIncludingInterestCents +
    if extendB then x.additionalOtherBReceiptsOnExtensionCents else 0
  revenue+1000*other - 1000*x.transfersCExceptParagraph1Cents

def highwayTerms (x : RoadForecast) : Findings :=
  if !x.estimateDay.valid then [give (.missing "Date of quarterly Treasury estimate")]
  else
    let netReceipts := forecastReceipts x
    let excess := 1000*x.unfundedCommitmentsAtNextYearCloseCents - netReceipts
    [give (.date (forecastStart x.estimateDay)), give (.date (forecastEnd x.estimateDay)),
     whenTrue (extendRoadLaw x.estimateDay)
       (.duty "For the estimate extend expiring §9503(b) provisions and hold listed tax rates at estimate-date levels"),
     give (.units "Projected net highway receipts, thousandths of a cent" netReceipts),
     whenTrue (excess > 0) (.duty "Advise Transportation of excess unfunded authorizations"),
     give (.units "Excess, thousandths of a cent" excess)]

def roadForecastExample : RoadForecast :=
  ⟨⟨2025,6,16⟩,[⟨.motor4081,1000,18300,8000000⟩],200,100,600,20000⟩

def highwayForecast : Rule := follow "48-month eligible bases, current rates, other receipts and net transfers"
  highwayTerms roadForecastExample

theorem freeze_for_entire_window :
    forecastEnd roadForecastExample.estimateDay = ⟨2030,9,30⟩ ∧
    forecastReceipts roadForecastExample = 18000000 ∧
    forecastReceipts {roadForecastExample with estimateDay := ⟨2023,6,16⟩} = 7600000 :=
  by decide +kernel

/-- Check the validity interval of the *provision*, even when a source
    containing it was published much later. -/
structure LawPeriod where
  effectiveOn : Date
  replacedOn : Option Date
  deriving Repr, ToJson, FromJson

def inForce (date : Date) (period : LawPeriod) :=
  period.effectiveOn.valid && period.effectiveOn.stamp ≤ date.stamp &&
    period.replacedOn.all (fun d => d.valid && date.stamp < d.stamp)

inductive OilReference where
  | pollution1990 (sectionNumber : Nat)
  | highSeas5 | highSeas7 | water311 | water309c | other
  deriving Repr, ToJson, FromJson

def oilSource : OilReference → Option String
  | .pollution1990 n => some s!"Oil Pollution Act of 1990 §{n}"
  | .highSeas5 => some "33 USC 1474"
  | .highSeas7 => some "33 USC 1476"
  | .water311 => some "33 USC 1321"
  | .water309c => some "33 USC 1319(c)"
  | .other => none

def oilVersion := Date.mk 1990 8 18

def frozenOilReference : Rule :=
  follow "Act cited by §9509 and effective interval of supplied wording"
    (fun (source,period) =>
      match oilSource source with
      | none => [whenTrue false (.reference "US:9509/f")]
      | some provision =>
        [give (.reference (provision ++ " as of 1990-08-18, probable date identified by OLRC")),
         test "Supplied provision in force at that date" (inForce oilVersion period)])
    (OilReference.pollution1990 1012, (⟨oilVersion,none⟩ : LawPeriod))

theorem replacement_on_enactment_date :
    inForce oilVersion ⟨oilVersion,none⟩ ∧
    inForce oilVersion ⟨⟨1989,1,1⟩,some oilVersion⟩ = false ∧
    inForce oilVersion ⟨⟨1991,1,1⟩,none⟩ = false := by decide +kernel

inductive PriorDenial where
  | socialSecurityAdministration
  | laborInformalNotice (firstHearingRequestEvidenceOrIntent : Option Date)
  | formalHearingOrAdministrativeOrJudicialReview
  | other
  deriving Repr, ToJson, FromJson

def claimDenied402i (whenDenied : Date) (how : PriorDenial) :=
  whenDenied.valid && whenDenied.stamp < 19780301 && (match how with
    | .socialSecurityAdministration | .formalHearingOrAdministrativeOrJudicialReview => true
    | .laborInformalNotice response =>
      whenDenied.stamp < 19770301 &&
      response.all (fun d => d.valid && (Procedure.months whenDenied 12).stamp < d.stamp)
    | .other => false)

structure MinerClaim where
  priorDenial : PriorDenial
  denialOrNotice : Date
  approvedOn435Review : Bool
  operatorOrInsurerPaidCents : Nat
  penaltiesInterestAndAttorneyFeesIncludedCents : Nat
  deriving Repr, ToJson, FromJson

def fundReimbursement (x : MinerClaim) :=
  if claimDenied402i x.denialOrNotice x.priorDenial && x.approvedOn435Review then
    x.operatorOrInsurerPaidCents - x.penaltiesInterestAndAttorneyFeesIncludedCents
  else 0

def minerTerms (q : Option MinerClaim) : Findings :=
  [give (.date ⟨1981,12,29⟩),
   give (.reference "30 USC 902(i), 932, former 945 immediately after Pub. L. 97-119")] ++
  withFact "§9501(d)(7) denial, §435 review and actual operator or insurer payments" q fun x =>
    [test "Denied under enactment-date §402(i) before March 1, 1978"
       (claimDenied402i x.denialOrNotice x.priorDenial),
     give (.cents (fundReimbursement x))]

def minerExample : MinerClaim := ⟨.laborInformalNotice none,⟨1977,2,28⟩,true,1200000,100000⟩
def blackLungVersion : Rule := rule minerTerms (some minerExample)

theorem informal_denial_strict_year :
    fundReimbursement minerExample = 1100000 ∧
    fundReimbursement {minerExample with denialOrNotice := ⟨1977,3,1⟩} = 0 ∧
    fundReimbursement {minerExample with priorDenial := .laborInformalNotice (some ⟨1978,2,28⟩)} = 0 :=
  by decide +kernel

end TaxLaw.ReviewFederal
