import TaxLaw.CompanyMinimumObligation

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open EnterpriseLaw
open Franchise (Industry)
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive RegimeQuestion where
  | domestic (form : Corp.Regime) (taxable : Nat)
  | foreign (form : Corp.Regime) (income : ForeignFirm)
  deriving Repr, FromJson, ToJson
def formFor11 : RegimeQuestion → Corp.Regime
  | .domestic r _ | .foreign r _ => r
def regular11 : RegimeQuestion → Option (Option Nat)
  | .domestic r n =>
    match Imposition.corporate ⟨⟨r,true⟩,n⟩ with
    | .imposed m _ => some (some m)
    | _ => some none
  | .foreign r c => do
    guard c.base.foreignCorporation
    if r != .ordinary then return none
    let some x ← section882 c | none
    return x.ordinary.map (·.regularBeforeCreditsCents)
def taxable11Details (x : RegimeQuestion) : List Finding :=
  let r := formFor11 x
  let tax := regular11 x
  let cents := tax.join
  let foreign := match x with | .foreign .. => true | _ => false
  let substitute := r == .savings594 || r == .insuranceL || r == .investmentM
  [instructionIf cents.isSome "Annual tax on corporate taxable income." ++
     reviewIf tax.isNone "Determine trade or business, effectively connected income, elections and return deductions.",
   centsIf cents.isSome (cents.getD 0),
   instructionIf substitute "Apply the substitute regime.",
   instructionIf (r == .savings594) "Mutual savings bank insurance under §594.",
   instructionIf (r == .insuranceL) "Subchapter L insurance companies.",
   instructionIf (r == .investmentM) "Subchapter M fund or real estate investment trust.",
   instructionIf (foreign && r != .noncorporate) "Section 882 limits both §11 and §55."]

def billBy (k : Industry) (special : Bool) (q : MeasureCase) :=
  (annualDecision k special q).join
def mainBill (k : Industry) (special : Bool) (q : MeasureCase) :=
  optionalAmount ((billBy k special q).map (·.regularIncludingMinimum)) ++
    reviewIf (annualDecision k special q).isNone "Check year, taxable industry, transition and applicable rate schedules."
def whichBill (k : Industry) (special : Bool) (q : MeasureCase) (period : Measure) :=
  optionalAmount (((billBy k special q).filter (fun v => v.yearsCounted == period)).map (·.regularIncludingMinimum))
def dualComponents (k : Industry) (special : Bool) (q : MeasureCase) (transition prior : Bool) : Finding :=
  let r := billBy k special q
  let period : Measure := if transition then .transitionTwoFloors else .bothOneFloor
  let base := if prior then q.bases.priorTaxable else q.bases.presentTaxable
  let minimum := if !transition then 0 else if prior then q.bases.minimumThen else q.bases.minimumNow
  optionalAmount ((r.filter (fun a => a.yearsCounted == period)).map
    (fun v => max minimum (onIncome base v.companyRate.basisPoints)))
def transitionRows (k : Industry) (q : MeasureCase) : List Finding :=
  [whichBill k false q .transitionTwoFloors, dualComponents k false q true true,
   dualComponents k false q true false, optionalAmount
     (((billBy k false q).filter (fun r => q.calendar.taxYearStarts ≥ 2000 && r.yearsCounted == .thisYear)).map
       (·.regularIncludingMinimum))]
def rates23151 (q : MeasureCase) : List Finding :=
  let k := Industry.operating
  let isRate := fun n => (billBy k false q).any (fun a => a.companyRate.basisPoints == n)
  [mainBill k false q ++ instructionIf (isRate 760) "Base rate of 7.6%.",
   instructionIf (isRate 900) "9% after June 30, 1973, before later changes.",
   instructionIf (isRate 960) "9.6% for 1980–1986 endings.",
   instructionIf (isRate 930) "9.3% before the 1997 change.",
   instructionIf (isRate 884 && q.calendar.taxYearStarts < 2000)
     "8.84% for the 1997 change without §24251 proration."] ++ transitionRows k q

def startStopRows (k : Industry) (q : MeasureCase) : List Finding :=
  let t := q.calendar
  let v := (billBy k true q).map (·.regularIncludingMinimum)
  [optionalAmount (v.filter (fun _ => t.startsHere && t.endsHere)), whichBill k true q .prior,
   optionalAmount (v.filter (fun _ => t.taxYearStarts ≥ 2000)),
   whichBill k true q .bothOneFloor,dualComponents k true q false true,dualComponents k true q false false]
def departureAmount (k : Industry) (q : Withdrawal) : Finding :=
  let r := onDeparture k q
  optionalAmount r.join ++ reviewIf r.isNone "Check end papers, cessation, prior tax measures and the rate period."
def bankAnnual (q : MeasureCase) (w : Option Withdrawal) : List Finding :=
  let k := Industry.bank
  let b := billBy k false q
  [mainBill k false q,
   optionalAmount ((b.filter (fun _ => q.calendar.startsHere && q.calendar.endsHere)).map (·.regularIncludingMinimum)),
   whichBill k false q .bothOneFloor,dualComponents k false q false true,dualComponents k false q false false,
   optionalAmount (w.bind (fun a => (onDeparture k a).join)) ++
    reviewIf (w.any (fun a => (onDeparture k a).isNone)) "Check historical bank cessation and the applicable rate.",
   amountIf (b.isSome && q.ratePeriod.ends.year ≥ 1980) q.bases.minimumNow] ++ transitionRows k q
def amount23501 (s : SourceProfit) : List Finding :=
  let t := stateIncome s
  let v := t.join
  let last := s.yearEnds.ends.stamp
  [optionalAmount (v.map (·.chapter3BeforeOffset)) ++
     reviewIf t.isNone "Confirm source period and any Chapter 2 transition.",
   instructionIf (v.isSome && last > 19730630 && last < 19800101) "9% after the 1973 change.",
   optionalAmount ((v.filter (fun _ => last ≥ 19800101)).map (·.chapter3BeforeOffset))]

inductive IssuerPeriodCase where
  | rate11 (x : RegimeQuestion)
  | company23151 (q : MeasureCase) | start231511 (q : MeasureCase) | leave231512 (q : Withdrawal)
  | bank23181 (q : MeasureCase) (early : Option Withdrawal)
  | financing23183 (q : MeasureCase) | start231831 (q : MeasureCase) | leave231832 (q : Withdrawal)
  | rate23186 (q : MeasureCase) | source23501 (s : SourceProfit) | move23504 (s : Transfer)
  deriving Repr, FromJson, ToJson
def issuerPeriodPlan : IssuerPeriodCase → Plan Effect
  | .rate11 x => ⟨"US:11",taxable11Details x⟩
  | .company23151 x => ⟨"23151",rates23151 x⟩
  | .start231511 x => ⟨"23151.1",[mainBill .operating true x,whichBill .operating true x .onlyMinimum] ++
      startStopRows .operating x ++ [amountIf (billBy .operating true x).isSome x.bases.minimumNow]⟩
  | .leave231512 q => ⟨"23151.2",[departureAmount .operating q]⟩
  | .bank23181 x w => ⟨"23181",bankAnnual x w⟩
  | .financing23183 x => ⟨"23183",
      [whichBill .financing false x .prior ++ reviewIf (annualDecision .financing false x).isNone "Check rate period.",
       instructionIf (x.kind.otherwiseClassed == .financing && classify x.kind == .operating)
        "Principal tangible personal property leasing activity is outside the financial class, including bank subsidiaries."] ++
        transitionRows .financing x⟩
  | .start231831 x => ⟨"23183.1",[mainBill .financing true x] ++ startStopRows .financing x⟩
  | .leave231832 q => ⟨"23183.2",[departureAmount .financing q]⟩
  | .rate23186 x =>
      let f := classify x.kind != .operating
      let b := rateFor true x.ratePeriod
      ⟨"23186",[instructionIf (f && b.isSome) s!"Bank or financial rate {((b.map (·.basisPoints)).getD 0)} basis points." ++
        reviewIf (f && b.isNone) "Check the taxable year or historical financial rate."]⟩
  | .source23501 x => ⟨"23501",amount23501 x⟩
  | .move23504 x => ⟨"23504",[instructionIf (venueFor x == some 2) "Assess under Chapter 2 for the change year." ++
      instructionIf (venueFor x == some 3) "Assess under Chapter 3 in this subsequent year."]⟩
abbrev annualIssuerRatesRule := readPlan issuerPeriodPlan
theorem annualIssuerRates_cases (k : String) (q : IssuerPeriodCase) (v : Judgments Effect) :
    resolve (annualIssuerRatesRule k) q = some v ↔ permits (annualIssuerRatesRule k) q v :=
  prescribed_effect _ _ _

def sourceSmall : SourceProfit := ⟨calendar25,false,false,false,8000,800⟩
theorem closure_counted_once :
    onDeparture .operating (closed .operating true) = some (some 800) ∧
    onDeparture .operating (closed .operating false) = some (some 3536) ∧
    (stateIncome sourceSmall).join.map (·.bothChapters) = some 800 ∧
    stateIncome {sourceSmall with measuredUnderChapter2SamePeriod := true} = some none := by decide +kernel
theorem ordinary_taxes_use_same_period (f : Firm) (r : CompanyResult)
    (h : corporation f = .ok r) (doing : r.attributed.doingUnder23101)
    (subjectToMeasure : ¬r.tax.protectedTrade) :
    (billBy (classify f.kind) false (regularQuestion f r)).map (·.regularIncludingMinimum) =
      some r.tax.california.regular.toNat ∧
    regular11 (.domestic .ordinary r.tax.federal.loss.taxable) = some (some (21*r.tax.federal.loss.taxable)) := by
  have h' := from_net_charge f r ((company_iff _ _).mp h) doing subjectToMeasure false
  constructor
  · simp [billBy,h',orderForFirm]
  · rfl
end TaxLaw.CorporateEarningsLaw
