import TaxLaw.MarketEntries
import TaxLaw.AccrualDays

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive AccrualPurpose where
  | tax | stamp | earnings531 | ordinaryPenalty | returnPenalty | estimated | quarterly6157
  | originalRefund | refundClaim | credit | agencyAdjustment
  deriving Repr, DecidableEq, ToJson, FromJson
inductive CarryCause where
  | none | loss | foreign | credit
  deriving Repr, DecidableEq, ToJson, FromJson
inductive LetterPurpose where
  | appealableProposal | deficiency | otherAssessment
  deriving Repr, DecidableEq, ToJson, FromJson
structure CorporateNotice where
  purpose : LetterPurpose
  day : California.Date
  principal : Nat
  withdrawn : Bool
  paidInFull : Option California.Date
  deriving Repr, ToJson, FromJson
def disregardedLetter (p : CorporateNotice) :=
  p.principal ≤ 100000 || p.withdrawn || p.paidInFull.any
    (fun d => p.day.stamp ≤ d.stamp && d.stamp < (California.Statute.plusDays 30 p.day).stamp)
def largeRateDate (xs : List CorporateNotice) : Option California.Date :=
  ((xs.filter (!disregardedLetter ·)).map (·.day)).foldl
    (fun a d =>
      let t := California.Statute.plusDays 30 d
      if a.any (fun b => b.stamp ≤ t.stamp) then a else some t) none
structure InterestItem where
  purpose : AccrualPurpose
  -- One constant tranche. For partial satisfaction by a carryback,
  -- credit or payment, divide the principal into homogeneous tranches.
  dollars : Nat
  periodCorporateUnderpayment : Nat := 0
  corporate : Bool := false
  cCorporation : Bool := false
  letters : List CorporateNotice := []
  equivalentNetted : Nat := 0
  unextendedDueOrStampLiability : California.Date
  returnDueWithExtensions : California.Date
  settled : California.Date
  demand : Option California.Date := none
  demandedAmount : Nat := 0
  assessmentWaiver : Option California.Date := none
  overpaidOn : Option California.Date := none
  creditInterestWouldBegin : Option California.Date := none
  processibleFiled : Option California.Date := none
  refundEndpoint : Option California.Date := none
  refundClaim : Option California.Date := none
  withholdForeign : Bool := false
  carry : CarryCause := .none
  lossYearUnextendedDue : Option California.Date := none
  later6411 : Option California.Date := none
  -- Initial extended estate tax, before ratable principal payments.
  installmentEstateTax : Nat := 0
  deathYear : Nat := 2025
  earlierCorporateOverpayment : Nat := 0
  closed : List California.Date := []
  deriving Repr, ToJson, FromJson
def onCreditSide (x : InterestItem) :=
  [AccrualPurpose.credit,.originalRefund,.refundClaim,.agencyAdjustment].contains x.purpose
def interestCarry (x : InterestItem) := x.carry != .none
def refundLag (x : InterestItem) := if x.withholdForeign then 180 else 45
def earliestInterestDate (a : California.Date) (b : Option California.Date) :=
  if b.any (fun d => d.stamp < a.stamp) then b.getD a else a
def creditRange (x : InterestItem) : Option (Nat × Nat) := do
  let p ← x.overpaidOn
  let f ← x.processibleFiled
  let d := x.unextendedDueOrStampLiability
  let loss := x.lossYearUnextendedDue
  let claim := if interestCarry x then x.later6411.orElse (fun _ => x.refundClaim) else x.refundClaim
  guard (f.stamp ≤ x.settled.stamp && (x.purpose != .refundClaim || claim.isSome) &&
    (!interestCarry x || claim.isSome))
  let original := if f.stamp > x.returnDueWithExtensions.stamp then Procedure.later p (some f) else p
  let start := civilDay (Procedure.later original loss)
  let window := Procedure.later (Procedure.later (loss.getD d) (some f))
    (if interestCarry x then claim else none)
  let lag := refundLag x
  let finish := x.refundEndpoint.getD x.settled
  guard (finish.stamp ≤ x.settled.stamp && civilDay x.settled - civilDay finish ≤ 30)
  let last := if x.purpose == .credit then civilDay x.settled else civilDay finish
  let stop := if x.purpose == .agencyAdjustment then last-lag
    else if x.purpose == .credit then last
    else if civilDay x.settled ≤ civilDay window+lag then start
    else if claim.any (fun a => civilDay x.settled ≤ civilDay a+lag) then min last (civilDay (claim.getD finish))
    else last
  return (start,max start stop)
def debitRange (x : InterestItem) : Option (Nat × Nat) := do
  let due := x.unextendedDueOrStampLiability
  let paid := earliestInterestDate (earliestInterestDate x.settled x.lossYearUnextendedDue) x.creditInterestWouldBegin
  let last := match x.purpose with
    | .stamp => earliestInterestDate due x.demand
    | .ordinaryPenalty => x.demand.getD paid
    | .returnPenalty => x.returnDueWithExtensions
    | _ => due
  let stop ← match x.demand with
    | some d => do
      let grace ← Remedy.graceEnd d x.demandedAmount x.closed
      pure (if paid.stamp ≤ grace.stamp then earliestInterestDate paid (some d) else paid)
    | none => some paid
  let beginDay := civilDay last
  if x.purpose == .estimated || x.purpose == .quarterly6157 then return (beginDay,beginDay)
  return (beginDay,max beginDay (civilDay stop))
def installmentTwoLimit (year : Nat) : Nat :=
  -- 40% marginal bracket for the entire indexed increment over the applicable exclusion.
  if year == 2025 then 760000 else if year == 2026 then 776000 else 0
def lowerEstateCents (x : InterestItem) :=
  let original := x.installmentEstateTax
  let low := min original (installmentTwoLimit x.deathYear)
  (100*(x.dollars-x.equivalentNetted)*low + original/2)/original
def periodShortBP (day : Nat) :=
  if civilDay ⟨2026,3,31⟩ < day && day ≤ civilDay ⟨2026,6,30⟩ then 300 else 400
def accrualBP (x : InterestItem) (lcu : Option California.Date) (upper : Bool) (day : Nat) : Nat :=
  let short := periodShortBP day
  if onCreditSide x && x.corporate then short + (if upper then 50 else 200)
  else if x.installmentEstateTax > 0 then (if upper then 45*(short+300)/100 else 200)
  else if !onCreditSide x && x.cCorporation && x.periodCorporateUnderpayment > 100000 &&
    lcu.any (fun d => day > civilDay d) then short+500
  else short+300
/-- Split at every discontinuity of the 2025–26 tables and at the
    large-corporation and deficiency-waiver boundaries. -/
def taxSubperiods (x : InterestItem) (start stop : Nat) (upper : Bool) : List Reciprocal.Span :=
  let lcu := largeRateDate x.letters
  let pause := (x.assessmentWaiver.map (fun d => civilDay d+30)).getD stop
  let resume := (x.demand.map civilDay).getD stop
  let cuts := [civilDay ⟨2026,3,31⟩,civilDay ⟨2026,6,30⟩,(lcu.map civilDay).getD stop,pause,resume]
  let inner := ((cuts.filter (fun n => start < n && n < stop)).eraseDups).mergeSort (· ≤ ·)
  let ranges := (start :: inner).zip (inner ++ [stop])
  let spans := ranges.filter (fun (a,b) => a < b && !(!onCreditSide x && a ≥ pause && b ≤ resume))
  spans.map (fun (a,b) => ⟨b-a,accrualBP x lcu upper (a+1),false⟩)
structure TaxInterest where
  principalCents : Nat
  firstTierCents : Nat
  effectiveDays : Nat
  largeCorpAfter : Option California.Date
  cents : Nat
  deriving Repr, DecidableEq, ToJson
def accrueTaxItem (x : InterestItem) : Option TaxInterest := do
  let opts := [x.demand,x.assessmentWaiver,x.overpaidOn,x.creditInterestWouldBegin,x.processibleFiled,
    x.refundEndpoint,x.refundClaim,x.lossYearUnextendedDue,x.later6411]
  guard ([x.unextendedDueOrStampLiability,x.returnDueWithExtensions,x.settled].all Remedy.shortYears &&
    opts.all (fun d => d.all Remedy.shortYears) && x.closed.all California.Date.valid &&
    x.equivalentNetted ≤ x.dollars && interestCarry x == x.lossYearUnextendedDue.isSome &&
    x.letters.all (fun n => n.day.valid && n.paidInFull.all California.Date.valid) &&
    (!x.cCorporation || x.corporate) && (x.installmentEstateTax == 0 ||
      (x.purpose == .tax && [2025,2026].contains x.deathYear && x.dollars ≤ x.installmentEstateTax)))
  let (a,b) ← if onCreditSide x then creditRange x else debitRange x
  let total := 100*(x.dollars-x.equivalentNetted)
  let first := if onCreditSide x && x.corporate then min total (100*(10000-x.earlierCorporateOverpayment))
    else if x.installmentEstateTax > 0 then lowerEstateCents x else total
  let main := taxSubperiods x a b false
  let more := taxSubperiods x a b true
  let lcu := if x.cCorporation && x.periodCorporateUnderpayment > 100000 then largeRateDate x.letters else none
  return ⟨total,first,(main.map (·.days)).sum,lcu,
    Reciprocal.interestCents first main + Reciprocal.interestCents (total-first) more⟩
def taxInterestIssue : InterestItem :=
  {purpose := .tax, dollars := 100000, unextendedDueOrStampLiability := ⟨2026,4,15⟩,
   returnDueWithExtensions := ⟨2026,10,15⟩,settled := ⟨2026,4,16⟩}
def corporateTierRefund : InterestItem :=
  {taxInterestIssue with
    purpose := .credit, corporate := true, overpaidOn := some ⟨2026,4,15⟩, processibleFiled := some ⟨2026,4,1⟩}
theorem april_debit_and_corporate_refund :
    (accrueTaxItem taxInterestIssue).map (·.cents) = some 1644 ∧
    (accrueTaxItem corporateTierRefund).map (·.cents) = some 1000 := by decide +kernel

theorem estate_interest_proportion :
    lowerEstateCents {taxInterestIssue with installmentEstateTax := 1520000} = 5000000 :=
  by decide +kernel
theorem large_corporation_strict_trigger :
    disregardedLetter ⟨.deficiency,⟨2026,1,1⟩,100000,false,none⟩ &&
    !disregardedLetter ⟨.deficiency,⟨2026,1,1⟩,100001,false,none⟩ :=
  by decide +kernel

def underpaymentClockRows (x : InterestItem) : TradeRows :=
  let v := accrueTaxItem x
  let p := x.purpose
  let credit := onCreditSide x
  let estate := v.isSome && x.installmentEstateTax > 0
  let total := (v.map (·.principalCents)).getD 0
  let first := (v.map (·.firstTierCents)).getD 0
  let pay (b : Bool) := ratioIf (b && v.isSome) ((v.map (·.cents)).getD 0 : Nat) 100
  let days (b : Bool) := countIf (b && v.isSome) ((v.map (·.effectiveDays)).getD 0)
  let ok (b : Bool) := traceIf b "Applicable fact"
  let due (d : Option California.Date) := dateIf d.isSome (d.getD x.settled)
  let carry (t : CarryCause) := dateIf (x.carry == t) (x.lossYearUnextendedDue.getD x.settled)

  List.flatten
    [[[pay (!credit)]],
     List.replicate 3 [dateIf (!credit) x.unextendedDueOrStampLiability],
     [[ok (p == .earnings531)],
      [ok (p == .stamp)],
      [days (!credit && x.assessmentWaiver.isSome)],
      [carry .loss],
      [carry .foreign],
      [carry .credit],
      [carry .credit],
      [due x.lossYearUnextendedDue],
      [pay (!credit)],
      [pay (!credit)],
      [pay (p == .ordinaryPenalty)],
      [pay (p == .returnPenalty)],
      [dateIf (p == .returnPenalty) x.returnDueWithExtensions],
      [dateIf (p == .returnPenalty) x.settled],
      [due (x.demand.bind (fun d => Remedy.graceEnd d x.demandedAmount x.closed))],
      [due x.creditInterestWouldBegin],
      [traceIf (!credit) "Collect during tax collection period"],
      [traceIf (p == .estimated) "No §6601 interest"],
      [traceIf (p == .quarterly6157) "No §6601 interest"],
      [pay estate],
      [ratioIf estate first 100],
      [ratioIf estate (total-first) 100],
      [traceIf estate "Include prorated deficiency"]],
     List.replicate 3 [valueIf estate (installmentTwoLimit x.deathYear)],
     [[valueIf estate x.installmentEstateTax]],
     List.replicate 4 [valueIf estate (if x.deathYear == 2025 then 1900000 else 1940000 : Nat)],
     [[ratioIf estate first 100],
      [checkIf (!credit) "§6205(a)"]]]

def overpaymentClockRows (x : InterestItem) : TradeRows :=
  let v := accrueTaxItem x
  let p := x.purpose
  let credit := onCreditSide x
  let lag := refundLag x
  let pay (b : Bool) := ratioIf (b && v.isSome) ((v.map (·.cents)).getD 0 : Nat) 100
  let days (b : Bool) := countIf (b && v.isSome) ((v.map (·.effectiveDays)).getD 0)
  let due (d : Option California.Date) := dateIf d.isSome (d.getD x.settled)
  let carry (t : CarryCause) := dateIf (x.carry == t) (x.lossYearUnextendedDue.getD x.settled)

  List.flatten
    [[[pay credit],
      [pay credit],
      [days (p == .credit)],
      [days (credit && p != .credit)],
      [due x.processibleFiled],
      [traceIf false ""],
      [checkIf credit "§6513 except (c)"],
      [countIf (p == .originalRefund) lag]],
     List.replicate 4 [countIf (credit && x.refundClaim.isSome) lag],
     [[countIf (p == .agencyAdjustment) lag],
      [countIf (credit && x.withholdForeign) lag],
      [carry .loss],
      [carry .foreign],
      [carry .credit],
      [carry .credit]],
     List.replicate 3 [due x.lossYearUnextendedDue],
     [[due x.refundClaim],
      [due x.lossYearUnextendedDue],
      [carry .loss],
      [carry .foreign],
      [carry .credit]],
     List.replicate 4 [due x.later6411],
     List.replicate 6 [checkIf credit "Processible return date, permitted form, identity, signature and sufficient information"],
     [[checkIf credit "§6406"]]]

def interestReferencesRows (x : InterestItem) : TradeRows :=
  let credit := onCreditSide x

  [[checkIf credit "28 U.S.C. 2411(a) "],
   [checkIf credit "6413(a)"],
   [checkIf credit "2014(e) (relating to refunds attributable to foreign tax credits), 6412 (relating to floor stock refunds), 6413(d) (relating to taxes under the Federal Unemployment Tax Act), 6416 (relating to certain taxes on sales and services), 6419 (relating to the excise tax on wagering), 6420 (relating to payments in the case of gasoline used on the farm for farming purposes), and 6421 (relating to payments in the case of gasoline used for certain nonhighway purposes or by local transit systems)"]]

def quarterlyRatesRows (x : InterestItem) : TradeRows :=
  let v := accrueTaxItem x
  let p := x.purpose
  let credit := onCreditSide x
  let total := (v.map (·.principalCents)).getD 0
  let first := (v.map (·.firstTierCents)).getD 0
  let short := periodShortBP (civilDay x.settled)
  let pay (b : Bool) := ratioIf (b && v.isSome) ((v.map (·.cents)).getD 0 : Nat) 100
  let validLetter (kind : LetterPurpose) := x.letters.any (fun n => n.purpose == kind && !disregardedLetter n)
  let ok (b : Bool) := traceIf b "Applicable fact"
  let due (d : Option California.Date) := dateIf d.isSome (d.getD x.settled)

  List.flatten
    [[[pay credit],
      [countIf credit short],
      [countIf credit (short+(if x.corporate then 200 else 300))],
      [ratioIf (credit && x.corporate) (total-first) 100],
      [pay (!credit)],
      [countIf (!credit) short],
      [countIf (!credit) (short+300)]],
     List.replicate 3 [countIf true short],
     [[countIf (p == .estimated && x.settled.stamp ≥ 20260401 && x.settled.stamp ≤ 20260415) 700],
      [checkIf true "Rounded §1274(d) federal short-term rate"]],
     List.replicate 3 [due (v.bind (·.largeCorpAfter))],
     [[ok (validLetter .appealableProposal)],
      [ok (validLetter .deficiency)],
      [ok (x.letters.any (·.withdrawn))],
      [ok (validLetter .otherAssessment)],
      [ok (x.letters.any (fun n => n.paidInFull.isSome && disregardedLetter n))],
      [ok (x.letters.any (fun n => n.principal ≤ 100000))],
      [ok (x.cCorporation && x.periodCorporateUnderpayment > 100000)],
      [ok (x.cCorporation && x.periodCorporateUnderpayment > 100000)]],
     List.replicate 3 [valueIf x.cCorporation x.periodCorporateUnderpayment],
     [[valueIf (x.equivalentNetted > 0) x.equivalentNetted]]]

def dailyCompoundingRows (x : InterestItem) : TradeRows :=
  let v := accrueTaxItem x
  let p := x.purpose
  let pay (b : Bool) := ratioIf (b && v.isSome) ((v.map (·.cents)).getD 0 : Nat) 100

  [[pay (p != .estimated)],
   [traceIf (p == .estimated) "No compounding for §§6654 and 6655"]]

def statutoryInterestCalcRule (k : String) (x : InterestItem) : Option (Resolution TaxInterest) := do
  guard (["US:6601","US:6611","US:6612","US:6621","US:6622"].contains k)
  let r ← accrueTaxItem x
  return .onlyWhen true r r

theorem statutoryInterestCalc_exact (k : String) (x : InterestItem) (r : TaxInterest) :
    resolve (statutoryInterestCalcRule k) x = some r ↔ permits (statutoryInterestCalcRule k) x r :=
  prescribed_effect _ _ _

inductive StatutoryInterestQuestion where
  | underpaymentClock (facts : InterestItem)
  | overpaymentClock (facts : InterestItem)
  | interestReferences (facts : InterestItem)
  | quarterlyRates (facts : InterestItem)
  | dailyCompounding (facts : InterestItem)
  deriving Repr, ToJson, FromJson

def statutoryInterestPlan : StatutoryInterestQuestion → Plan TradeEffect
  | .underpaymentClock x => ⟨"US:6601",underpaymentClockRows x⟩
  | .overpaymentClock x => ⟨"US:6611",overpaymentClockRows x⟩
  | .interestReferences x => ⟨"US:6612",interestReferencesRows x⟩
  | .quarterlyRates x => ⟨"US:6621",quarterlyRatesRows x⟩
  | .dailyCompounding x => ⟨"US:6622",dailyCompoundingRows x⟩

abbrev statutoryInterestRule := readPlan statutoryInterestPlan
theorem statutoryInterest_cases (k : String) (x : StatutoryInterestQuestion) (v : Judgments TradeEffect) :
    resolve (statutoryInterestRule k) x = some v ↔ permits (statutoryInterestRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
