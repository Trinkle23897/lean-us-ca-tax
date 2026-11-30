import TaxLaw.MarketEntries
import TaxLaw.RefundSuits
import TaxLaw.FinancialDisabilityAcrossCodes

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive RefundBasis where
  | ordinary | stamp | badDebt | badDebtCarry | lossCarry | foreignTax | creditCarry | socialAgreement | erisaRecovery | workerDecision | veteransAward
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TaxClockClass where
  | regular | chapterPayroll | quarterlyFuta | charity
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EarlierPetition where
  | pending | deniedButSuitPossible | timelySuitClosed | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure PriorRefund where
  whenClaimed : California.Date
  positionAtNotice : EarlierPetition
  deriving Repr, ToJson, FromJson
structure RecoverableTax where
  base : Remedy.Claims
  taxStart : California.Date
  taxClose : California.Date
  returnClass : TaxClockClass := .regular
  reason : RefundBasis := .ordinary
  -- Statutorily selected due date, determination or payment for §6511(d).
  specialEvent : Option California.Date := none
  linkedCarryDeadline : Option California.Date := none
  -- Dollars attributable to the specified event beyond amounts
  -- recoverable under the ordinary payment limit.
  attributable : Nat := 0
  barredByCompromise : Bool := false
  assessmentAgreement : Option (California.Date × California.Date) := none
  history : ReturnsAndCollectionLaw.History := ⟨false,false,[],[]⟩
  timelyPetition : Remedy.TaxCourt := .noTimelyPetition
  deficiencyNotice : Option California.Date := none
  priorClaims : List PriorRefund := []
  decisionFinal : Option California.Date := none
  decisionNotSatisfied : Bool := false
  motion : Bool := false
  deriving Repr, ToJson, FromJson
def deemedDue (x : RecoverableTax) : California.Date :=
  if x.returnClass == .chapterPayroll then ⟨x.taxClose.year+1,4,15⟩ else x.base.unextendedDue
def deemedPayment (x : RecoverableTax) (lookback : Bool) (p : Remedy.Deposit) :=
  if x.returnClass == .chapterPayroll || x.returnClass == .quarterlyFuta then
    Remedy.laterDate (deemedDue x) p.actual
  else if p.kind == .wageWithholding then
    {Procedure.months x.taxClose 4 with day := 15}
  else Remedy.paidOn lookback x.base p
def tollingDays (x : RecoverableTax) (a b : California.Date) :=
  if x.history.unable.isEmpty then 0 else
    (ReturnsAndCollectionLaw.paused .federalRefund x.history ⟨civilDay a,civilDay b⟩).length
def clockWithin (x : RecoverableTax) (d : California.Date) (n : Nat) (claim : California.Date) :=
  d.stamp ≤ claim.stamp && civilDay claim ≤ civilDay (Procedure.months d n)+tollingDays x d claim
def returnWithin (x : RecoverableTax) (d : California.Date) :=
  x.base.returnFiled.any (fun p => p.stamp ≤ d.stamp &&
    (d.stamp ≤ (deemedDue x).stamp || clockWithin x (Remedy.laterDate (deemedDue x) p) 36 d))
def paymentWithin (x : RecoverableTax) (d : California.Date) :=
  x.base.deposits.any (fun p => p.dollars > 0 && p.actual.stamp ≤ d.stamp &&
    clockWithin x (deemedPayment x false p) (if x.reason == .stamp then 36 else 24) d)
def usualTimely (x : RecoverableTax) (d : California.Date) :=
  (x.reason != .stamp && returnWithin x d) || paymentWithin x d
def agreementAt (x : RecoverableTax) (d : California.Date) :=
  x.assessmentAgreement.filter (fun (a,b) => usualTimely x a && a.stamp ≤ d.stamp &&
    civilDay d ≤ civilDay (Procedure.months b 6)+tollingDays x a d)
def specialWindow (x : RecoverableTax) : Option California.Date := do
  let t ← x.specialEvent
  match x.reason with
  | .badDebt => return Procedure.months t 84
  | .badDebtCarry => return Procedure.later (Procedure.months t 84) x.linkedCarryDeadline
  | .lossCarry | .creditCarry => return Procedure.later (Procedure.months t 36) x.linkedCarryDeadline
  | .foreignTax => return Procedure.months t 120
  | .socialAgreement | .workerDecision => return ⟨t.year+2,12,31⟩
  | .erisaRecovery => return Procedure.months t 12
  | .veteransAward =>
    guard ((Procedure.months x.taxStart 60).stamp ≥ t.stamp)
    -- End of the one-year period beginning on the determination day.
    let n := civilDay (Procedure.months t 12) - civilDay t
    return California.Statute.plusDays (n-1) t
  | _ => none
def extraInWindow (x : RecoverableTax) (d : California.Date) :=
  (specialWindow x).any (fun t => d.stamp ≤ t.stamp)
def courtThreeYears (x : RecoverableTax) (d : California.Date) :=
  let due := Procedure.months (deemedDue x) x.base.ordinaryExtensionMonths
  x.deficiencyNotice == some d && !x.base.returnFiled.any (fun t => t.stamp < d.stamp) &&
    (Procedure.months due 24).stamp < d.stamp && d.stamp ≤ (Procedure.months due 36).stamp
def paymentEligible (x : RecoverableTax) (day : California.Date) (court : Bool) (p : Remedy.Deposit) :=
  let agreement := agreementAt x day
  let cut := (agreement.map (·.1)).getD day
  let paid := deemedPayment x true p
  let three := returnWithin x cut || (court && courtThreeYears x cut)
  let width := if x.reason == .stamp then 36 else if three then 36+x.base.ordinaryExtensionMonths else 24
  let reachable := civilDay (Remedy.back cut width) ≤ civilDay paid + tollingDays x paid cut
  let timely := usualTimely x day || agreement.isSome || (court && courtThreeYears x day)
  timely && p.actual.stamp ≤ day.stamp && (paid.stamp > cut.stamp || reachable)
def aliveClaims (x : RecoverableTax) (notice : California.Date) :=
  x.priorClaims.filter (fun p =>
    p.positionAtNotice != .none && p.whenClaimed.stamp < notice.stamp &&
    (usualTimely x p.whenClaimed || (agreementAt x p.whenClaimed).isSome || extraInWindow x p.whenClaimed))
structure RecoveryLimit where
  deemedReturn : Option California.Date
  paidForLimitAndLookback : List (California.Date × California.Date)
  ordinaryTimely : Bool
  agreementOperative : Bool
  specialUntil : Option California.Date
  specialEligible : Bool
  paidWithin : Nat
  overpaid : Nat
  maximum : Nat
  barredByTaxCourt : Bool
  enforceDecision : Bool
  deriving Repr, DecidableEq, ToJson
def refundWindow (x : RecoverableTax) : RecoveryLimit :=
  let c := x.base
  let day := c.claimOrAgencyAllowance
  let special := specialWindow x
  let court := x.timelyPetition == .finalOverpayment
  let notice := x.deficiencyNotice.getD day
  let claims := aliveClaims x notice
  let applies := if court then extraInWindow x notice || claims.any (fun p => extraInWindow x p.whenClaimed)
    else extraInWindow x day
  let available (p : Remedy.Deposit) :=
    if court then (deemedPayment x true p).stamp > notice.stamp || paymentEligible x notice true p ||
      claims.any (fun h => paymentEligible x h.whenClaimed false p)
    else paymentEligible x day false p
  let paid := ((c.deposits.filter available).map (·.dollars)).sum
  let over := Remedy.leftOver c
  let barred := Remedy.taxCourtBar x.timelyPetition
  let maxRefund := if barred || x.barredByCompromise then 0 else min over (paid+if applies then x.attributable else 0)
  let compel := court && x.decisionNotSatisfied && x.motion &&
    x.decisionFinal.any (fun d => civilDay d + 120 < civilDay day)
  ⟨c.returnFiled.map (Remedy.laterDate (deemedDue x)),
   c.deposits.map (fun p => (deemedPayment x false p,deemedPayment x true p)),
   usualTimely x day,(agreementAt x day).isSome,special,applies,paid,over,maxRefund,barred,compel⟩
def limitRecovery (x : RecoverableTax) : Option RecoveryLimit := do
  let c := x.base
  guard ([c.unextendedDue,c.claimOrAgencyAllowance,x.taxStart,x.taxClose].all California.Date.valid &&
    [x.specialEvent,x.linkedCarryDeadline,c.returnFiled,x.deficiencyNotice,x.decisionFinal].all
      (fun d => d.all California.Date.valid) &&
    x.assessmentAgreement.all (fun (a,b) => a.valid && b.valid && a.stamp ≤ b.stamp) &&
    x.history.usable && x.priorClaims.all (fun p => p.whenClaimed.valid) &&
    c.deposits.all (fun p => p.actual.valid && p.actual.stamp ≤ c.claimOrAgencyAllowance.stamp) &&
    (x.timelyPetition != .finalOverpayment || x.deficiencyNotice.isSome) &&
    (x.reason == .ordinary || x.reason == .stamp || x.specialEvent.isSome))
  return refundWindow x
def timelyLostDollars : RecoverableTax :=
  { base := ⟨⟨2026,4,15⟩,some ⟨2029,7,12⟩,⟨2029,7,12⟩,0,[⟨.wageWithholding,⟨2025,12,31⟩,8050⟩],4000,0⟩,
    taxStart := ⟨2025,1,1⟩,taxClose := ⟨2025,12,31⟩ }
def coveredRefundAgreement : RecoverableTax :=
  { timelyLostDollars with
    base := {timelyLostDollars.base with returnFiled := some ⟨2026,4,15⟩},
    assessmentAgreement := some (⟨2029,4,14⟩,⟨2029,12,31⟩) }
theorem limitation_distinct_from_lookback :
    (refundWindow timelyLostDollars).ordinaryTimely = true ∧
    (refundWindow timelyLostDollars).maximum = 0 ∧
    (refundWindow coveredRefundAgreement).maximum = 4050 := by decide +kernel

def refundLimitUSRows (x : RecoverableTax) : TradeRows :=
  let v := refundWindow x
  let c := x.base
  let z := x.reason
  let day := c.claimOrAgencyAllowance
  let ok (b : Bool) := traceIf b "Applicable rule"
  let give (b : Bool) := valueIf b v.maximum
  let basis (p : RefundBasis) := dateIf (z == p && v.specialUntil.isSome) (v.specialUntil.getD day)
  let date (d : Option California.Date) := dateIf d.isSome (d.getD day)

  List.flatten
    [[[ok (v.ordinaryTimely || v.specialEligible || v.agreementOperative)],
      [give true],
      [give (returnWithin x day)],
      [give (!(returnWithin x day))],
      [give true]],
     List.replicate 3 [give v.agreementOperative],
     List.replicate 3 [ok (x.assessmentAgreement.isSome && !v.agreementOperative)],
     [[give (z == .badDebt || z == .badDebtCarry)],
      [basis .badDebt],
      [basis .badDebtCarry],
      [give (z == .badDebt || z == .badDebtCarry)]],
     List.replicate 6 [basis .lossCarry],
     [[basis .foreignTax],
      [basis .foreignTax]],
     List.replicate 3 [basis .creditCarry],
     [[basis .socialAgreement],
      [basis .erisaRecovery]],
     List.replicate 4 [basis .workerDecision],
     List.replicate 5 [basis .veteransAward],
     [[traceIf false ""],
      [date v.deemedReturn],
      [traceIf false ""]],
     List.replicate 3 [countIf x.history.coveredIndividual (tollingDays x (deemedDue x) day)],
     [[checkIf true "6513"],
      [checkIf true "2014(b) and 2015"],
      [checkIf true "6412"],
      [checkIf true "6013(b)(3)"],
      [checkIf true "6420(b)"],
      [checkIf true "6421(d)"],
      [checkIf true "6696(d)(2)"]]]

def adjudicatedRefundRows (x : RecoverableTax) : TradeRows :=
  let v := refundWindow x
  let c := x.base
  let day := c.claimOrAgencyAllowance
  let notice := x.deficiencyNotice.getD day
  let e := x.timelyPetition
  let ok (b : Bool) := traceIf b "Applicable rule"
  let give (b : Bool) := valueIf b v.maximum
  let prior (f : EarlierPetition) := (aliveClaims x notice).any (fun t => t.positionAtNotice == f)

  List.flatten
    [[[traceIf v.barredByTaxCourt "Same subject barred"],
      [give (e == .finalOverpayment)],
      [ok (e == .aboveFinal)],
      [ok (e == .collectedAfterExpiry)],
      [ok (e == .partnershipItems)],
      [ok (e == .collectedDuringProhibition)],
      [ok (e == .pendingAppealAuthorized)],
      [give (e == .finalOverpayment)],
      [traceIf v.enforceDecision "Tax Court may order payment"]],
     List.replicate 4 [valueIf (e == .finalOverpayment) v.paidWithin],
     [[ok (prior .pending)],
      [ok (prior .deniedButSuitPossible)],
      [ok (prior .timelySuitClosed)],
      [ok (courtThreeYears x notice)],
      [traceIf true "No review of §6402 credit here"],
      [checkIf true "505(a) of title 11 of the United States Code"],
      [checkIf true "7430"]]]

def deemedReceiptRows (x : RecoverableTax) : TradeRows :=
  let v := refundWindow x
  let c := x.base
  let day := c.claimOrAgencyAllowance
  let give (b : Bool) := valueIf b v.maximum
  let date (d : Option California.Date) := dateIf d.isSome (d.getD day)
  let paid (k : Remedy.Kind) := date ((c.deposits.find? (·.kind == k)).map (deemedPayment x true))

  List.flatten
    [[[date v.deemedReturn],
      [give true],
      [paid .wageWithholding],
      [paid .estimated],
      [paid .foreignWithheld]],
     List.replicate 3 [dateIf (x.returnClass == .chapterPayroll) (deemedDue x)],
     [[valueIf true c.designatedNextYear],
      [dateIf (x.returnClass == .quarterlyFuta) (deemedDue x)]]]

def refundReferencesRows (x : RecoverableTax) : TradeRows :=
  let v := refundWindow x
  let give (b : Bool) := valueIf b v.maximum

  [[give true],
   [checkIf true "547"],
   [checkIf true "6411"],
   [checkIf true "7508"],
   [checkIf true "6532(a)"],
   [checkIf true "860"]]

def refundLimitationsCalcRule (k : String) (x : RecoverableTax) : Option (Resolution RecoveryLimit) := do
  guard (["US:6511","US:6512","US:6513","US:6515"].contains k)
  let r ← limitRecovery x
  return .onlyWhen true r r

theorem refundLimitationsCalc_exact (k : String) (x : RecoverableTax) (r : RecoveryLimit) :
    resolve (refundLimitationsCalcRule k) x = some r ↔ permits (refundLimitationsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RefundLimitationsQuestion where
  | refundLimitUS (facts : RecoverableTax)
  | adjudicatedRefund (facts : RecoverableTax)
  | deemedReceipt (facts : RecoverableTax)
  | refundReferences (facts : RecoverableTax)
  deriving Repr, ToJson, FromJson

def refundLimitationsPlan : RefundLimitationsQuestion → Plan TradeEffect
  | .refundLimitUS x => ⟨"US:6511",refundLimitUSRows x⟩
  | .adjudicatedRefund x => ⟨"US:6512",adjudicatedRefundRows x⟩
  | .deemedReceipt x => ⟨"US:6513",deemedReceiptRows x⟩
  | .refundReferences x => ⟨"US:6515",refundReferencesRows x⟩

abbrev refundLimitationsRule := readPlan refundLimitationsPlan
theorem refundLimitations_cases (k : String) (x : RefundLimitationsQuestion) (v : Judgments TradeEffect) :
    resolve (refundLimitationsRule k) x = some v ↔ permits (refundLimitationsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
