import TaxLaw.BoundsOnDisallowance
import TaxLaw.InsuranceCorporationTax

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open BondLaw
open California (Date)

inductive PolicyOrigin where
  | unrelated
  | groupRisk
  | outsideRiskCededByAffiliate
  deriving Repr, FromJson, ToJson, DecidableEq
structure PremiumBand where
  premium : Reinsurance
  origin : PolicyOrigin
  deriving Repr, FromJson, ToJson
structure AnnualStatement where
  premiums : List PremiumBand
  reservesGroupAndTotal : Option (InsuranceRisk × InsuranceRisk)
  portfolio : Investments
  regAgainstManipulation : Bool := false
  regAgainstDistortion : Bool := false
  deriving Repr, FromJson, ToJson

def moneyOfFraction (v : QMoney) : Rat := (v.1 : Rat)/v.2
def bandValue (x : PremiumBand) : Option (PolicyOrigin × Rat) := do
  guard (x.origin != .outsideRiskCededByAffiliate || x.premium.directWritten == 0)
  let q ← countedPremium x.premium
  return (x.origin,moneyOfFraction q)
def premiumByOrigin (xs : List (PolicyOrigin × Rat)) (f : PolicyOrigin → Bool) :=
  ((xs.filter (fun x => f x.1)).map Prod.snd).sum

-- Put the weighted amounts over one denominator so that the
-- premium and risk ratios enter §24410 without dollar rounding.
def account24410 (x : AnnualStatement) : Option InsurerYear := do
  let xs ← x.premiums.mapM bandValue
  let total := premiumByOrigin xs (fun _ => true)
  let affiliates := premiumByOrigin xs (· != .unrelated)
  let outside := premiumByOrigin xs (· == .outsideRiskCededByAffiliate)
  guard (0 ≤ outside && outside ≤ affiliates && affiliates ≤ total &&
    (x.reservesGroupAndTotal.isSome || affiliates == outside))
  guard (x.portfolio.authorizedDeviationPreventingManipulationOrDistortion == 0 ||
    x.regAgainstManipulation || x.regAgainstDistortion)
  let earnings ← investments x.portfolio
  let t := total.num.toNat*affiliates.den*outside.den
  let a := affiliates.num.toNat*total.den*outside.den
  let b := outside.num.toNat*total.den*affiliates.den
  let scale := total.den*affiliates.den*outside.den
  let risks := x.reservesGroupAndTotal.map fun r => Members.mk t a b r.1 r.2
  let y := InsurerYear.mk t (earnings * scale) risks scale
  guard (reviewYear y)
  return y

structure CarrierHistory where
  carrierID : Nat
  periodsInExistence : Nat
  -- Ascending year numbers of the immediately preceding periods,
  -- classified using the carrier's adopted calendar or fiscal method.
  periods : List (Nat × AnnualStatement)
  regulatoryPeriodOrFinancialYear : Bool
  unchangedMethodOrWrittenFTBConsent : Bool
  deriving Repr, FromJson, ToJson

def statementHistory (year : Nat) (x : CarrierHistory) : Option Carrier := do
  let count := min 5 x.periodsInExistence
  guard (x.periods.map Prod.fst == List.range' (year-count) count)
  let ys ← x.periods.mapM (fun s => account24410 s.2)
  let carrier := Carrier.mk x.periodsInExistence ys x.regulatoryPeriodOrFinancialYear
    x.unchangedMethodOrWrittenFTBConsent
  guard (activeCarrier carrier)
  return carrier

-- For a group underwriting only financial guaranties, use the
-- unweighted averages after the related-risk adjustment. The common
-- multiplier leaves the related fraction unchanged.
def unweightedStatement (s : AnnualStatement) : AnnualStatement :=
  {s with premiums := s.premiums.map (fun r => {r with premium := {r.premium with classified := .ordinary}})}
def guarantiesOnly (s : AnnualStatement) :=
  s.premiums.all fun row => match row.premium.classified with | .guaranty .. => true | _ => false
def guarantySufficiency (year : Nat) (group : List CarrierHistory) : Option QMoney := do
  guard (!group.isEmpty && group.all (fun c => c.periods.all (fun y => guarantiesOnly y.2)))
  let hs ← group.mapM (fun c => statementHistory year
    {c with periods := c.periods.map (fun t => (t.1,unweightedStatement t.2))})
  let premium := averages hs true
  let earnings := averages hs false - premium
  guard (premium > 0 && earnings > 0)
  guarantyWeight (year,premium.num.toNat*earnings.den,earnings.num.toNat*premium.den)

def fitsGuaranty (required : QMoney) (x : AnnualStatement) :=
  x.premiums.all (fun r => (multiplier r.premium.classified).map EnterpriseLaw.reported == some required)

structure InsuranceLedger where
  first : Date
  last : Date
  group : List CarrierHistory
  payerID : Nat
  current : AnnualStatement
  group25105Complete : Bool
  -- Includes outside origination of assumed risks, nonduplicated
  -- portfolio exclusions, authorized factors and the specified RBC vintage.
  naicAndRegulatoryAdjustmentsSupported : Bool
  deriving Repr, FromJson, ToJson

def guarantyLedgerValid (x : InsuranceLedger) :=
  let years := x.current :: x.group.flatMap (fun c => c.periods.map Prod.snd)
  if years.all guarantiesOnly && years.any (fun y => !y.premiums.isEmpty) then
    (guarantySufficiency x.first.year x.group).any (fun k => years.all (fitsGuaranty k))
  else true

def insurerBook (x : InsuranceLedger) : Option (Insurers × InsurerYear) := do
  let ids := x.group.map (·.carrierID)
  guard (x.group25105Complete && x.naicAndRegulatoryAdjustmentsSupported && x.first.valid && x.last.valid &&
    x.first.stamp ≤ x.last.stamp && x.last.stamp < (Procedure.months x.first 12).stamp &&
    ids.contains x.payerID && decide ids.Nodup && guarantyLedgerValid x)
  let carriers ← x.group.mapM (statementHistory x.first.year)
  let group := Insurers.mk x.first.year carriers
  guard (computed group)
  let current ← account24410 x.current
  return (group,current)

structure InsurerReceipt where
  books : InsuranceLedger
  received : Date
  insurerXIII28 : Bool
  corporation : Bool
  directOrIndirectEachClass : List (Nat × Nat)
  amount : Nat
  historicalReturns : List FiledElection := []
  assessmentOrRefundOpen : Bool := false
  disputeOverDividendOrExpense : Bool := false
  dueAfterAct : Int := 0
  deriving Repr, FromJson, ToJson

def historicalInsurerYear (x : InsurerReceipt) : Transitory :=
  ⟨x.books.first.stamp,x.books.last.stamp,x.assessmentOrRefundOpen,
    x.disputeOverDividendOrExpense,x.dueAfterAct⟩

def filedForOldYears (x : InsurerReceipt) :=
  priorElection x.historicalReturns && (earlierYears (historicalInsurerYear x)).2.1

def statePaymentFromBooks (x : InsurerReceipt) : Option InsurerPayment := do
  let (firm,current) ← insurerBook x.books
  guard (x.received.valid && x.books.first.stamp ≤ x.received.stamp && x.received.stamp ≤ x.books.last.stamp)
  let p := InsurerPayment.mk firm (filedForOldYears x) x.insurerXIII28 x.corporation
    x.directOrIndirectEachClass current.groupRisks? x.amount
  guard (usablePayment p)
  return p

def amountsFromInsurer (x : InsurerReceipt) :=
  (statePaymentFromBooks x).bind (fun p => allowance24410 p p.dividend)
end TaxLaw.CorporateEarningsLaw
