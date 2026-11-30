import TaxLaw.MarketEntries
import TaxLaw.DatedPayments
import TaxLaw.AssessmentPeriod

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive CobraPayee where
  | multi | employer | issuer
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SaverAccount where
  | payroll | nonRothIra | roth | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DisregardSavings where
  | none | statutory | rollover | transfer
  deriving Repr, DecidableEq, ToJson, FromJson
structure CobraQuarter where
  periodStarts : California.Date
  filed : California.Date
  treatedFiled : California.Date
  eligible9501 : Bool
  multi : Bool
  irc : Bool
  erisa : Bool
  healthAct : Bool
  selfInsured : Bool
  governmental : Bool
  anticipatedApproved : Bool
  thirdParty : Bool
  unpaidPremiums : Nat
  overlappingWages : Nat
  medicareTax : Nat
  priorCredits : Nat
  takenAhead : Nat
  deriving Repr, ToJson, FromJson

structure MatchDistribution where
  received : California.Date
  dollars : Nat
  spouse : Bool
  jointReceiptYear : Bool
  eligibleSource : Bool
  exception : DisregardSavings
  deriving Repr, ToJson, FromJson

structure SaverBalance where
  earlyTaxableWith72tCents : Nat
  matchingCents : Nat
  yearEndCents : Nat
  additional72tCents : Nat
  restoredCents : Nat
  planRestorableCents : Nat
  originalIra : Bool
  restoringIra : Bool
  restoringEligiblePlan : Bool
  timelyRolloverEligible : Bool
  deriving Repr, ToJson, FromJson

structure MatchClaim where
  year : Nat
  age : Nat
  colaBasisPoints : Nat
  ira : Nat
  deferrals : Nat
  government457 : Nat
  voluntary : Nat
  includedPriorMatch : Nat
  territoryAddback : Nat
  contributionsAddback : Nat
  agi : Int
  dependent : Bool
  student : Bool
  unreleasedAlien : Bool
  joint : Bool
  surviving : Bool
  head : Bool
  smallCredit : Bool
  owns : Bool
  accepts : Bool
  designated : Bool
  filed : Bool
  account : SaverAccount
  extendedDue : California.Date
  received : List MatchDistribution
  early : SaverBalance
  erroneousCents : Nat
  returnedErrorByExtendedDue : Bool
  deriving Repr, ToJson, FromJson

structure PremiumReply where
  statutoryPayee : CobraPayee
  income : Nat
  credit : Nat
  refundable : Nat
  netUnpaid : Nat
  repay : Nat
  assessmentMinimum : California.Date
  deriving Repr, DecidableEq, ToJson, FromJson

structure MatchReply where
  jointThreshold : Nat
  withdrawals : Nat
  netDollars : Nat
  percent : Nat
  earnedCents : Nat
  vehicleCents : Nat
  returnCents : Nat
  earlyAddedCents : Nat
  errorUnderpaymentCents : Nat
  needsVehicle : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def arrearsCOBRA (x : CobraQuarter) : PremiumReply :=
  let qualifies := x.periodStarts.valid && 20210401 ≤ x.periodStarts.stamp &&
    x.periodStarts.stamp ≤ 20210930 && x.eligible9501
  let payee := if x.multi then CobraPayee.multi
    else if x.irc || x.erisa || x.healthAct || x.selfInsured then .employer else .issuer
  let earned := if qualifies then x.unpaidPremiums - x.overlappingWages else 0
  let credit := min earned (x.medicareTax - x.priorCredits)
  let starts := if x.filed.stamp ≥ x.treatedFiled.stamp then x.filed else x.treatedFiled
  ⟨payee,earned,credit,earned-credit,earned-x.takenAhead,x.takenAhead-earned,Procedure.months starts 60⟩

def inSaverPeriod (x : MatchClaim) (d : MatchDistribution) :=
  d.received.valid && x.year ≤ d.received.year+2 &&
    (d.received.year ≤ x.year || d.received.stamp < x.extendedDue.stamp) &&
    d.eligibleSource && (!d.spouse || (x.joint && d.jointReceiptYear))

def matchVehicle (x : MatchClaim) :=
  (x.account == .payroll || x.account == .nonRothIra) && x.owns && x.accepts && x.designated

def reinvestedMatch (s : SaverBalance) :=
  let paid := min s.restoredCents s.earlyTaxableWith72tCents
  if !s.timelyRolloverEligible then 0 else if s.restoringIra then paid
  else if s.restoringEligiblePlan then min paid s.planRestorableCents else 0

def matchClawback (s : SaverBalance) :=
  if s.earlyTaxableWith72tCents == 0 then 0
  else s.matchingCents - s.yearEndCents - s.additional72tCents - reinvestedMatch s

def matchFacts (x : MatchClaim) (withdrawals : Nat) : SpecialExcise.Saver :=
  let income := x.agi + (x.territoryAddback : Int) + (x.contributionsAddback : Int)
  let jointThreshold := if x.year ≤ 2027 then 41000
    else 41000+1000*((41*x.colaBasisPoints+5000)/10000)
  let filing := if x.joint || x.surviving then SpecialExcise.PaymentClass.jointOrSurviving
    else if x.head then .head else .other
  let net := x.ira+x.deferrals+x.government457+x.voluntary-x.includedPriorMatch-withdrawals
  ⟨x.year,x.age,x.dependent || x.student || x.unreleasedAlien,net,income,filing,
   jointThreshold,30000,x.smallCredit⟩

def savingAfterDistributions (x : MatchClaim) : MatchReply :=
  let subjects := x.received.filter (fun d => inSaverPeriod x d && d.exception == .none)
  let withdrawn := (subjects.map MatchDistribution.dollars).sum
  let facts := matchFacts x withdrawn
  let qualifies := SpecialExcise.qualifying facts
  let result := if qualifies then SpecialExcise.matchSavings facts else (0,false)
  let percent := if qualifies then (SpecialExcise.matchSavings { facts with eligibleNetPayments := 1 }).1 else 0
  let cash := if x.filed && result.2 then result.1 else 0
  let plan := if x.filed && !result.2 && matchVehicle x then result.1 else 0
  ⟨facts.indexedThresholdJoint,withdrawn,facts.eligibleNetPayments,percent,result.1,plan,cash,
   if x.year ≥ 2027 then matchClawback x.early else 0,
   if x.year ≥ 2027 then x.erroneousCents else 0,
   result.1 > 0 && !result.2 && !matchVehicle x⟩

inductive DatedGrantAnswer where
  | insurance (r : PremiumReply)
  | retirement (r : MatchReply)
  deriving Repr, DecidableEq, ToJson

def cobraGrant : CobraQuarter :=
  ⟨⟨2021,9,30⟩,⟨2021,10,20⟩,⟨2022,4,15⟩,true,false,false,true,false,false,false,true,false,1500,0,1000,100,300⟩

def planMatchClaim : MatchClaim :=
  ⟨2027,40,0,0,200,0,0,0,0,200,20400,
   false,false,false,false,false,false,true,true,true,true,true,.payroll,⟨2028,4,18⟩,[],
   ⟨0,0,0,0,0,0,false,false,false,false⟩,0,false⟩

theorem continuation_credit_closed :
    (arrearsCOBRA cobraGrant).refundable = 600 ∧
    (arrearsCOBRA { cobraGrant with periodStarts := ⟨2021,10,1⟩ }).income = 0 := by decide +kernel

theorem exactly_one_hundred_deposited :
    (savingAfterDistributions planMatchClaim).vehicleCents = 10000 ∧
    (savingAfterDistributions { planMatchClaim with deferrals := 199 }).returnCents = 9950 ∧
    (savingAfterDistributions { planMatchClaim with year := 2025 }).earnedCents = 0 := by decide +kernel

theorem restoring_does_not_exceed_original (s : SaverBalance) :
    reinvestedMatch s ≤ s.earlyTaxableWith72tCents := by
  unfold reinvestedMatch
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.min_le_right _ _
    · split
      · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      · exact Nat.zero_le _

def continuationPremiumValue (x : CobraQuarter) : DatedGrantAnswer :=
  .insurance (arrearsCOBRA x)

def depositedMatchValue (x : MatchClaim) : DatedGrantAnswer :=
  .retirement (savingAfterDistributions x)


def continuationPremiumRows (x : CobraQuarter) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let v := arrearsCOBRA x
  let yes := v.income > 0
  let employer := v.statutoryPayee == .employer

  List.flatten
    [[[val yes v.income],
      [ok yes],
      [ok (v.statutoryPayee == .multi)],
      [ok employer],
      [ok (employer && (x.irc || x.erisa || x.healthAct))],
      [ok (employer && x.irc)],
      [ok (employer && x.erisa)],
      [ok (employer && x.healthAct)],
      [ok (employer && x.selfInsured)],
      [ok employer],
      [ok (v.statutoryPayee == .issuer)],
      [val yes v.credit],
      [val yes v.refundable],
      [val yes x.takenAhead],
      [ok x.anticipatedApproved],
      [val yes v.refundable],
      [val (v.repay > 0) v.repay],
      [ok x.governmental],
      [val yes v.income, val (x.overlappingWages > 0) x.overlappingWages],
      [dateIf (x.filed.valid && x.treatedFiled.valid) v.assessmentMinimum],
      [dateIf x.filed.valid x.filed],
      [dateIf x.treatedFiled.valid x.treatedFiled]],
     List.replicate 3 [traceIf yes "Apply Treasury reporting and plan rules"],
     [[val yes x.takenAhead],
      [val yes v.netUnpaid],
      [checkIf x.thirdParty "Identify authorized third-party payor"]]]

def depositedMatchRows (x : MatchClaim) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let v := savingAfterDistributions x
  let f := matchFacts x v.withdrawals
  let scale := SpecialExcise.fraction4 f.filing
  let limit := v.jointThreshold*scale/4
  let yes := SpecialExcise.qualifying f
  let anyDist (p : MatchDistribution → Bool) := x.received.any (fun d => inSaverPeriod x d && p d)
  let plan := v.vehicleCents > 0
  let early := x.year ≥ 2027 && x.early.earlyTaxableWith72tCents > 0
  let restored := if early then reinvestedMatch x.early else 0
  let error := v.errorUnderpaymentCents > 0

  List.flatten
    [[[pay yes v.earnedCents],
      [pay plan v.vehicleCents, checkIf v.needsVehicle "Designate eligible vehicle"],
      [pay (v.returnCents > 0) v.returnCents],
      [countIf yes 50],
      [countIf yes 50],
      [countIf yes v.percent],
      [val yes (f.income.toNat - limit)],
      [valueIf yes f.income],
      [val yes limit],
      [val yes (7500*scale)],
      [countIf yes v.percent],
      [countIf yes scale],
      [val yes limit],
      [val yes (7500*scale)],
      [countIf yes scale],
      [val (scale == 3) limit],
      [val (scale == 2) limit],
      [ok yes],
      [ok yes],
      [ok (!yes)],
      [ok x.dependent],
      [ok x.student],
      [ok x.unreleasedAlien],
      [val yes v.netDollars],
      [val yes v.netDollars],
      [val yes x.ira],
      [val yes (x.deferrals+x.government457+x.voluntary)],
      [val yes x.deferrals],
      [val yes x.government457],
      [val yes x.voluntary],
      [val yes x.includedPriorMatch],
      [val yes v.withdrawals],
      [ok yes],
      [ok (anyDist (fun d => d.received.year == x.year))],
      [ok (anyDist (fun d => d.received.year < x.year))],
      [dateIf yes x.extendedDue],
      [ok (anyDist (fun d => d.exception != .none))],
      [ok (anyDist (fun d => d.exception == .statutory))],
      [ok (anyDist (fun d => d.exception == .rollover))],
      [ok (anyDist (fun d => d.exception == .transfer))],
      [ok (anyDist MatchDistribution.spouse)]],
     List.replicate 3 [ok (matchVehicle x)],
     [[ok (x.account == .payroll)],
      [ok (x.account == .payroll)],
      [ok (x.account != .roth)],
      [ok (x.account == .nonRothIra)],
      [ok x.owns],
      [ok x.accepts],
      [ok x.designated],
      [valueIf yes f.income],
      [val yes x.territoryAddback],
      [val yes x.contributionsAddback],
      [pay plan v.vehicleCents],
      [pay plan v.vehicleCents],
      [pay (plan && x.account == .payroll) v.vehicleCents],
      [pay (plan && x.account == .nonRothIra) v.vehicleCents],
      [traceIf plan "Disregard for listed contribution and testing limits"],
      [traceIf plan "Exclude from hardship availability"],
      [traceIf plan "Preserve qualification"],
      [pay error v.errorUnderpaymentCents]],
     List.replicate 3 [traceIf (error && x.returnedErrorByExtendedDue) "Timely correction distribution relief"],
     List.replicate 3 [traceIf (v.earnedCents > 0) "No specified refund offsets"],
     [[pay early v.earlyAddedCents]],
     List.replicate 4 [pay early x.early.earlyTaxableWith72tCents],
     [[pay early restored],
      [pay early restored],
      [pay (early && !x.early.restoringIra) x.early.planRestorableCents],
      [pay (restored > 0 && !x.early.originalIra) restored],
      [pay (restored > 0 && x.early.originalIra) restored],
      [traceIf early "Apply recapture coordination regulations"],
      [traceIf plan "Custodian treatment and reporting"],
      [val (x.year > 2027) v.jointThreshold],
      [ratioIf (x.year > 2027) (41000*x.colaBasisPoints) 10000],
      [ratioIf (x.year > 2027) (41000*x.colaBasisPoints) 10000],
      [val (x.year > 2027) v.jointThreshold]]]

inductive PeriodAwardsQuestion where
  | continuationPremium (facts : CobraQuarter)
  | depositedMatch (facts : MatchClaim)
  deriving Repr, ToJson, FromJson

def periodAwardsPlan : PeriodAwardsQuestion → Plan TradeEffect
  | .continuationPremium x => ⟨"US:6432",continuationPremiumRows x⟩
  | .depositedMatch x => ⟨"US:6433",depositedMatchRows x⟩

abbrev periodAwardsRule := readPlan periodAwardsPlan
theorem periodAwards_cases (k : String) (x : PeriodAwardsQuestion) (v : Judgments TradeEffect) :
    resolve (periodAwardsRule k) x = some v ↔ permits (periodAwardsRule k) x v :=
  prescribed_effect _ _ _

def periodAwardsAnswer (x : PeriodAwardsQuestion) :=
  some (match x with
    | .continuationPremium q => continuationPremiumValue q
    | .depositedMatch q => depositedMatchValue q)

def periodAwardsCalcRule (k : String) (x : PeriodAwardsQuestion) : Option (Resolution DatedGrantAnswer) := do
  let ok : Bool := match x with
    | .continuationPremium _ => k == "US:6432"
    | .depositedMatch _ => k == "US:6433"
  guard ok
  let r ← periodAwardsAnswer x
  return .onlyWhen true r r

theorem periodAwardsCalc_exact (k : String) (x : PeriodAwardsQuestion) (r : DatedGrantAnswer) :
    resolve (periodAwardsCalcRule k) x = some r ↔ permits (periodAwardsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
