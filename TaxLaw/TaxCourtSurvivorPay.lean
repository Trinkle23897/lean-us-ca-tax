import TaxLaw.MarketEntries
import TaxLaw.JudicialPensions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive JudicialRecipient where
  | designated | spouse | child | parent | estate | kin
  deriving Repr, DecidableEq, ToJson, FromJson

structure DependentJudgeChild where
  alive : Bool
  unmarriedContinuous : Bool
  age : Nat
  continuingDisability : Bool
  deriving Repr, ToJson, FromJson
def paysChild (c : DependentJudgeChild) :=
  c.alive && c.unmarriedContinuous && (c.age < 18 || c.continuingDisability)
structure SurvivorFacts where
  member : JudicialService
  -- Applicable §7448(a) pay and highest consecutive three-year average
  -- (shorter career if applicable), excluding the statutory freeze period.
  payCents : Nat
  highestAverage : Nat
  serviceJudicialMonths : Nat
  electionAndWaiver : Bool
  coveredDeath : Bool
  finalDeductions : Bool
  congressionalMemberMonths : Nat := 0
  militaryCreditMonths : Nat := 0
  congressStaffMonths : Nat := 0
  otherCivilMonths : Nat := 0
  specialHistoricalDeath : Bool := false
  dutyDeathDetermination : Bool := false
  deemedEighteenMonthWithholding : Nat := 0
  qualifyingSpouseAtDeath : Bool := false
  marriedMonthsImmediatelyBefore : Nat := 0
  parentOfIssue : Bool := false
  spouseAlive : Bool := false
  remarriageAge : Option Nat := none
  overFifty : Bool := false
  hadEligibleChildAtDeath : Bool := false
  dependentChildren : List DependentJudgeChild := []
  unpaidDepositWithInterest : Nat := 0
  excludedUnpaidServiceFromInputs : Bool := false
  cumulativeIncreaseBp : Nat := 0
  benefitsChapter81 : Nat := 0
  entireFundPay : Nat := 0
  presentBenefits : Nat := 0
  futureDeductionsAndDeposits : Nat := 0
  fundBalance : Nat := 0
  creditsWithInterest : Nat := 0
  revocationOrNonretirementExit : Bool := false
  allTerminated : Bool := false
  noAnnuityClaim : Bool := false
  aggregatePaid : Nat := 0
  properlyClaimed : List JudicialRecipient := []
  accruedUnpaidAtTermination : Nat := 0
  executorOfAnnuitant : Bool := false
  protectedPayee : Bool := false
  closed : List California.Date := []
  deriving Repr, ToJson, FromJson
def civilian7448 (x : SurvivorFacts) :=
  x.serviceJudicialMonths+x.congressionalMemberMonths+x.congressStaffMonths+x.otherCivilMonths
def elected7448 (x : SurvivorFacts) := x.electionAndWaiver && !revokedPay x.member
def covered7448 (x : SurvivorFacts) :=
  x.coveredDeath && ((x.specialHistoricalDeath && civilian7448 x ≥ 60) ||
    (elected7448 x && !x.revocationOrNonretirementExit && x.finalDeductions &&
      (civilian7448 x ≥ 18 || x.dutyDeathDetermination)))
def spouseAtJudgeDeath (x : SurvivorFacts) :=
  x.qualifyingSpouseAtDeath && (x.marriedMonthsImmediatelyBefore ≥ 24 || x.parentOfIssue)

def spouseSurvives (x : SurvivorFacts) :=
  spouseAtJudgeDeath x && x.spouseAlive && x.remarriageAge.all (· ≥ 55)
def preferredServiceMonths (x : SurvivorFacts) :=
  x.serviceJudicialMonths+x.congressionalMemberMonths+min 60 x.militaryCreditMonths+min 180 x.congressStaffMonths
def residualServiceMonths (x : SurvivorFacts) := x.otherCivilMonths+(x.congressStaffMonths-180)
def spousalBase (x : SurvivorFacts) :=
  let rate := 150*preferredServiceMonths x+75*residualServiceMonths x
  let salary := x.highestAverage
  let limit := min (salary/2) (max (salary/4) (salary*rate/120000))
  limit - if x.excludedUnpaidServiceFromInputs then 0 else x.unpaidDepositWithInterest/10
def judicialChildRate (x : SurvivorFacts) (children : Nat) :=
  -- §7448(h)(3)(C) recomputes the child rate on the surviving spouse's death.
  let factor := if spouseAtJudgeDeath x && x.spouseAlive then 10 else 5
  if children == 0 then 0 else
    min (x.highestAverage/factor) (2*x.highestAverage/(factor*children))
def survivorIncrease (x : SurvivorFacts) (n : Nat) := n*(10000+x.cumulativeIncreaseBp)/10000
def firstClaimant (x : SurvivorFacts) :=
  [JudicialRecipient.designated,.spouse,.child,.parent,.estate,.kin].find? x.properlyClaimed.contains
structure Annuity7448 where
  withheld : Nat
  unfunded : Nat
  treasuryDeposit : Nat
  selfRefund : Nat
  covered : Bool
  spouseAnnual : Nat
  children : Nat
  eachAnnual : Nat
  oneTimeDeduction : Nat
  accountPayee : Option JudicialRecipient
  accountPayment : Nat
  accruedToEstateOrBeneficiaries : Nat
  nextMonthlyDue : Option California.Date
  deriving Repr, DecidableEq, ToJson
def annuity7448 (x : SurvivorFacts) : Annuity7448 :=
  let unfunded := x.presentBenefits-(x.futureDeductionsAndDeposits+x.fundBalance)
  let elected := elected7448 x
  let payBack := elected && x.revocationOrNonretirementExit
  let covered := covered7448 x
  let spouse := covered && spouseSurvives x
  let children := if covered then (x.dependentChildren.filter paysChild).length else 0
  let eachChild := survivorIncrease x (judicialChildRate x children)
  let pays := spouse && (x.overFifty || x.hadEligibleChildAtDeath)
  let base := if pays then survivorIncrease x (spousalBase x) else 0
  let reduced := if x.dutyDeathDetermination then
    min base (salaryRate x.member - (x.benefitsChapter81+eachChild*children)) else base
  let survivors := covered && (spouseAtJudgeDeath x || x.hadEligibleChildAtDeath || children > 0)
  let residual := if !elected || !x.coveredDeath || payBack then 0 else
    if civilian7448 x < 60 || !survivors || (x.allTerminated && x.noAnnuityClaim) then x.creditsWithInterest
    else if x.allTerminated then x.creditsWithInterest-x.aggregatePaid else 0
  let claimant := if residual > 0 then firstClaimant x else none
  let next := {Procedure.months x.member.asOf 1 with day := 1}
  ⟨if elected && !payBack then x.payCents*35/1000 else 0,unfunded,
   min unfunded (x.entireFundPay*11/100),if payBack then x.creditsWithInterest else 0,
   covered,reduced,children,eachChild,
   if covered && civilian7448 x < 18 then x.deemedEighteenMonthWithholding else 0,
   claimant,if claimant.isSome then residual else 0,x.accruedUnpaidAtTermination,
   if reduced+eachChild > 0 then Returns.following next x.closed else none⟩
def paySurvivors (x : SurvivorFacts) : Option Annuity7448 :=
  if x.member.asOf.valid then some (annuity7448 x) else none
def survivingJudgeFamily : SurvivorFacts :=
  { member := retiredJudge false,payCents := 24000000,highestAverage := 24000000,serviceJudicialMonths := 126,
    electionAndWaiver := true, coveredDeath := true,finalDeductions := true,qualifyingSpouseAtDeath := true,
    spouseAlive := true,marriedMonthsImmediatelyBefore := 24,hadEligibleChildAtDeath := true,
    dependentChildren := List.replicate 3 ⟨true,true,16,false⟩ }
theorem survivor_family_caps :
    (annuity7448 survivingJudgeFamily).spouseAnnual = 6000000 ∧
    (annuity7448 survivingJudgeFamily).eachAnnual = 1600000 ∧
    (annuity7448 {survivingJudgeFamily with spouseAlive := false}).eachAnnual = 3200000 :=
  by decide +kernel

theorem remarriage_ends_spousal_payment_before_fifty_five :
    let r := annuity7448 {survivingJudgeFamily with remarriageAge := some 54}
    r.spouseAnnual = 0 ∧ r.eachAnnual = 1600000 ∧
    (annuity7448 {survivingJudgeFamily with remarriageAge := some 55}).spouseAnnual = 6000000 :=
  by decide +kernel

def taxJudicialSurvivorsRows (x : SurvivorFacts) : TradeRows :=
  let z := annuity7448 x
  let e := elected7448 x
  let spouse := z.covered && spouseSurvives x
  let parentLives := spouseAtJudgeDeath x && x.spouseAlive
  let ok (b : Bool) := traceIf b "Applies"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let amt (n : Nat) := pay true n
  let priority (i : JudicialRecipient) := pay (z.accountPayee == some i) z.accountPayment

  List.flatten
    [[[ok e],
      [ok e],
      [ok (!x.member.special)],
      [ok x.member.chief],
      [pay (!x.member.special) x.payCents],
      [ok x.member.special],
      [pay x.member.special x.payCents],
      [amt x.fundBalance],
      [ok spouse],
      [countIf true z.children],
      [ok x.dutyDeathDetermination],
      [ok (e && !x.member.special)],
      [ok (e && x.member.special)],
      [amt z.withheld],
      [amt z.treasuryDeposit],
      [amt (x.entireFundPay*11/100)],
      [amt z.unfunded],
      [amt x.presentBenefits],
      [amt (x.futureDeductionsAndDeposits+x.fundBalance)],
      [amt x.futureDeductionsAndDeposits],
      [amt x.fundBalance],
      [traceIf true "Treasury funding outside individual accounts"],
      [pay (!x.excludedUnpaidServiceFromInputs) (x.unpaidDepositWithInterest/10), checkIf e "3% annual December compounding, mandatory-service exclusions"],
      [checkIf true "Treasury obligations and reinvestment"],
      [pay e x.creditsWithInterest],
      [amt z.selfRefund],
      [pay (spouse && !x.hadEligibleChildAtDeath && x.overFifty) z.spouseAnnual],
      [pay (spouse && x.hadEligibleChildAtDeath) z.spouseAnnual],
      [pay parentLives z.eachAnnual],
      [pay parentLives z.eachAnnual]],
     List.replicate 3 [pay (!parentLives) z.eachAnnual],
     [[ok z.covered],
      [ok (z.covered && civilian7448 x ≥ 18)],
      [ok (z.covered && civilian7448 x < 18 && x.dutyDeathDetermination)],
      [ok (!x.spouseAlive || x.remarriageAge.any (· < 55))],
      [countIf true z.children],
      [ok (x.dependentChildren.any (fun c => c.age ≥ 18 && !c.continuingDisability))],
      [ok (x.dependentChildren.any (fun c => !c.unmarriedContinuous))],
      [ok (x.dependentChildren.any (fun c => !c.alive))],
      [ok (x.dependentChildren.any (fun c => c.continuingDisability && paysChild c))],
      [pay (spouseAtJudgeDeath x && !x.spouseAlive) z.eachAnnual],
      [pay (z.children < x.dependentChildren.length) z.eachAnnual],
      [amt z.oneTimeDeduction],
      [checkIf true "Chief judge dependency and disability findings"],
      [ok x.dutyDeathDetermination],
      [pay x.coveredDeath z.accountPayment],
      [pay x.coveredDeath z.accountPayment],
      [ok (x.allTerminated && x.noAnnuityClaim)],
      [amt z.accountPayment],
      [priority .designated],
      [priority .spouse],
      [priority .child],
      [priority .parent],
      [priority .estate],
      [priority .kin],
      [checkIf z.accountPayee.isSome "Status at vesting"],
      [pay x.allTerminated z.accountPayment],
      [amt z.accruedToEstateOrBeneficiaries],
      [pay x.executorOfAnnuitant z.accruedToEstateOrBeneficiaries],
      [pay (!x.executorOfAnnuitant) z.accruedToEstateOrBeneficiaries],
      [checkIf x.protectedPayee "Guardian or proper representative"],
      [dateIf z.nextMonthlyDue.isSome (z.nextMonthlyDue.getD x.member.asOf)],
      [pay spouse z.spouseAnnual],
      [pay spouse z.spouseAnnual],
      [pay spouse (x.highestAverage*15/1000)],
      [pay (civilian7448 x ≥ 36) x.highestAverage],
      [pay (civilian7448 x < 36) x.highestAverage],
      [countIf true (preferredServiceMonths x)],
      [countIf true x.serviceJudicialMonths],
      [countIf true x.congressionalMemberMonths],
      [countIf true (min 60 x.militaryCreditMonths)],
      [countIf true (min 180 x.congressStaffMonths)],
      [countIf true (residualServiceMonths x)],
      [amt (spousalBase x)],
      [countIf true (preferredServiceMonths x+residualServiceMonths x)],
      [checkIf spouse "Other annuity may coexist without double service credit"],
      [traceIf true "Annual estimates to President"],
      [ok x.specialHistoricalDeath],
      [ok x.electionAndWaiver],
      [countIf true x.cumulativeIncreaseBp],
      [checkIf true "Appropriation authority"],
      [pay x.dutyDeathDetermination z.spouseAnnual]]]

def judgeSurvivorsCalcRule (k : String) (x : SurvivorFacts) : Option (Resolution Annuity7448) := do
  guard (["US:7448"].contains k)
  let r ← paySurvivors x
  return .onlyWhen true r r

theorem judgeSurvivorsCalc_exact (k : String) (x : SurvivorFacts) (r : Annuity7448) :
    resolve (judgeSurvivorsCalcRule k) x = some r ↔ permits (judgeSurvivorsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive JudgeSurvivorsQuestion where
  | taxJudicialSurvivors (facts : SurvivorFacts)
  deriving Repr, ToJson, FromJson

def judgeSurvivorsPlan : JudgeSurvivorsQuestion → Plan TradeEffect
  | .taxJudicialSurvivors x => ⟨"US:7448",taxJudicialSurvivorsRows x⟩

abbrev judgeSurvivorsRule := readPlan judgeSurvivorsPlan
theorem judgeSurvivors_cases (k : String) (x : JudgeSurvivorsQuestion) (v : Judgments TradeEffect) :
    resolve (judgeSurvivorsRule k) x = some v ↔ permits (judgeSurvivorsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
