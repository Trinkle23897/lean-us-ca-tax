import TaxLaw.ReviewFederalBasics
import TaxLaw.TaxCourtSurvivorPay

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (JudicialService judicialCompensation retiredJudge SurvivorFacts
  elected7448 covered7448 spouseSurvives annuity7448 survivingJudgeFamily)

structure PayElection where
  filed : Date
  writtenRevocationFiledOPM : Option Date
  firstAccrualAbsentRevocation : Date
  deriving Repr, ToJson, FromJson

def revoked (e : PayElection) : Option Bool := do
  guard (e.filed.valid && e.firstAccrualAbsentRevocation.valid &&
    e.writtenRevocationFiledOPM.all (fun d => d.valid && e.filed.stamp ≤ d.stamp))
  return e.writtenRevocationFiledOPM.any (fun d => d.stamp < e.firstAccrualAbsentRevocation.stamp)

def electionTerms (x : PayElection) : Findings :=
  withFact "Election, OPM filing and first day of pay or substitute compensation" (revoked x) fun b =>
    [test "Revocation under §7447(i)" b,
     exceptWhen true b (.barred "Revoke retired pay election once made"),
     whenTrue b (.duty "OPM transmits notice to chief judge. Undo retired-pay and §7448 elections"),
     whenTrue b (.duty "Return survivor account with 3% interest compounded December 31"),
     whenTrue b (.reference "US:7447/i/3")]

def pensionElectionExample : PayElection := ⟨⟨2024,6,1⟩,some ⟨2024,12,31⟩,⟨2025,1,1⟩⟩
def pensionElection : Rule := follow "Retired pay election and revocation dates"
  electionTerms pensionElectionExample

theorem first_accrual_day_too_late :
    revoked pensionElectionExample = some true ∧
    revoked {pensionElectionExample with writtenRevocationFiledOPM := some ⟨2025,1,1⟩} = some false :=
  by decide +kernel

/-- One interest-bearing tranche. A slice ends at December 31 or the valuation
    date. Partial-year fractions come from the service record. -/
structure YearFraction where
  numerator : Nat
  denominator : Nat
  deriving Repr, ToJson, FromJson

def yearFraction (q : YearFraction) : Option Rat := do
  guard (0 < q.denominator && q.numerator ≤ q.denominator)
  return (q.numerator : Rat) / q.denominator

def amountsInCents (r : Rat) := give (.ratio r.num r.den)

inductive RetirementPlan where
  | csrs | fers
  deriving Repr, ToJson, FromJson, DecidableEq

structure InterestYear where
  year : Nat
  wholeMonths : Nat
  priorFiscalYearFundYieldPPM : Option Nat
  deriving Repr, ToJson, FromJson

structure CivilCredit where
  plan : RetirementPlan
  statutoryDeductionsOrDepositsCents : Nat
  refundsOfThisTrancheCents : Nat
  serviceMonths : Nat
  fractionalServiceMonth : Bool
  separatedOrTransferredOutBeforeFiveYears : Bool
  yearsThroughApplicableCutoff : List InterestYear
  deriving Repr, ToJson, FromJson

def creditRate (x : CivilCredit) (y : InterestYear) :=
  match x.plan with
  | .fers => y.priorFiscalYearFundYieldPPM
  | .csrs => some (if y.year ≤ 1947 then 40000
    else if y.year ≤ 1956 || (x.separatedOrTransferredOutBeforeFiveYears && x.serviceMonths < 60)
      then 30000 else 0)

def consecutiveYears : List Nat → Bool
  | [] | [_] => true
  | a::b::rest => b == a+1 && consecutiveYears (b::rest)

def civilCreditAmount (x : CivilCredit) : Option Rat := do
  guard (x.refundsOfThisTrancheCents ≤ x.statutoryDeductionsOrDepositsCents)
  let principal := x.statutoryDeductionsOrDepositsCents - x.refundsOfThisTrancheCents
  if x.serviceMonths < 12 || (x.serviceMonths == 12 && !x.fractionalServiceMonth) || principal == 0 then
    return (principal : Rat)
  guard (consecutiveYears (x.yearsThroughApplicableCutoff.map (·.year)))
  x.yearsThroughApplicableCutoff.foldlM (fun amount y => do
    guard (0 < y.wholeMonths && y.wholeMonths ≤ 12)
    let ppm ← creditRate x y
    return amount * (1 + (ppm : Rat)*y.wholeMonths/12000000)) (principal : Rat)

def creditExample : CivilCredit :=
  ⟨.csrs,1050000,50000,24,false,true,[⟨2023,12,none⟩,⟨2024,12,none⟩]⟩

def opmTerms (activeElection application : Bool) (items : List CivilCredit) : Findings :=
  if !(activeElection && application) then [whenTrue false (.duty "Pay lump-sum credit")]
  else [give (.duty "Pay applicant the unrefunded CSRS and FERS lump-sum credit")] ++
    withFact "Deductions, deposits, refunds, whole months and FERS Fund yields"
      (items.mapM civilCreditAmount) (fun credits => [amountsInCents credits.sum])

def civilLumpSum : Rule := follow "Active election, OPM application and unrefunded service tranches"
  (fun (e,a,items) => opmTerms e a items) (true,true,[creditExample])

theorem separate_csrs_and_fers_interest :
    civilCreditAmount creditExample = some 1060900 ∧
    civilCreditAmount {creditExample with serviceMonths := 12} = some 1000000 ∧
    civilCreditAmount {creditExample with plan := .fers} = none := by decide +kernel

structure SpecialRetirement where
  service : JudicialService
  permanentlyDisabled : Bool
  retiringVoluntarily : Bool
  chiefFindsUnableToDischargeDuties : Bool
  chiefFindsAdditionalJudgeNecessary : Bool
  deriving Repr, ToJson, FromJson

def chiefDeclares (x : SpecialRetirement) :=
  x.service.special && x.permanentlyDisabled && !x.retiringVoluntarily &&
    x.chiefFindsUnableToDischargeDuties && x.chiefFindsAdditionalJudgeNecessary

def specialPay (x : SpecialRetirement) : Option BusinessCreditsLaw.JudicialPay := do
  let disabledExit := x.permanentlyDisabled && (x.retiringVoluntarily || chiefDeclares x)
  guard (x.service.special && (!x.service.byDisability || x.permanentlyDisabled))
  guard (!x.permanentlyDisabled || disabledExit || x.service.salaryStopped.isNone)
  judicialCompensation {x.service with byDisability := disabledExit}

def specialTerms (x : SpecialRetirement) : Findings :=
  if !x.service.special then [whenTrue false (.reference "US:7447A/f")]
  else
    [whenTrue x.permanentlyDisabled (.duty "Special trial judge certifies disability in writing to chief judge"),
     whenTrue (chiefDeclares x) (.duty "Chief judge declares retirement"),
     give (.reference "US:7447/f"),give (.reference "US:7447/g"),
     give (.reference "US:7447/h/2"),give (.reference "US:7447/i"),give (.reference "US:7447/j")] ++
    withFact "Service and election dates, disability findings and voluntary or declared retirement" (specialPay x) fun p =>
      [test "Pay election active" p.elected,test "Forfeiture under §7447(f)" p.forfeited,
       give (.units "Annual retired pay in cents" p.retiredRateCents),
       give (.units "Thrift account lump sum in cents" p.lumpThrift)]

def disabilityCase : SpecialRetirement := ⟨retiredJudge true,true,false,true,true⟩
def specialRetirement : Rule := follow "Special trial judge service and disability findings"
  specialTerms disabilityCase

theorem chief_needs_both_findings :
    chiefDeclares disabilityCase ∧
    chiefDeclares {disabilityCase with chiefFindsAdditionalJudgeNecessary := false} = false ∧
    chiefDeclares {disabilityCase with retiringVoluntarily := true} = false := by decide +kernel

theorem disability_rate_at_ten_years :
    let q := disabilityCase
    (specialPay q).map (·.retiredRateCents) = some 23220000 ∧
    (specialPay {q with service := {q.service with serviceMonths := 119}}).map
      (·.retiredRateCents) = some 11610000 ∧
    (specialPay {q with service := {q.service with serviceMonths := 120}}).map
      (·.retiredRateCents) = some 23220000 ∧
    (specialPay {q with service := {q.service with salaryStopped := none}}).map
      (·.retiredRateCents) = some 0 :=
  by decide +kernel

inductive FundService where
  | judge | memberOfCongress | otherCreditEligibleCivilian | honorableMilitary | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure SurvivorTranche where
  service : FundService
  payCents : Nat
  actualCivilServiceDeductionsForYear : Bool
  accruedYearFractions : List YearFraction
  deriving Repr, ToJson, FromJson

def depositValue (x : SurvivorTranche) : Option Rat := do
  if x.actualCivilServiceDeductionsForYear || x.service == .honorableMilitary || x.service == .other then
    return 0
  let fractions ← x.accruedYearFractions.mapM yearFraction
  guard ((fractions.drop 1).dropLast.all (· == 1))
  let principal := (x.payCents : Rat) * 35 / 1000
  return fractions.foldl (fun amount fraction => amount * (1 + fraction * 3 / 100)) principal

structure SurvivorAccount where
  survivorElection : Bool
  serviceWithUnpaidDeposit : List SurvivorTranche
  valuationAtDeath : Bool
  spouseExcludesUnpaidService : Bool
  stillServing : Bool
  deriving Repr, ToJson, FromJson

def survivorAccountTerms (x : SurvivorAccount) : Findings :=
  if !x.survivorElection then [whenTrue false (.duty "Deposit under §7448(d)")]
  else withFact "Accrual fractions through December 31 each year and final valuation day"
    (x.serviceWithUnpaidDeposit.mapM depositValue) fun values =>
      let due := values.sum
      let excluded := x.valuationAtDeath && x.spouseExcludesUnpaidService
      let reduction := if excluded then 0 else due/10
      [amountsInCents due,
       whenTrue (x.stillServing && !x.valuationAtDeath)
         (.right "Elect installments on terms determined by chief judge"),
       exceptWhen x.valuationAtDeath excluded (.duty "Credit service despite missing deposits"),
       whenTrue x.valuationAtDeath (.ratio reduction.num reduction.den),
       whenTrue excluded (.duty "Eliminate elected unpaid service from §7448(n) credit")]

def twoYearDeposit : SurvivorTranche := ⟨.judge,20000000,false,[⟨1,1⟩,⟨1,1⟩]⟩
def survivorDeposits : Rule := follow "Unpaid service tranches, annual accrual fractions and spouse election"
  survivorAccountTerms ⟨true,[twoYearDeposit],true,false,false⟩

theorem annual_compounding_and_civil_deductions :
    depositValue twoYearDeposit = some 742630 ∧
    depositValue {twoYearDeposit with actualCivilServiceDeductionsForYear := true} = some 0 ∧
    depositValue {twoYearDeposit with accruedYearFractions := [⟨1,0⟩]} = none := by decide +kernel

inductive Investment where
  | interestBearingUnitedStatesSecurity | federalFarmLoanBond | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure SurvivorFund where
  balanceCents : Nat
  immediatelyRequiredInTreasuryJudgmentCents : Nat
  proposedCents : Nat
  proposedInvestment : Investment
  incomeFromAuthorizedInvestmentsCents : Nat
  necessaryAdditionalFundsCents : Nat
  otherwiseUnappropriatedTreasuryCents : Nat
  deriving Repr, ToJson, FromJson

def surplus (x : SurvivorFund) := x.balanceCents - x.immediatelyRequiredInTreasuryJudgmentCents
def mayInvest (x : SurvivorFund) := x.proposedInvestment != .other && x.proposedCents ≤ surplus x
def availableAppropriation (x : SurvivorFund) :=
  min x.necessaryAdditionalFundsCents x.otherwiseUnappropriatedTreasuryCents

def survivorFund (appropriation : Bool) : Rule :=
  follow "Annuity fund, immediate liabilities, investments and unappropriated Treasury money"
    (fun x => if appropriation then
      [give (.units "Maximum available for authorized appropriation, cents" (availableAppropriation x)),
       whenTrue (availableAppropriation x > 0) (.right "Appropriate necessary funds")]
    else
      [whenTrue (surplus x > 0) (.duty "Treasury invests surplus in authorized securities from time to time"),
       test "Authorized investment within surplus" (mayInvest x),
       give (.units "Surplus cents" (surplus x)),
       give (.units "Investment income credited to survivor fund, cents" x.incomeFromAuthorizedInvestmentsCents)])
    ⟨500000,350000,150000,.federalFarmLoanBond,3000,200000,80000⟩

theorem funding_limits (x : SurvivorFund) :
    availableAppropriation x ≤ x.otherwiseUnappropriatedTreasuryCents ∧
    (x.proposedCents > surplus x → mayInvest x = false) := by
  constructor
  · exact Nat.min_le_right _ _
  · intro h
    simp [mayInvest,Nat.not_le.mpr h]

structure ChildExamination where
  dependentChildApplicantOrAnnuitant : Bool
  chiefJudgeDeemsExamNecessary : Bool
  ordered : Bool
  submitted : Bool
  deriving Repr, ToJson, FromJson

def suspensionPossible (x : ChildExamination) :=
  x.dependentChildApplicantOrAnnuitant && x.chiefJudgeDeemsExamNecessary && x.ordered && !x.submitted

def examinationAuthority : Rule := follow "Child's status, need for exam, order and attendance"
  (fun x : ChildExamination =>
    [give (.duty "Chief judge determines dependency and disability, subject only to final Tax Court review"),
     whenTrue (x.dependentChildApplicantOrAnnuitant && x.chiefJudgeDeemsExamNecessary)
       (.right "Order necessary medical or other examination"),
     whenTrue (suspensionPossible x) (.right "Suspend or deny the child's annuity")])
  ⟨true,true,true,false⟩

theorem exam_order_required (x : ChildExamination) (h : x.ordered = false ∨ x.submitted = true) :
    suspensionPossible x = false := by rcases h with h|h <;> simp [suspensionPossible,h]

def otherService (creditedHere creditedElsewhere : List Nat) :=
  creditedElsewhere.eraseDups.filter (fun period => !creditedHere.contains period)

def concurrentAnnuities : Rule :=
  follow "Surviving spouse entitlement and unique service period identifiers under each law"
    (fun (x,other,here,there) =>
      let eligible := covered7448 x && spouseSurvives x && (x.overFifty || x.hadEligibleChildAtDeath)
      [whenTrue (eligible && other) (.right "Receive both annuities"),
       whenTrue eligible (.cents (annuity7448 x).spouseAnnual),
       whenTrue (eligible && other) (.units "Non-overlapping periods creditable to other annuity"
         (otherService here there).length)])
    (survivingJudgeFamily,true,[1,2,3],[2,3,4])

theorem other_annuity_excludes_duplicate_periods :
    otherService [1,2] [2,3,3,4] = [3,4] ∧ otherService [4] [4,4] = [] :=
  by decide +kernel

end TaxLaw.ReviewFederal
