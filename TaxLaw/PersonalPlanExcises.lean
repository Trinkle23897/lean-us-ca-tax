import TaxLaw.MarketEntries
import TaxLaw.RequiredDraws
import TaxLaw.RothDeposit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive SavingsKind where
  | traditional | iraAnnuity | custodial403b | archer | coverdell | roth | hsa | able
  deriving Repr, BEq, ToJson, FromJson

-- Dollar sums for one individual's compatible accounts. Excluded amount
-- fields must be disjoint. For custodial accounts use aggregate prior §72(e).
structure SavingsOverage where
  kind : SavingsKind
  contribution : Nat
  allowable : Nat
  closingValue : Nat
  priorExcess : Nat := 0
  allowableOtherLimit415 : Option Nat := none
  taxableOrEligibleDistributions : Nat := 0
  additional408d5 : Nat := 0
  otherIRAContributions : Nat := 0
  qualifiedRollovers : Nat := 0
  timelyCorrectiveReturns : Nat := 0
  designated408oOrEndowmentInsurance : Nat := 0
  qualified530ARollover : Nat := 0
  taxYear : Nat := 2025
  deriving Repr, ToJson, FromJson

def traditionalKind (k : SavingsKind) := k == .traditional || k == .iraAnnuity
def depositLimit4973 (x : SavingsOverage) :=
  match x.kind with
  | .coverdell => min 2000 x.allowable
  | .custodial403b => min (x.allowableOtherLimit415.getD x.allowable) x.allowable
  | _ => x.allowable

def contribution4973 (x : SavingsOverage) :=
  x.contribution - x.qualifiedRollovers -
    (if x.kind == .custodial403b then 0 else x.timelyCorrectiveReturns) -
    (if traditionalKind x.kind then x.designated408oOrEndowmentInsurance else 0) -
    (if x.kind == .able && x.taxYear ≥ 2026 then x.qualified530ARollover else 0)

def room4973 (x : SavingsOverage) :=
  depositLimit4973 x - contribution4973 x -
    (if traditionalKind x.kind || x.kind == .roth then x.otherIRAContributions else 0)

def tax4973 (x : SavingsOverage) : Retirement.Carried :=
  Retirement.excessIRA (contribution4973 x) (depositLimit4973 x)
    (if x.kind == .able then 0 else x.priorExcess)
    (x.taxableOrEligibleDistributions + if traditionalKind x.kind then x.additional408d5 else 0)
    (room4973 x) x.closingValue

def excessAccountsRows (x : SavingsOverage) : TradeRows :=
  let k := x.kind
  let a := tax4973 x
  let over := a.excessTotal
  let carry := a.excessTotal-a.excessCurrent
  let trad := traditionalKind k
  let eligible (b : Bool) := valueIf b over
  let amount (t : SavingsKind) (v : Nat) := valueIf (k == t) v
  let room := room4973 x
  let entered := contribution4973 x
  let distr := x.taxableOrEligibleDistributions
  let returned := x.timelyCorrectiveReturns
  let lim := depositLimit4973 x

  [[eligible true],
   [eligible (k == .traditional || k == .roth)],
   [eligible (k == .archer)],
   [eligible (k == .iraAnnuity || k == .custodial403b)],
   [eligible (k == .coverdell)],
   [eligible (k == .hsa)],
   [eligible (k == .able)],
   [valueIf true a.federalExcise, valueIf true a.chargeable],
   [eligible trad],
   [valueIf trad a.excessCurrent],
   [valueIf trad entered],
   [valueIf trad lim],
   [valueIf trad carry],
   [valueIf trad distr],
   [valueIf trad x.additional408d5],
   [valueIf trad room],
   [valueIf trad returned, checkIf trad "Use 219 limit before active-participant phaseout"],
   [amount .custodial403b over],
   [amount .custodial403b a.excessCurrent],
   [amount .custodial403b carry],
   [amount .custodial403b room],
   [amount .custodial403b distr],
   [amount .archer over],
   [amount .archer a.excessCurrent],
   [amount .archer carry],
   [amount .archer distr],
   [amount .archer room],
   [amount .archer lim],
   [amount .archer entered],
   [amount .archer returned],
   [amount .coverdell over],
   [amount .coverdell over],
   [amount .coverdell a.excessCurrent],
   [amount .coverdell carry],
   [amount .coverdell distr],
   [amount .coverdell room],
   [amount .coverdell (x.contribution - entered)],
   [amount .coverdell returned],
   [amount .coverdell x.qualifiedRollovers],
   [amount .roth over],
   [amount .roth a.excessCurrent],
   [amount .roth entered],
   [amount .roth lim],
   [amount .roth carry],
   [amount .roth distr],
   [amount .roth room],
   [amount .roth returned],
   [amount .hsa over],
   [amount .hsa a.excessCurrent],
   [amount .hsa carry],
   [amount .hsa distr],
   [amount .hsa room],
   [amount .hsa lim],
   [amount .hsa entered],
   [amount .hsa returned],
   [amount .able over],
   [amount .able over],
   [amount .able returned]]


inductive RetirementForm where
  | trust401 | plan403a | annuity403b | account408 | annuity408 | sep | simplePlan | plan501c18
  | previouslyDetermined | outside
  deriving Repr, BEq, ToJson, FromJson

structure MissedRMD where
  kind : RetirementForm
  requiredCents : Nat
  actualCents : Nat
  correction : Retirement.Correction
  deriving Repr, ToJson, FromJson

def rmdPlan (x : MissedRMD) := x.kind != .outside && x.kind != .plan501c18
def rmdShort (x : MissedRMD) := if rmdPlan x then x.requiredCents-x.actualCents else 0
def rmdTax (x : MissedRMD) := Retirement.levy4974 x.correction (rmdShort x)

def missedDrawsRows (x : MissedRMD) : TradeRows :=
  let y := x.correction
  let base := rmdShort x
  let q := rmdPlan x
  let eligible (r : RetirementForm) := ratioIf (x.kind == r) base 100
  let reduced := base > 0 && Retirement.healed y base
  let deadline := Retirement.closes y

  [[valueIf q (rmdTax x)],
   [ratioIf q x.requiredCents 100],
   [ratioIf q base 100],
   [eligible .trust401],
   [eligible .plan403a],
   [eligible .annuity403b],
   [ratioIf (x.kind == .account408 || x.kind == .sep || x.kind == .simplePlan) base 100],
   [eligible .annuity408],
   [eligible .previouslyDetermined]] ++
  List.replicate 4 [valueIf (q && y.reasonableErrorStepsAndFullWaiverGranted) 0] ++
  [[traceIf reduced "Correction complete"],
   [ratioIf (q && Retirement.inWindow y y.samePlanCorrectedOn) y.amountCorrectedCents 100],
   [traceIf (q && Retirement.inWindow y y.reducedReturnSubmitted) "Reduced return submitted"],
   [ratioIf (reduced && !y.reasonableErrorStepsAndFullWaiverGranted) 10 100],
   [dateIf q deadline],
   [dateIf (q && y.deficiencyNotice == some deadline) deadline],
   [dateIf (q && y.assessment == some deadline) deadline],
   [dateIf (q && deadline.stamp == 20271231) deadline]]


structure AccountExcises where
  ira : Option Retirement.Deposit := none
  otherSavings : List SavingsOverage := []
  missed : List MissedRMD := []
  deriving Repr, ToJson, FromJson

def combinedAccountTax (x : AccountExcises) : Option Nat := do
  let iraTax ← match x.ira with
    | none => some 0
    | some v => (Retirement.deposits v).toOption.map Retirement.AccountCaps.totalFederal
  guard (x.otherSavings.all (fun a => a.taxYear == 2025 &&
    !(x.ira.isSome && (traditionalKind a.kind || a.kind == .roth))))
  guard (x.missed.all (fun a =>
    [a.correction.assessment, a.correction.deficiencyNotice, a.correction.samePlanCorrectedOn,
      a.correction.reducedReturnSubmitted].all (fun d => d.isNone || d.any (fun z => z.valid))))
  return iraTax + (x.otherSavings.map (fun a => (tax4973 a).federalExcise)).sum +
    (x.missed.map rmdTax).sum

def hsaExcess : SavingsOverage :=
  {kind := .hsa, contribution := 5300, allowable := 4300, closingValue := 500}
def correctedRmd (day : Nat) : MissedRMD :=
  ⟨.account408,Retirement.annualRequired 73 [2650000],0,
   {samePlanCorrectedOn := some ⟨2026,8,1⟩, amountCorrectedCents := 100000,
    deficiencyNotice := some ⟨2026,8,30⟩, reducedReturnSubmitted := some ⟨2026,8,day⟩}⟩
def savingsCharges : AccountExcises := {otherSavings := [hsaExcess], missed := [correctedRmd 30]}

theorem overage_never_exceeds_value (x : SavingsOverage) :
    (tax4973 x).chargeable ≤ x.closingValue := Nat.min_le_right _ _
theorem correction_at_notice :
    rmdTax (correctedRmd 30) = 100 ∧ rmdTax (correctedRmd 31) = 250 ∧
    combinedAccountTax savingsCharges = some 130 := by decide +kernel


def annualAccountTaxCalcRule (k : String) (x : AccountExcises) : Option (Resolution Nat) := do
  guard (["US:4973","US:4974"].contains k)
  let r ← combinedAccountTax x
  return .onlyWhen true r r

theorem annualAccountTaxCalc_exact (k : String) (x : AccountExcises) (r : Nat) :
    resolve (annualAccountTaxCalcRule k) x = some r ↔ permits (annualAccountTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PersonalPlanQuestion where
  | excessAccounts (facts : SavingsOverage)
  | missedDraws (facts : MissedRMD)
  deriving Repr, ToJson, FromJson

def annualAccountTaxPlan : PersonalPlanQuestion → Plan TradeEffect
  | .excessAccounts x => ⟨"US:4973",excessAccountsRows x⟩
  | .missedDraws x => ⟨"US:4974",missedDrawsRows x⟩

abbrev annualAccountTaxRule := readPlan annualAccountTaxPlan
theorem annualAccountTax_cases (k : String) (x : PersonalPlanQuestion) (v : Judgments TradeEffect) :
    resolve (annualAccountTaxRule k) x = some v ↔ permits (annualAccountTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
