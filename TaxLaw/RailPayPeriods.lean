import TaxLaw.RailLevies
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive RailOperator where
  | carrier | controlledService | receiver | jointAssociation | nationalUnion
  | localLodge | generalCommittee | excluded
  deriving Repr, DecidableEq, ToJson, FromJson

structure RailService where
  employer : RailOperator
  /-- Includes qualifying representatives' regular assistants. -/
  representative3211 : Bool := false
  directedOrIntegratedForRemuneration : Bool
  excludedCoalOperations : Bool := false
  inUS : Bool := true
  businessOrMembersPrincipallyDomestic : Bool := true
  foreignLocalHiringLawApplied : Bool := false
  officeInUS : Bool := true
  qualifiedLocalBodyRepresented : Bool := false
  chairRepresentingUSWorkers : Bool := false
  mileageOrBoardRatio : Option (Nat × Nat) := none
  localLodgeMonthlyEarnings : Nat := 0
  onlyDelegateNeverCredited : Bool := false
  admittedFJMQForPurpose : Bool := false
  commonPaymaster : Bool := false
  successor : Bool := false
  deriving Repr, ToJson, FromJson

def coveredServiceFraction (s : RailService) : Option (Nat × Nat) := do
  if s.representative3211 then return (1,1)
  if s.employer==.excluded || !s.directedOrIntegratedForRemuneration || s.excludedCoalOperations ||
     (!s.inUS && s.foreignLocalHiringLawApplied) || s.onlyDelegateNeverCredited || s.admittedFJMQForPurpose
  then return (0,1)
  let principal := s.businessOrMembersPrincipallyDomestic
  match s.employer with
  | .localLodge =>
    return if s.localLodgeMonthlyEarnings≥25 && (principal || s.officeInUS) then (1,1) else (0,1)
  | .generalCommittee =>
    if s.qualifiedLocalBodyRepresented || principal then return (1,1)
    if !s.chairRepresentingUSWorkers then return (0,1)
    if s.officeInUS then return (1,1)
    let (n,d) ← s.mileageOrBoardRatio
    guard (d>0 && n≤d)
    return if 10*n≥d then (n,d) else (0,1)
  | _ => return if principal || s.inUS then (1,1) else (0,1)

inductive RailroadIncome where
  | ordinary | formerTermLife | workersComp | retirementBenefit | sickPay
  | unemploymentSickPayOffJob | excludedAfterSixMonths | exemptFringe | education127
  | mandatoryDeferral | nonqualifiedFirstVesting | nonqualifiedAlreadyTaxed | meals
  | exemptMSA | exemptHSA | optionExercise | optionSale | otherExcluded
  deriving DecidableEq, Repr, ToJson, FromJson

structure RailHistory where
  firstUncapped : Nat := 0
  secondUncapped : Nat := 0
  deriving Repr, DecidableEq, ToJson, FromJson

structure RailPeriod where
  service : RailService
  paid : Date
  filing : TaxCode.Individual.Filing
  employeePrior : RailHistory := {}
  employerPrior : RailHistory := {}
  otherJointRailForAdditional : Nat := 0
  pay : List (RailroadIncome × Nat)
  receivedCashTipsThisMonth : Nat := 0
  tipsReported : Nat := 0
  tipStatement : Option Date := none
  employerFundsAvailableForTipsCents : Nat := 0
  additionalEmployeeFundsCents : Nat := 0
  estimatedQuarterlyTips : Option Nat := none
  alreadyHeldOnQuarterEstimateCents : Nat := 0
  thirdPartyPaidSickness : Bool := false
  deriving Repr, ToJson, FromJson

def railItems (x : RailPeriod) (k : RailroadIncome) :=
  ((x.pay.filter (fun a => a.1==k)).map (·.2)).sum

def tierPortions (start : RailHistory) (cash sick : Nat) : Payroll.RailBase :=
  ⟨min (176100-start.firstUncapped) (cash+sick),min (130800-start.secondUncapped) cash,cash+sick⟩

def addHistory (start : RailHistory) (cash sick : Nat) : RailHistory :=
  ⟨start.firstUncapped+cash+sick,start.secondUncapped+cash⟩

def collectedTiers (start : RailHistory) (cash sick : Nat) :=
  let b := tierPortions start cash sick
  Payroll.firstRate b + Payroll.tax b.secondTier 490 + Payroll.collectAdditional start.firstUncapped b.hi

def tipsWindowEnd (statement : Date) (quarterMethod : Bool) : Date :=
  if quarterMethod then
    let next := ISO.afterMonths (Date.mk statement.year (1+3*((statement.month-1)/3)) 30) 3
    next
  else ISO.afterMonths {statement with day := 10} 1

structure RailTaxes where
  employerBase : Payroll.RailBase
  employeeBase : Payroll.RailBase
  nextEmployer : RailHistory
  nextEmployee : RailHistory
  employerTax : Nat
  employeeTierOne : Nat
  employeeTierTwo : Nat
  additionalDue : Nat
  taxableCashTips : Nat
  collectibleTipsCents : Nat
  tipsDeadline : Option Date
  estimateTrueUpCents : Int
  taxableFormerLife : Nat
  formerLifeCollectedOnReturn : Nat
  withheldCents : Nat
  netEmployeeDueAfterWithholding : Int
  deriving Repr, DecidableEq, ToJson

/-- Incremental liability in cents. Statements and tip receipts fall in
    2025. Regular cash precedes life coverage and tips at a crossing. -/
def railroadPay (x : RailPeriod) : Option RailTaxes := do
  guard (x.paid.valid2025 && x.tipsReported≤x.receivedCashTipsThisMonth &&
    (x.tipsReported==0 || x.tipStatement.isSome) && x.tipStatement.all (·.valid2025) &&
    x.employeePrior.secondUncapped≤x.employeePrior.firstUncapped &&
    x.employerPrior.secondUncapped≤x.employerPrior.firstUncapped &&
    (x.otherJointRailForAdditional==0 || x.filing==.mfj) &&
    (x.estimatedQuarterlyTips.isSome || x.alreadyHeldOnQuarterEstimateCents==0))
  let rep := x.service.representative3211
  let portion ← coveredServiceFraction x.service
  let prorate := DRD.ratio portion.1 portion.2
  let dollars := railItems x
  let life := prorate (dollars .formerTermLife)
  let pay := prorate (dollars .ordinary + dollars .mandatoryDeferral + dollars .nonqualifiedFirstVesting)
  let sick := prorate (dollars .sickPay + dollars .unemploymentSickPayOffJob)
  let tips := if rep || x.receivedCashTipsThisMonth<20 then 0 else prorate x.receivedCashTipsThisMonth
  let collectTips := min tips (prorate x.tipsReported)
  let e := x.employeePrior
  let c := tierPortions e (pay+life+tips) sick
  let er := if rep then Payroll.RailBase.mk 0 0 0 else tierPortions x.employerPrior (pay+life) sick
  let one := if rep then Payroll.tax c.firstTier 1240 + Payroll.tax c.hi 290 else Payroll.firstRate c
  let two := Payroll.tax c.secondTier (if rep then 1310 else 490)
  let before := x.otherJointRailForAdditional + e.firstUncapped
  let due := Payroll.excess x.filing (before+c.hi)-Payroll.excess x.filing before
  let wages := if rep then 0 else collectedTiers e pay sick
  let group := if rep then 0 else collectedTiers e (pay+life) sick-wages
  let extraOnGroup := Payroll.collectAdditional e.firstUncapped (pay+sick+life) -
    Payroll.collectAdditional e.firstUncapped (pay+sick)
  let onTips := if rep then 0 else collectedTiers e (pay+life+collectTips) sick - wages-group
  let held := min onTips (x.employerFundsAvailableForTipsCents+x.additionalEmployeeFundsCents)
  let trueUp := if x.estimatedQuarterlyTips.isSome then (held:Int)-x.alreadyHeldOnQuarterEstimateCents else 0
  let till := x.tipStatement.map (fun day => tipsWindowEnd day x.estimatedQuarterlyTips.isSome)
  let nextEmployer := if rep then x.employerPrior else addHistory x.employerPrior (pay+life) sick
  return ⟨er,c,nextEmployer,addHistory e (pay+life+tips) sick,Payroll.employerRail er,
    one,two,due,tips,held,till,trueUp,life,group-extraOnGroup,wages+held,(one+two+due:Int)-wages-held⟩

def personalRailRows (x : RailPeriod) (rep : Bool) : TradeRows :=
  let a := (railroadPay x).filter (fun _ => x.service.representative3211==rep)
  let value := fun (f : RailTaxes → Nat) => (a.map f).getD 0
  [[ratioIf a.isSome (value (fun z => z.employeeTierOne+z.additionalDue)) 100],
   [ratioIf a.isSome (value (·.employeeTierTwo)) 100],
   [valueIf a.isSome (value (·.employeeBase.firstTier)),valueIf a.isSome (value (·.employeeBase.secondTier))]]

def employeeRailRows (x : RailPeriod) := personalRailRows x false
def representativeRailRows (x : RailPeriod) := personalRailRows x true

def representativeWages (x : RailPeriod) : TradeRows :=
  let r := railroadPay x
  [[valueIf (r.isSome && x.service.representative3211) ((r.map (·.employeeBase.hi)).getD 0)]]

def employerRailRows (x : RailPeriod) : TradeRows :=
  let r := (railroadPay x).filter (fun _ => !x.service.representative3211)
  let base := (r.map (·.employerBase)).getD ⟨0,0,0⟩
  [[ratioIf r.isSome (Payroll.firstRate base) 100],[ratioIf r.isSome (Payroll.tax base.secondTier 1310) 100],
   [valueIf r.isSome base.firstTier,valueIf r.isSome base.secondTier]]

def railDeductRows (x : RailPeriod) : TradeRows :=
  let a := (railroadPay x).filter (fun _ => !x.service.representative3211)
  let f := fun (g : RailTaxes → Nat) => (a.map g).getD 0
  let tip := f (·.taxableCashTips)
  let life := f (·.taxableFormerLife)
  let estimated := a.isSome && x.estimatedQuarterlyTips.isSome
  let held := ratioIf a.isSome (f (·.withheldCents)) 100
  let lifeTax := ratioIf (life>0) (f (·.formerLifeCollectedOnReturn)) 100
  let deadline := a.bind (·.tipsDeadline)
  [[held],[held],[ratioIf (tip>0) (f (·.collectibleTipsCents)) 100,dateIf deadline.isSome (deadline.getD x.paid)],
   [ratioIf (tip>0) x.additionalEmployeeFundsCents 100],[traceIf estimated "Quarterly estimate authorized"],
   [valueIf estimated (x.estimatedQuarterlyTips.getD 0)],[ratioIf estimated x.alreadyHeldOnQuarterEstimateCents 100],
   [ratioIf estimated ((a.map (·.estimateTrueUpCents)).getD 0) 100],[traceIf (tip>0) "Employee pays uncollected share"],
   [traceIf (life>0) "Former employee coverage"],[traceIf (life>0) "No wage collection"],
   [traceIf (life>0) "Separate W-2 figures"],[valueIf (life>0) life],[lifeTax],[lifeTax],
   [traceIf (life>0) "Group term life"],[valueIf (life>0) life],[traceIf (life>0) "Employment ended"]]

end TaxLaw.BusinessCreditsLaw
