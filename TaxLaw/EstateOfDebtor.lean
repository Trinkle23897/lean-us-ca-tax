import TaxLaw.MarketEntries
import TaxLaw.ShortAmount
import TaxLaw.RedemptionPlan

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open Elections (Petition Proceedings)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure InsolventAttribute where
  operatingLoss : Nat := 0
  excessCharity : Nat := 0
  recovery111 : Nat := 0
  creditsAndOther : Nat := 0
  capitalLoss : Nat := 0
  -- Nonsale property transfers only. The date carries forward
  -- the original holding period as well as the basis and character.
  transferredBasis : Nat := 0
  heldFrom : Option Date := none
  character : String := ""
  method : String := ""
  otherUnderRegulations : Nat := 0
  deriving Repr, DecidableEq, ToJson, FromJson

structure AdminLoss where
  origin : Nat
  without172d4 : Nat
  normal172 : Nat
  earlierAbsorbed : Nat
  deriving Repr, ToJson, FromJson

def usableAdminYear (year : Nat) (v : AdminLoss) :=
  year != v.origin && year+3 ≥ v.origin && year ≤ v.origin+7

def remainingAdmin (v : AdminLoss) := v.without172d4-v.normal172-v.earlierAbsorbed

structure DebtorAccounting where
  caseFile : Proceedings
  partnershipOwned : Bool := false
  allowedWages : Nat := 0
  transferredOutsideSale : Bool := false
  returnedOutsideSaleAtClosure : Bool := false
  terminated : Bool := false
  opening : InsolventAttribute := {}
  closing : InsolventAttribute := {}
  -- estateExpensesOnly covers allowed current expenses including
  -- administration, before deducting any eligible carry amounts.
  current503andFees : Nat := 0
  adminHistory : List AdminLoss := []
  capacityAfter172 : Nat := 0
  usItemized : Option Nat := none
  otherDeductionsUS : Nat := 0
  expenseAndDeductionsCA : Nat
  oneChangeRequested : Bool := false
  priorChange : Bool := false
  previousCarryYear : Option Nat := none
  loss172orCredit : Bool := false
  estateOwnsCarry : Bool := false
  taxableEndsAfterOpening : Bool := false
  verifiedAttributesAndExpenseOwnership : Bool
  deriving Repr, ToJson, FromJson

def administrationDeduction (q : DebtorAccounting) :=
  min q.capacityAfter172 ((q.adminHistory.filter (usableAdminYear 2025)).map remainingAdmin).sum

def splitReturnNominal (p : Petition) :=
  let endFirst := OwnerRedemption.dayBefore p.start
  ISO.afterMonths {endFirst with day := 15} 4

def returningAttributes (q : DebtorAccounting) :=
  {q.closing with method := q.opening.method}

def estateRegular (q : DebtorAccounting) : Option Elections.EstateAssessment := do
  let x := q.caseFile
  let p := x.petition
  let g := Elections.toEstate p x.income
  guard (q.verifiedAttributesAndExpenseOwnership && q.current503andFees ≤ x.income.estateExpensesOnly &&
    q.adminHistory.all (fun v => v.earlierAbsorbed ≤ v.without172d4-v.normal172))
  let law ← (Elections.assessEstate {x with income := {x.income with estateExpensesOnly := q.expenseAndDeductionsCA}}).toOption
  let deduction := q.usItemized.getD 15750
  let taxable := g-x.income.estateExpensesOnly-q.otherDeductionsUS-administrationDeduction q-deduction
  let us := if taxable == 0 then 0 else TaxCode.Individual.C.line16Tax .mfs taxable
  return {law with
    estateUSTaxable := taxable, federalEstateRegular := us,combinedEstateRegular := us+law.stateEstateRegular}

def bankruptIndividualRows (q : DebtorAccounting) : TradeRows :=
  let x := q.caseFile
  let p := x.petition
  let s := Elections.separateEstate p
  let separate := s && p.start.valid2025
  let a := estateRegular q
  let split := separate && p.start.stamp > 20250101 && Elections.firstShort p
  let goes := separate && q.transferredOutsideSale
  let returns := separate && q.terminated
  let v := q.opening
  let carry := q.previousCarryYear
  let prior := separate && q.loss172orCredit && carry.any (·<p.start.year)
  let allowance := administrationDeduction q
  [[traceIf separate "Individual chapter 7 or 11 estate"],
   [traceIf p.dismissed "Dismissal removes separate taxable entity"],
   [traceIf (separate && q.partnershipOwned) "Debtor's partnership interest is property"],
   [valueIf (separate && a.isSome) ((a.map (·.estateUSTaxable)).getD 0),
     checkIf (s && a.isNone) "Reconcile ordinary estate income and estate deductions"],
   [valueIf (separate && a.isSome) ((a.map (·.federalEstateRegular)).getD 0)],
   [valueIf (separate && q.usItemized.isNone) 15750],
   [traceIf (!split) "Debtor retains usual tax year"],[countIf split 2],
   [dateIf split (OwnerRedemption.dayBefore p.start)],[dateIf split p.start],
   [traceIf (split && Elections.bothSplit p) "Spouse joins by election and joint first return"],
   [traceIf (separate && !p.nonexemptAssets) "Exempt assets only preclude split"],
   [dateIf split (splitReturnNominal p),traceIf split "Irrevocable timely election"],
   [countIf split 2],[traceIf split "Annualize both debtor periods under §443"],
   [dateIf separate p.start],
   [valueIf separate (Elections.toEstate p x.income)],[valueIf separate (Elections.toDebtor p x.income)],
   [traceIf separate "Continue debtor's activities for expenditure classification"],
   [valueIf separate x.income.estateExpensesOnly],[valueIf separate q.allowedWages],
   [traceIf separate "Test as paid by continuing debtor"],
   [valueIf goes v.transferredBasis],[valueIf (returns && q.returnedOutsideSaleAtClosure) q.closing.transferredBasis],
   [dateIf separate (if split then p.start else ⟨p.start.year,1,1⟩)],
   [valueIf separate v.operatingLoss],[valueIf separate v.excessCharity],
   [valueIf separate v.recovery111],[valueIf separate v.creditsAndOther],[valueIf separate v.capitalLoss],
   [valueIf goes v.transferredBasis,dateIf (goes && v.heldFrom.isSome) (v.heldFrom.getD p.start),
    traceIf goes v.character],[traceIf separate v.method],[valueIf separate v.otherUnderRegulations],
   [valueIf separate q.current503andFees],[valueIf separate allowance],
   valueIf separate allowance :: q.adminHistory.map (fun l => valueIf (separate && usableAdminYear 2025 l) (remainingAdmin l)),
   [valueIf separate q.capacityAfter172],[traceIf separate "Administration deductions belong only to estate"],
   [valueIf returns q.closing.operatingLoss,valueIf returns q.closing.capitalLoss,
     traceIf returns "Return remaining attributes in (g)(1) through (6) and prescribed regulatory items"],
   [traceIf (separate && q.oneChangeRequested && !q.priorChange) "First accounting-period change without consent"],
   [countIf (prior && q.estateOwnsCarry) (carry.getD 0)],
   [traceIf (prior && !q.estateOwnsCarry && q.taxableEndsAfterOpening) "No debtor carryback across commencement"],
   [traceIf prior "Prior-year carryback"],[traceIf q.loss172orCredit "§172 or part IV credit"],
   [countIf carry.isSome (carry.getD 0)]]

def bankruptOtherRows (p : Petition) : TradeRows :=
  [[traceIf (!Elections.separateEstate p) "No distinct taxable entity from commencement",
    traceIf (Elections.separateEstate p) "Individual §1398 estate"]]

structure InsolventResident where
  ledger : DebtorAccounting
  personal : Personal.Input
  -- Verified §443 taxes if the individual elected short years.
  shortPeriods : Option (AccountingYear.ReliefClaim × AccountingYear.ReliefClaim) := none
  shortCaliforniaTotal : Option Int := none
  verifiedWageSeparationAndRegularTaxOnly : Bool
  deriving Repr, ToJson, FromJson

structure DebtorFiled where
  estate : Elections.EstateAssessment
  inherited : Option InsolventAttribute
  transferredBack : Option InsolventAttribute
  personalUS : Int
  personalCA : Int
  allTaxes : Int
  deriving Repr, DecidableEq, ToJson

def taxShortPair (x : InsolventResident) (p : Petition) : Option (Int × Int) := do
  let (a,b) ← x.shortPeriods
  let ca ← x.shortCaliforniaTotal
  let income := x.ledger.caseFile.income
  guard (a.taxes.months+b.taxes.months == 12 &&
    a.taxes.gross == 100*income.acquiredBeforeCase && b.taxes.gross == 100*income.subsequentlyPersonal &&
    [a,b].all (fun s => !s.taxes.ca && !s.taxes.company && s.taxes.approvedChangeShort &&
      !s.taxes.switchWeeks && s.taxes.task == .regular &&
      (AccountingYear.debtorScale p false s.taxes.months).isSome))
  let first ← (AccountingYear.annualize a).toOption
  let last ← (AccountingYear.annualize b).toOption
  return ((first.taxAfterApplication+50)/100+(last.taxAfterApplication+50)/100,ca)

def debtorReturns (x : InsolventResident) : Option DebtorFiled := do
  let q := x.ledger
  let estate ← estateRegular q
  let p := q.caseFile.petition
  guard x.verifiedWageSeparationAndRegularTaxOnly
  let (us,ca) ← if Elections.firstShort p then taxShortPair x p else do
    let b := x.personal.base
    let adjusted := {x.personal with base := {b with household := {b.household with wages := estate.debtorGross}}}
    let t ← (Personal.calculate adjusted).toOption
    pure (t.federal.line.netTax,t.california.netTax)
  return ⟨estate,if estate.separate then some q.opening else none,
    if estate.separate && q.terminated then some (returningAttributes q) else none,
    us,ca,us+ca+estate.combinedEstateRegular⟩

def bankruptcyTaxRule (k : String) (q : InsolventResident) : Option (Resolution DebtorFiled) := do
  guard (k == "US:1398" || k == "US:1399")
  let t ← debtorReturns q
  return .onlyWhen true t t

theorem bankruptcyTax_exact (k : String) (q : InsolventResident) (v : DebtorFiled) :
    resolve (bankruptcyTaxRule k) q = some v ↔ permits (bankruptcyTaxRule k) q v :=
  prescribed_effect _ _ _

def debtorAccounts (dismissed : Bool) : DebtorAccounting :=
  let p := Elections.trustCase true dismissed 40150
  {caseFile := {p with petition := {p.petition with splitTimelyElected := false}},
   current503andFees := 3000,expenseAndDeductionsCA := 3000,verifiedAttributesAndExpenseOwnership := true}

def wagesAtPetition (dismissed : Bool) : InsolventResident :=
  ⟨debtorAccounts dismissed,Markets.pay 0,none,none,true⟩

theorem administration_follows_other_losses :
    let amount := {debtorAccounts false with
      adminHistory := [⟨2017,4000,0,0⟩,⟨2018,3000,1500,100⟩,⟨2028,2200,0,200⟩,⟨2029,5000,0,0⟩],
      capacityAfter172 := 3100}
    administrationDeduction amount = 3100 ∧
      administrationDeduction {amount with capacityAfter172 := 9000} = 3400 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem estate_split_and_once_only_income :
    (debtorReturns (wagesAtPetition false)).map (fun y =>
      (y.estate.debtorGross,y.estate.estateUSTaxable,y.estate.estateCATaxable)) =
      some (87000,21400,37150) ∧
    (debtorReturns (wagesAtPetition true)).map (·.estate.debtorGross) = some 127150 ∧
    splitReturnNominal (Elections.trustCase true false).petition = ⟨2025,8,15⟩ :=
  by decide +kernel

inductive BankruptReading where
  | individual (facts : DebtorAccounting)
  | other (facts : Elections.Petition)
  deriving Repr, ToJson, FromJson

def bankruptEntitiesPlan : BankruptReading → Plan TradeEffect
  | .individual x => ⟨"US:1398",bankruptIndividualRows x⟩
  | .other x => ⟨"US:1399",bankruptOtherRows x⟩

abbrev bankruptEntitiesRule := readPlan bankruptEntitiesPlan
theorem bankruptEntities_cases (k : String) (x : BankruptReading) (v : Judgments TradeEffect) :
    resolve (bankruptEntitiesRule k) x = some v ↔ permits (bankruptEntitiesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
