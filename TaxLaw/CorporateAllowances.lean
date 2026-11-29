import TaxLaw.DividendHolding

namespace TaxLaw.DRD
open Lean SourceReading

/-- Pro rata reduction, rounded on the excess. Preserve the
    worksheet limit without creating a dollar by double rounding. -/
def limited (first second ceiling : Nat) :=
  let total := first+second
  let lost := total-ceiling
  let sub := min (min first lost) (max (lost-second) (ratio first total lost))
  (first-sub,second-(lost-sub))

theorem split_limit (u v cap : Nat) :
    let p := limited u v cap
    p.1 ≤ u ∧ p.2 ≤ v ∧ p.1+p.2 = min (u+v) cap := by
  simp only [limited]; omega

structure Worksheet where
  /-- IRS 1120 Schedule C worksheet line 3 after special deductions. -/
  incomeBeforeLimits : Int
  grossLargeDividendsL16 : Nat
  largeNominalL5 : Nat
  smallNominalL19 : Nat
  fdiiAndGiltiL6 : Nat
  tentativeNOLWithoutLimitation : Bool

structure Deductions where
  large : Nat
  small : Nat
  section250 : Nat
  deriving DecidableEq, Repr, ToJson

def limit (x : Worksheet) : Deductions :=
  if x.tentativeNOLWithoutLimitation then ⟨x.largeNominalL5,x.smallNominalL19,x.fdiiAndGiltiL6⟩
  else
    let pay := x.incomeBeforeLimits.toNat
    let a := limited x.largeNominalL5 x.fdiiAndGiltiL6 (ratio 65 100 pay)
    let b := limited x.smallNominalL19 a.2 (ratio 50 100 (pay-x.grossLargeDividendsL16))
    ⟨a.1,b.1,b.2⟩

theorem profit_limits (w : Worksheet) (p : w.tentativeNOLWithoutLimitation = false) :
    let z := limit w
    z.large+z.section250 ≤ ratio 65 100 w.incomeBeforeLimits.toNat ∧
    z.small+z.section250 ≤ ratio 50 100 (w.incomeBeforeLimits.toNat-w.grossLargeDividendsL16) := by
  let a := ratio 65 100 w.incomeBeforeLimits.toNat
  let b := ratio 50 100 (w.incomeBeforeLimits.toNat-w.grossLargeDividendsL16)
  have ha := split_limit w.largeNominalL5 w.fdiiAndGiltiL6 a
  have hb := split_limit w.smallNominalL19 (limited w.largeNominalL5 w.fdiiAndGiltiL6 a).2 b
  simp only [limit,p,Bool.false_eq_true,↓reduceIte]
  dsimp only [a,b] at ha hb
  omega

def restrictions : Article "US:246" :=
  ⟨checked (fun _ => true) Worksheet.tentativeNOLWithoutLimitation
    (fun x => limit {x with tentativeNOLWithoutLimitation := false})
    (fun x => ⟨x.largeNominalL5,x.smallNominalL19,x.fdiiAndGiltiL6⟩) limit (by
      intro w _; simp [limit])⟩

structure IntangibleIncome where
  /-- Independently allocated after applying the June 16 disposition rule. -/
  dei : Nat
  foreignDei : Nat
  qbai : Nat
  gilti : Nat
  section78FromGilti : Nat
  taxableWithout250 : Int
  deriving Repr, ToJson, FromJson

def juneException (saleStamp : Nat) (intangibleOrDepreciableAmortizableDepletable : Bool) :=
  intangibleOrDepreciableAmortizableDepletable && saleStamp > 20250616

structure Provisional where
  deemedIncome : Nat
  fdii : Nat
  retainedFDII : Nat
  retainedGILTI : Nat
  fdiiDeduction : Nat
  giltiDeduction : Nat
  deriving Repr, DecidableEq, ToJson

def initial250 (x : IntangibleIncome) : Provisional :=
  let di := x.dei-ratio 1 10 x.qbai
  let fdii := ratio (min x.dei x.foreignDei) x.dei di
  let p := limited fdii x.gilti x.taxableWithout250.toNat
  ⟨di,fdii,p.1,p.2,ratio 3 8 p.1,ratio 1 2 (p.2+x.section78FromGilti)⟩

theorem intangible_limit (x : IntangibleIncome) :
    let p := initial250 x
    p.retainedFDII+p.retainedGILTI ≤ x.taxableWithout250.toNat := by
  have h := split_limit (initial250 x).fdii x.gilti x.taxableWithout250.toNat
  simp only [initial250] at *; omega

def international : Article "US:250" :=
  ⟨direct (fun _ => true) initial250⟩

structure Settlement where
  nativeCorporationElectedPermittedSettlementTrustContribution : Bool
  cash : Nat
  propertyBasis : Nat
  fairValue : Nat
  remainingIncomeWithout247 : Nat
  yearsSinceContribution : Nat
  alreadyUsed : Nat

def alaska (x : Settlement) :=
  let openAmount := x.cash+min x.propertyBasis x.fairValue-x.alreadyUsed
  let used := if x.yearsSinceContribution ≤ 15 then min openAmount x.remainingIncomeWithout247 else 0
  (used,if x.yearsSinceContribution < 15 then openAmount-used else 0)

def contributions : Article "US:247" :=
  ⟨direct Settlement.nativeCorporationElectedPermittedSettlementTrustContribution alaska⟩

structure Buyback where
  debtConvertibleIntoIssuerOrGroup : Bool
  originalBindingObligationByApril221969 : Bool
  repurchase : Nat
  adjustedIssue : Nat
  standardCallPremium : Nat
  excessEstablishedAsBorrowingCost : Nat

def denied (x : Buyback) :=
  x.repurchase-x.adjustedIssue-x.standardCallPremium-x.excessEstablishedAsBorrowingCost
def bondExcess := direct (fun x => x.debtConvertibleIntoIssuerOrGroup && !x.originalBindingObligationByApril221969) denied
def repurchase : Article "US:249" := ⟨bondExcess⟩
def stateDebt : Article "CA:24439" := ⟨bondExcess⟩

end TaxLaw.DRD
