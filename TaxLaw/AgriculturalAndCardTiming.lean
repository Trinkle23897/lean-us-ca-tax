import TaxLaw.RecordedMethods
namespace TaxLaw.EntityIncomeLaw
open Lean
inductive CardFee where
    | additionalInterestOrLateCharge | creditCardCashAdvance
    | purchaseEntitlementOfCardIssuer | anotherSpecifiedCardFee | other
    deriving Repr,DecidableEq,ToJson,FromJson
structure CardTiming where
    fee : CardFee
    spreadAsDiscountOrYieldAdjustmentInStatement : Bool
    otherwiseWouldCreateOrIncreaseOID : Bool
    normallySubjectTo451b : Bool
    deriving Repr,ToJson,FromJson

/-- Reg. §1.451-3(j)(2)(i)–(iii). Assume classification is resolved.
    This decides AFS priority only, before OID and any other
    special timing provisions. -/
def specifiedFee (x : CardTiming) :=
   x.fee != .other && !x.spreadAsDiscountOrYieldAdjustmentInStatement &&
     x.otherwiseWouldCreateOrIncreaseOID
def afsPriority (ca : Bool) (x : CardTiming) :=
   x.normallySubjectTo451b && !(ca && specifiedFee x)

theorem discount_and_book_rule (ca : Bool) (x : CardTiming) (b : Bool) :
   some (afsPriority ca x)=some b ↔
    (b ↔ x.normallySubjectTo451b ∧ (¬ca ∨ x.fee=CardFee.other ∨
      x.spreadAsDiscountOrYieldAdjustmentInStatement ∨ ¬x.otherwiseWouldCreateOrIncreaseOID)) := by
   simp [afsPriority,specifiedFee]; grind

structure TimingElection where
    principalActivityFarming : Bool
    cashMethod : Bool
    excessLivestockSale : Bool
    causedByWeather : Bool
    federallyDesignatedArea : Bool
    nonPoultryDraftBreedingOrDairySoldSolelyForWeather : Bool
    regularElection : Bool
    in1033e2Period : Bool
    in24949_1bPeriod : Bool
    incomeFromExcess : Nat
    deriving Repr,ToJson,FromJson

def weatherEligible (x : TimingElection) :=
   x.principalActivityFarming && x.cashMethod && x.excessLivestockSale &&
    x.causedByWeather && x.federallyDesignatedArea
def replacementElection (ca : Bool) (x : TimingElection) :=
   x.nonPoultryDraftBreedingOrDairySoldSolelyForWeather &&
     (if ca then x.in24949_1bPeriod else x.in1033e2Period)

def cattleIncome (ca : Bool) (x : TimingElection) :=
   let elect := weatherEligible x && (x.regularElection || replacementElection ca x)
   (elect, if elect then x.incomeFromExcess else 0)

theorem livestock_income_next_year (ca : Bool) (s : TimingElection) (v : Bool × Nat) :
    some (cattleIncome ca s)=some v ↔
       (v.1 ↔ weatherEligible s ∧
         (s.regularElection ∨ (s.nonPoultryDraftBreedingOrDairySoldSolelyForWeather ∧
           ((ca ∧ s.in24949_1bPeriod) ∨ (¬ca ∧ s.in1033e2Period))))) ∧
       ((v.1 ∧ v.2=s.incomeFromExcess) ∨ (¬v.1 ∧ v.2=0)) := by
    cases ca <;> cases v <;> simp [cattleIncome,replacementElection] <;> grind

def cattlePeriod : TimingElection := ⟨true,true,true,true,true,true,false,true,false,17500⟩

deriving instance Repr,ToJson,FromJson for Accounts.Suspense

/-- The §447(i) account remained subject to other mandated
    reductions. This historical rule is confined to a fiscal year
    crossing the 1997 transition. In scope, (i)(3) and (4) are
    displaced and a required changer cannot open a new account. -/
def suspenseEra (x : Accounts.Suspense) :=
   x.firstDate < 19980101 && x.endDate ≥ 19971231 && x.firstDate ≤ x.endDate &&
   x.reducedOtherwise ≤ x.balanceBefore && (x.firstDate ≤ 19970608 || x.yearCountingFromOne>0)

def leftPeriods (x : Accounts.Suspense) := max 1 (21-x.yearCountingFromOne)
def incomeCapDoubled (x : Accounts.Suspense) :=
   if x.netOrLoss < 0 then 2*(-x.netOrLoss).toNat else x.netOrLoss.toNat

/-- Numerator and denominator of the exact additional reduction
    and concurrent inclusion. No rounding at the half-income cap. -/
def farmSuspense (x : Accounts.Suspense) : Option (Nat × Nat) :=
    let remaining := leftPeriods x
    let share := 2*(x.balanceBefore - remaining*x.reducedOtherwise)
    if !suspenseEra x then none else
      some (if x.firstDate ≤ 19970608 then 0 else min share (remaining*incomeCapDoubled x),2*remaining)

theorem account_reduction_and_inclusion (s : Accounts.Suspense) (v : Nat × Nat) :
   farmSuspense s = some v ↔
   suspenseEra s ∧
   let q := leftPeriods s
   let a := 2*(s.balanceBefore-q*s.reducedOtherwise)
   let b := q*incomeCapDoubled s
   v.2=2*q ∧ ((s.firstDate≤19970608 ∧ v.1=0) ∨
      (s.firstDate>19970608 ∧ v.1≤a ∧ v.1≤b ∧ (v.1=a ∨ v.1=b))) := by
    cases v; simp [farmSuspense]; grind
end TaxLaw.EntityIncomeLaw
