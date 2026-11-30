import TaxLaw.ResearchPaymentBases
import TaxLaw.BusinessCreditOrder

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ExpenseLaw (BasePeriod fixedBase)

/-- History has already incorporated §41(f)(3) measurement-period
    adjustments and §45C(c)(2). Gross receipts are net of returns. -/
inductive GrowthMethod where
  | regular (experience : BasePeriod) (averageReceipts : Nat)
  | simplified (first second third : Nat)
  deriving Repr, ToJson, FromJson

structure ResearchGroup where
  controlledCorporations : Bool
  memberCost : Nat
  combinedCost : Nat
  deriving Repr, ToJson, FromJson

/-- Apply group method and eliminate internal transactions first.
    Member weights are the amounts taken into account under §41(f)(1).
    Reconcile whole-dollar allocation across members before filing. -/
def groupResearchShare (share : Option ResearchGroup) (total : Nat) :=
  match share with
  | none => total
  | some g => DRD.ratio g.memberCost g.combinedCost total

structure StudyYear where
  items : List LabItem
  basic : BasicStudy := {}
  method : GrowthMethod
  groupAllocation : Option ResearchGroup := none
  reduced : Bool
  overlapCredit45P : Nat := 0
  reconciledCostGroupMethodAndElections : Bool
  deriving Repr, ToJson, FromJson

def growthSpending (state : Bool) (x : StudyYear) :=
  DRD.ratio 1 100 ((x.items.map (ordinaryCents state)).sum + basicQRECents state x.basic)

def energySpending (state : Bool) (x : StudyYear) :=
  if state then 0 else (x.items.map energyGrant).sum

def annualLabKnown (state : Bool) (x : StudyYear) :=
  x.reconciledCostGroupMethodAndElections && x.items.all validLabItem && annualBasicKnown state x.basic &&
  x.groupAllocation.all (fun g => g.combinedCost > 0 && g.memberCost ≤ g.combinedCost)

structure StudyAssessment where
  expense41 : Nat
  energy : Nat
  basicExcess : Nat
  groupCredit : Nat
  before280C : Nat
  afterCoordination : Research.Coordination
  deriving Repr, DecidableEq, ToJson

/-- Form 6765, Sections A–C. For a standalone regular federal
    claimant apply 15.8% directly to line 12, avoiding double rounding.
    California calculation here is for a regular C corporation. -/
def annualLabCredit (state : Bool) (x : StudyYear) : Option StudyAssessment := do
  guard (annualLabKnown state x)
  let q := growthSpending state x
  let b := outsideQRE state x.basic
  let e := energySpending state x
  let extra := DRD.ratio (if state then 24 else 20) 100 (b+e)
  let (gross,reducedRegular) ← match x.method with
    | .simplified first second third =>
      pure (Research.asc state ⟨q,first,second,third⟩ + extra,none)
    | .regular history average => do
      let fixed ← fixedBase history
      if state then pure (Research.regular true q fixed average + extra,none)
      else
        let excess := 10000*q - max (5000*q) (fixed*average)
        let overall := excess+10000*(e+b)
        pure (DRD.ratio 20 1000000 overall,some (DRD.ratio 158 10000000 overall))
  let member := groupResearchShare x.groupAllocation gross
  let elected := ExpenseLaw.coordinated (if state then .caCorp else .federal) (.regular,⟨member,x.reduced⟩)
  let earned := if x.reduced && x.groupAllocation.isNone then reducedRegular.getD elected.earned
    else elected.earned
  let afterOverlap := earned - (if state then 0 else x.overlapCredit45P)
  return ⟨q,e,b,gross,member,⟨if x.reduced then 0 else afterOverlap,afterOverlap⟩⟩

/-- One measurement-year total. Enter the entire seller year and overlap
    days for every intersecting fiscal year. Sum fractions before rounding. -/
structure MeasurementSlice where
  qre : Nat
  gross : Nat
  days : Nat
  overlap : Nat
  deriving Repr, ToJson, FromJson

def alignedHistory (xs : List MeasurementSlice) (field : MeasurementSlice → Nat) :=
  xs.foldl (fun (n : Nat × Nat) s =>
      (n.1*s.days+field s*s.overlap*n.2,n.2*s.days)) (0,1)

structure BusinessTransfer where
  buyer : Bool
  majorPortion : Bool
  sellerInformedBuyer : Bool
  sameTaxYears : Bool
  yearsAfterSale : Nat
  daysFromSale : Nat
  daysInSaleYear : Nat
  measurementDays : Nat
  slices : List MeasurementSlice
  fixedBaseYearsAffected : Nat
  aggregateReductionForFixedBase : Nat
  qualifyingReimbursement : Nat
  verifiedDatesAndAllocations : Bool
  deriving Repr, ToJson, FromJson

def transferFactsKnown (a : BusinessTransfer) :=
  a.verifiedDatesAndAllocations && 0 < a.daysFromSale && a.daysFromSale ≤ a.daysInSaleYear &&
  a.measurementDays > 0 && (a.slices.map MeasurementSlice.overlap).sum == a.measurementDays &&
  a.slices.all (fun s => 0 < s.overlap && s.overlap ≤ s.days &&
    ((a.buyer && !a.sameTaxYears) || s.overlap == s.days))

def transferAdjusts (a : BusinessTransfer) :=
  transferFactsKnown a && a.majorPortion &&
    (a.buyer || (a.sellerInformedBuyer && (a.yearsAfterSale > 0 || a.daysFromSale > 1)))

def transferredHistory (a : BusinessTransfer) (field : MeasurementSlice → Nat) :=
  let (n,d) := alignedHistory a.slices field
  if !transferAdjusts a then 0 else
  if a.yearsAfterSale == 0 then DRD.ratio a.daysFromSale (a.daysInSaleYear*d) n
  else DRD.ratio 1 d n

def restoredBase (a : BusinessTransfer) :=
  if transferAdjusts a && !a.buyer && 1 ≤ a.yearsAfterSale && a.yearsAfterSale ≤ 3 then
    min a.aggregateReductionForFixedBase (a.fixedBaseYearsAffected*a.qualifyingReimbursement)
  else 0

def boughtStudy (years : Nat) : BusinessTransfer :=
  ⟨true,true,false,false,years,100,365,365,[⟨730,3650,365,200⟩,⟨730,3650,365,165⟩],0,0,0,true⟩
def soldStudy (years : Nat) : BusinessTransfer :=
  ⟨false,true,true,true,years,100,365,365,[⟨730,3650,365,365⟩],3,450,200,true⟩

theorem research_acquisition_windows :
    transferredHistory (boughtStudy 0) MeasurementSlice.qre = 200 ∧
    transferredHistory (boughtStudy 1) MeasurementSlice.gross = 3650 ∧
    restoredBase (soldStudy 3) = 450 ∧ restoredBase (soldStudy 4) = 0 ∧
    transferredHistory {soldStudy 1 with sellerInformedBuyer := false} MeasurementSlice.qre = 0 :=
  by decide +kernel

def softwareStudy (location : ExpenseLaw.Location) (amount : Nat) : LabItem :=
  {purpose := .taxpayerBusiness,inquiry := ExpenseLaw.softwareIn location,trade := true,
   workers := [⟨amount,0,amount,0,amount,amount⟩]}

def researchAccount (missing reduced : Bool) : StudyYear :=
  {items := [softwareStudy .california 50000, softwareStudy .puertoRicoOrPossession 10000],
   method := .simplified 20000 (if missing then 0 else 20000) 20000,reduced,
   reconciledCostGroupMethodAndElections := true}

def singleGrowth (state : Bool) (x : StudyYear) :=
  (annualLabCredit state x).map (fun c => (c.expense41,c.afterCoordination.earned))

theorem research_elections_and_locations :
    singleGrowth false (researchAccount false false) = some (60000,7000) ∧
    singleGrowth true (researchAccount false false) = some (50000,1200) ∧
    singleGrowth false (researchAccount true true) = some (60000,2844) ∧
    singleGrowth false {researchAccount false false with
      method := .regular (ExpenseLaw.experience 3) 0,basic := collegeStudy 5000} =
        some (65000,7500) ∧
    singleGrowth false {researchAccount false true with
      method := .regular (ExpenseLaw.experience 1) 0,items := [softwareStudy .california 5]} =
        some (5,0) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
