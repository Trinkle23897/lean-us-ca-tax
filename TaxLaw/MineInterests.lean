import TaxLaw.Depletion

namespace TaxLaw.Extraction
open Lean SourceReading

/-- The first share is that of the taxpayer, the life tenant, lessor,
    trustee or estate. Both ratio inputs and the chosen default are
    established from the underlying facts rather than presumed. -/
inductive Held where
  | life | single | lease (equitableBP : Nat)
  | trust (instrumentBP : Option Nat) (incomeBP : Nat)
  | estate (incomeBP : Nat)
def firstShare : Held → Nat
  | .life | .single => 10000
  | .lease p | .estate p => p
  | .trust part p => part.getD p
def allocate (amount : Nat) (x : Held) :=
  let a := min amount (DRD.ratio (firstShare x) 10000 amount)
  (a,amount-a)
def depositRights : Article "US:611" :=
  ⟨direct (fun x : Nat × Held => firstShare x.2 ≤ 10000) (fun x => allocate x.1 x.2)⟩

theorem no_remainder (v : Nat) : allocate v .life = (v,0) := by
  simp [allocate,firstShare,DRD.ratio]; omega

inductive Choice where
  | oilGasGeo (sameParcel separateEffective singleGroup : Bool)
  | other (sameUnit entireMinesIncluded validAggregation : Bool)
  | passive (sameOrAdjacent sameKind nonAvoidanceAndPermission : Bool)

def combine : Choice → Bool
  | .oilGasGeo same separate single => same && !separate && single
  | .other unit whole chosen => unit && whole && chosen
  | .passive near mineral permission => near && mineral && permission

def tracts : Article "US:614" :=
  ⟨direct (fun x : Choice => match x with
    | .oilGasGeo _ _ single => single
    | _ => true) combine⟩

inductive Production where
  | carved (forExplorationOrDevelopment : Bool) (otherwiseTaxable : Nat)
  | seller
  | lessor (viewOfLessee : Bool)
inductive Treatment where
  | loanNoInterestInMinerals (amount : Nat)
  | purchaseMortgage | bonusInInstallments | separateDetermination
def produced (paid : Nat) : Production → Treatment
  | .carved q portion => .loanNoInterestInMinerals (if q then min paid portion else paid)
  | .seller => .purchaseMortgage
  | .lessor true => .bonusInInstallments
  | .lessor false => .separateDetermination
def productionPayment : Article "US:636" :=
  ⟨direct (fun _ => true) (fun q : Nat × Production => produced q.1 q.2)⟩

structure Seabed where
  concernsExplorationOrExploitation : Bool
  adjacentToCountryWaters : Bool
  exclusiveRightsByInternationalLaw : Bool
  foreign : Bool
  exercisesTaxJurisdiction : Bool
def seabed : Article "US:638" := ⟨direct Seabed.concernsExplorationOrExploitation
  (fun q => (q.adjacentToCountryWaters && q.exclusiveRightsByInternationalLaw &&
    (!q.foreign || q.exercisesTaxJurisdiction),false))⟩

structure MineExpense where
  development : Bool
  commercialExistenceDisclosed : Bool
  acquiredOrImproved167Property : Bool
  eligibleWork : Bool
  foreign : Bool
  electAddForeignToCost : Bool
  electedExploration : Bool
  mineralEligibleForPercentage : Bool
  oilOrGas : Bool
  electDeferAsSold : Bool
  elect59e : Bool
  corporateReduction : Bool
  amountEligible : Nat

inductive TreatmentOfExpense where
  | outside | overTen | foreignCost | onUnitSale | expenseAndOver60Months (expensed amortized : Nat)
  deriving DecidableEq

def eligibleWork (p : MineExpense) := p.eligibleWork && !p.oilOrGas && !p.acquiredOrImproved167Property &&
  (if p.development then p.commercialExistenceDisclosed else p.mineralEligibleForPercentage)
def expense (p : MineExpense) :=
  if !eligibleWork p then TreatmentOfExpense.outside
  else if p.foreign then (if p.electAddForeignToCost then .foreignCost else .overTen)
  else if !p.development && !p.electedExploration then .outside
  else if p.elect59e then .overTen
  else if p.development && p.electDeferAsSold then .onUnitSale
  else
    let v := if p.corporateReduction then DRD.ratio 30 100 p.amountEligible else 0
    .expenseAndOver60Months (p.amountEligible-v) v

def develop : Article "US:616" := ⟨direct MineExpense.development expense⟩

inductive Recovery where
  | produces (electAll : Bool)
  | royalty
  | disposed (gainAfterExceptions : Nat) (section1254 : Bool)
  deriving Repr, ToJson, FromJson
structure Exploration where
  event : Recovery
  unrecoveredDeductions : Nat
  depletionOtherwise : Nat
  stagePropertyAndAllOtherElectionsConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure RecoveryResult where
  income : Nat
  basisAdded : Nat
  depletionBlockedNoBasisReduction : Nat
  allowedDepletion : Nat
  unrecovered : Nat
  need1254 : Bool
  deriving Repr, ToJson, DecidableEq

def recover (s : Exploration) :=
  let before := s.unrecoveredDeductions
  match s.event with
  | .produces true => RecoveryResult.mk before before 0 s.depletionOtherwise 0 false
  | .disposed gain other =>
    let r := if other then 0 else min before gain
    ⟨r,0,0,0,before-r,other⟩
  | _ =>
    let held := min s.depletionOtherwise before
    ⟨0,0,held,s.depletionOtherwise-held,before-held,false⟩

def explore : Article "US:617" :=
  ⟨direct (fun q : MineExpense ⊕ Exploration => match q with
     | .inl x => !x.development
     | .inr x => x.stagePropertyAndAllOtherElectionsConfirmed)
    (fun q => match q with | .inl x => Sum.inl (expense x) | .inr x => Sum.inr (recover x))⟩

theorem cost_recovery (s : Exploration) :
    let r := recover s
    r.depletionBlockedNoBasisReduction + r.income + r.unrecovered = s.unrecoveredDeductions := by
  simp only [recover]; split <;> simp <;> grind

def evaluateRecovery (s : Exploration) : Except String RecoveryResult := do
  if !s.stagePropertyAndAllOtherElectionsConfirmed then throw "Review election, property and amounts before applying §617"
  return recover s
def recoveryCase (includeAll : Bool) : Exploration :=
  ⟨.produces includeAll,45000,17000,true⟩

end TaxLaw.Extraction
