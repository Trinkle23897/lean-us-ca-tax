import TaxLaw.BondAmortization
import TaxLaw.BusinessDays

namespace TaxLaw.DebtCost
open SourceReading California Lean

structure Political where
  partyDebtor : Bool
  qualifyingBank : Bool
  accrualOrdinaryBonaFideReceivable : Bool
  ordinaryReceivablesInAccrualYear : Nat
  fromPoliticalParties : Nat
  substantialContinuingCollection : Bool
  deriving Repr, ToJson, FromJson

def protectedParty (x : Political) := x.qualifyingBank || (x.accrualOrdinaryBonaFideReceivable &&
  x.fromPoliticalParties*10 > x.ordinaryReceivablesInAccrualYear*3 &&
  x.substantialContinuingCollection)
def partyBan (x : Political) := x.partyDebtor && !protectedParty x

theorem party_thirty (x : Political) (p : x.partyDebtor = true) (b : x.qualifyingBank = false)
    (atMost : x.fromPoliticalParties*10 ≤ x.ordinaryReceivablesInAccrualYear*3) :
    partyBan x = true := by simp [partyBan,protectedParty,b,p,Nat.not_lt.mpr atMost]

def politicalRule := checked Political.partyDebtor protectedParty (fun _ => true)
  (fun _ => false) partyBan (by intros x h; simp [partyBan,h])
def losses : Article "US:271" := ⟨politicalRule⟩
def partyDebts : Article "CA:24434" := ⟨politicalRule⟩

inductive Character where
  | none | ordinary | shortTermCapital | refer165g582 | agencyApprovalRequired
  deriving Repr, ToJson, DecidableEq

structure Debt where
  political : Political
  validDebtWithBasis : Nat
  security165g2C : Bool
  corporate : Bool
  businessWhenMadeAcquiredOrLost : Bool
  stateFinancialUnder24348 : Bool
  becameWhollyWorthless : Bool
  unrecoverableThisYear : Nat
  chargedOffThisYear : Nat
  agentAllowsPartial : Bool
  deriving Repr, ToJson, FromJson

def loss (state : Bool) (x : Debt) : Character × Nat :=
  let partialAmount := min x.validDebtWithBasis (min x.unrecoverableThisYear x.chargedOffThisYear)
  if partyBan x.political then (.none,0)
  else if x.security165g2C then (.refer165g582,0)
  else if !x.corporate && !x.businessWhenMadeAcquiredOrLost then
    if x.becameWhollyWorthless then (.shortTermCapital,x.validDebtWithBasis) else (.none,0)
  else if x.becameWhollyWorthless then (.ordinary,if state && x.stateFinancialUnder24348
    then min x.chargedOffThisYear x.validDebtWithBasis else x.validDebtWithBasis)
  else if partialAmount == 0 then (.none,0)
  else if x.agentAllowsPartial then (.ordinary,partialAmount)
  else (.agencyApprovalRequired,partialAmount)

theorem cannotPartlyClaim (x : Debt) (s : Bool)
    (i : x.corporate = false) (b : x.businessWhenMadeAcquiredOrLost = false)
    (e : x.security165g2C = false) (p : x.becameWhollyWorthless = false) :
    loss s x = (.none,0) := by simp [loss,i,b,e,p]

def badDebt : Article "US:166" := ⟨direct (fun _ => true) (loss false)⟩
def stateLoss : Article "CA:24347" := ⟨direct Debt.corporate (loss true)⟩

inductive BankChoice where
  | direct (x : Debt)
  | reserve (bank581 approvedByFTB : Bool) (reasonableAddition585 : Nat)
def financial : Article "CA:24348" := ⟨direct (fun t : BankChoice => match t with
  | .direct d => d.corporate && d.stateFinancialUnder24348
  | .reserve b a _ => b && a)
  (fun t => match t with | .direct d => loss true d | .reserve _ _ n => (.ordinary,n))⟩

inductive Charge where
  | part11 | incomeOrProfitOrEliminatedDividend
  | localBenefit (interestMaintenance : Nat)
  | federalStamp | otherTaxOrLicense
  | salesUse (businessOr212 credit23612 : Bool) (acquired : Option Bool)

inductive TaxCost where
  | deduct (amount : Nat) | increaseCost (amount : Nat) | reduceProceeds (amount : Nat)
  | reviewTradeDeduction | reviewCredit

def route (c : Charge) (n : Nat) : TaxCost := match c with
  | .part11 | .incomeOrProfitOrEliminatedDividend => .deduct 0
  | .localBenefit upkeep => .deduct (min n upkeep)
  | .federalStamp => .reviewTradeDeduction
  | .salesUse _ true _ => .reviewCredit
  | .salesUse _ _ (some true) => .increaseCost n
  | .salesUse _ _ (some false) => .reduceProceeds n
  | .salesUse b _ none => .deduct (if b then n else 0)
  | .otherTaxOrLicense => .deduct n

def corpTaxes : Article "CA:24345" := ⟨direct (fun _ : Charge × Nat => true)
  (fun x => route x.1 x.2)⟩

structure Sale where
  taxYearStart : Date
  transfer : Date
  taxYearEndInclusive : Date
  levy : Nat
  buyer : Bool
  cashMethodOtherPartyLiable : Bool
  accrualWithout24681ElectionNoYearToDeduct : Bool

def allocate (x : Sale) :=
  let days := civilDay x.taxYearEndInclusive + 1 - civilDay x.taxYearStart
  let before := civilDay x.transfer - civilDay x.taxYearStart
  let seller := min x.levy ((x.levy*before+days/2)/days)
  (seller,x.levy-seller)

theorem real_conserved (x : Sale) : (allocate x).1+(allocate x).2=x.levy := by
  simp only [allocate]; omega

def propertyTax : Article "CA:24346" := ⟨direct (fun x : Sale => x.taxYearStart.valid &&
  x.taxYearEndInclusive.valid && x.transfer.valid2025 && x.taxYearStart.stamp ≤ x.transfer.stamp &&
    x.transfer.stamp ≤ x.taxYearEndInclusive.stamp)
  (fun x => (if x.buyer then (allocate x).2 else (allocate x).1,
    if x.cashMethodOtherPartyLiable || x.accrualWithout24681ElectionNoYearToDeduct
    then some x.transfer else none))⟩

end TaxLaw.DebtCost
