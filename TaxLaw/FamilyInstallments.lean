import TaxLaw.PlanGuarantee
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
inductive HeldAs where
  | sole | partnership | votingCorporation
  deriving Repr,ToJson,FromJson,DecidableEq
structure Inheritance where
  citizenOrResident : Bool
  gross : Nat
  allowed2053And2054 : Nat
  asBusiness : HeldAs
  carryingOn : Bool
  countedOwners : Nat
  includedCapitalOrVotingBps : Nat
  estateBusinessValue : Nat
  passivePortion : Nat
  tax2001AfterCredits : Nat
  validElectionOrdinaryTerms : Bool
  selectedMonthsDelay : Nat
  installments : Nat
  netDispositionsAndWithdrawalsAfterExceptions : Nat
  deriving Repr,ToJson,FromJson
def closely (i : Inheritance) :=
  i.carryingOn && (i.asBusiness == .sole || i.countedOwners ≤ 45 || i.includedCapitalOrVotingBps ≥ 2000)
def adjusted (i : Inheritance) := i.gross-i.allowed2053And2054
def activeValue (i : Inheritance) := i.estateBusinessValue-i.passivePortion
def maySplit (i : Inheritance) :=
  i.citizenOrResident && closely i && i.validElectionOrdinaryTerms &&
  100*activeValue i > 35*adjusted i && 2 ≤ i.installments && i.installments ≤ 10 &&
  i.selectedMonthsDelay ≤ 60
theorem strict_family (x : Inheritance) (eq : 100*activeValue x = 35*adjusted x) :
    maySplit x = false := by simp [maySplit,eq]
def stopped (i : Inheritance) :=
  maySplit i && 2*i.netDispositionsAndWithdrawalsAfterExceptions ≥ i.estateBusinessValue
structure Ceiling where
  qualified : Bool
  maximumTaxInitiallyWholeDollars : Nat
  unpaidAcceleratesUponDemand : Bool
  deriving Repr,ToJson,DecidableEq
def initialFamily (i : Inheritance) : Ceiling :=
  let n := i.tax2001AfterCredits
  ⟨maySplit i,if maySplit i then min n (n*activeValue i/adjusted i) else 0,stopped i⟩
def familyEstate : Article "US:6166" := ⟨onFacts initialFamily⟩
theorem disposal_inclusive (x : Inheritance)
    (q : maySplit x) (half : 2*x.netDispositionsAndWithdrawalsAfterExceptions = x.estateBusinessValue) :
    (initialFamily x).unpaidAcceleratesUponDemand = true := by simp [initialFamily,stopped,q,half]
def lateEstate (missedPaymentDollars lateMonthsOrParts : Nat) :=
  (decide (lateMonthsOrParts > 6), if lateMonthsOrParts ≤ 6 then 5*missedPaymentDollars*lateMonthsOrParts else 0,
   decide (0 < lateMonthsOrParts ∧ lateMonthsOrParts ≤ 6))
def estatePostpone (i : Inheritance) : Except String Ceiling := do
  if i.gross ≤ i.allowed2053And2054 || i.estateBusinessValue>i.gross || i.passivePortion>i.estateBusinessValue ||
      i.countedOwners==0 || i.includedCapitalOrVotingBps>10000 then
    throw "Invalid estate values. Use one closely held interest with no alternative elections or valuation issues."
  return initialFamily i
def familyValue (passive removed : Nat) : Inheritance :=
  ⟨true,31000000,1000000,.partnership,true,46,2000,12000000,passive,5000000,true,60,10,removed⟩
end TaxLaw.Additions
