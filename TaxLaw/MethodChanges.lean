import TaxLaw.SupplyAccounts
import TaxLaw.ContractMethod
import TaxLaw.StatementYear

namespace TaxLaw.Accounts
open Lean SourceReading

/-- One trade. Run independently for separately accounted trades;
    other and hybrid methods require affirmative authorization. -/
inductive Method where | cash | accrual | other | hybrid
  deriving DecidableEq
structure Practice where
  previous : Option Method
  clearlyReflects : Bool
  sought : Method
  previousConsentToChange : Bool
  separateAuthority : Bool
  cashBanned : Bool
  permittedSpecial : Bool
  requestFiled : Bool

def regularAdvice (p : Practice) :=
  let can := match p.sought with
    | .cash => !p.cashBanned
    | .accrual => true
    | _ => p.permittedSpecial
  let governmentMethod := p.previous.isNone || !p.clearlyReflects
  (governmentMethod, can && (p.previous == some p.sought || p.previousConsentToChange || p.separateAuthority),
    !p.requestFiled && !p.previousConsentToChange)
def periodMethod : Article "US:446" := ⟨direct (fun _ => true) regularAdvice⟩
def regularMethod : Article "CA:24651" := ⟨periodMethod.rule⟩

theorem no_avoidance (p : Practice) (n : p.sought = .cash) (h : p.cashBanned) :
    (regularAdvice p).2.1 = false := by simp [regularAdvice,n,h]

structure Control where
  persons : Nat
  commonDirectOrIndirect : Bool
  requiredPreventEvasionOrReflect : Bool
  intangibleTransferredOrLicensed : Bool
  bestIsAggregateOrRealisticAlternative : Bool
  waterEdgeOverride : Bool

def controlled (x : Control) := 2 ≤ x.persons && x.commonDirectOrIndirect
def allocation (x : Control) :=
  (x.requiredPreventEvasionOrReflect,x.intangibleTransferredOrLicensed,
   x.intangibleTransferredOrLicensed && x.bestIsAggregateOrRealisticAlternative)
def reassignment : Article "US:482" := ⟨direct controlled allocation⟩
def waterEdge : Article "CA:24725" := ⟨branch controlled Control.waterEdgeOverride
  (fun x => some (allocation x)) (fun _ => none)⟩
def spouses : Article "CA:17555" :=
  ⟨direct (fun z : Bool × Bool => z.1 && z.2) (fun _ => "FTBMayReallocateGrossIncome")⟩

structure Correction where
  differentMethod : Bool
  taxpayerInitiated : Bool
  omittedLessDuplicate : Int
  preStatuteAmount : Int
  regulatedPeriod : Nat
  revocationEligible : Bool
  attributableToRevocation : Bool

def catchup (ca : Bool) (x : Correction) :=
  (x.omittedLessDuplicate+(if x.taxpayerInitiated then x.preStatuteAmount else 0),
   if !ca && x.revocationEligible && x.attributableToRevocation then 6 else x.regulatedPeriod)

structure Ceiling where
  incomeIncrease : Nat
  primaryTaxIncrease : Nat
  priorTwoSameMethod : Bool
  spreadingIncrease : Nat
  consecutiveReconstructedYears : Nat
  changesWithResidual : Nat

def limited (x : Ceiling) :=
  let basic := x.primaryTaxIncrease
  if x.incomeIncrease ≤ 3000 then basic else
    min (if x.priorTwoSameMethod then min basic x.spreadingIncrease else basic)
      (if x.consecutiveReconstructedYears > 0 then x.changesWithResidual else basic)

def corrections : Article "US:481" :=
  ⟨direct (fun q : Correction × Ceiling => q.1.differentMethod && q.1.regulatedPeriod > 0)
    (fun q => (catchup false q.1,limited q.2))⟩

theorem corrections_cap (x : Ceiling) :
    limited x ≤ x.primaryTaxIncrease ∧ (x.incomeIncrease = 3000 → limited x = x.primaryTaxIncrease) := by
  unfold limited; split <;> simp_all <;> split <;> omega

/-- Net corrections expressed as signed numerators over the number
    of periods. The historical switch and tax-year counts are facts. -/
def compensationChange (date : Nat) (forced : Bool) (net : Int) :=
  (date ≥ 20020101 |> decide, if forced && date ≥ 20020101 then some (net,3) else none)
def payChange : Article "CA:17563.5" := ⟨direct (fun _ => true)
  (fun q : Nat × Bool × Int => compensationChange q.1 q.2.1 q.2.2)⟩
def payReprint : Article "CA:17563.5" := payChange
def corporationPay : Article "CA:24685.5" := ⟨payChange.rule⟩
def earlierSwitch : Article "CA:24685" :=
  ⟨direct (fun q : Bool × Int × Nat × Nat => q.1 && q.2.2.2 > 0)
    (fun q => (true,true,q.2.1-q.2.2.1,min 2 q.2.2.2))⟩

def reportYear (specified : Bool) (e : Alt.Accrual) :=
  Alt.deemedYear (if specified then {e with bookRevenueYear := none} else e)
def creditCard : Article "CA:24661.4" :=
  ⟨direct (fun x : Bool × Alt.Accrual => !x.2.specialMethodOutsidePartVP) (fun x => reportYear x.1 x.2)⟩

theorem no_acceleration (e : Alt.Accrual) (d : !e.accruedSolelyByDeathInFinalPeriod) :
    reportYear true e = Alt.allEvents e := by
  have j : Alt.earlier (Alt.allEvents e) none = Alt.allEvents e := by
    cases Alt.allEvents e <;> rfl
  have f : e.accruedSolelyByDeathInFinalPeriod = false := by simpa using d
  simp only [reportYear,Alt.deemedYear,↓reduceIte,f,Bool.false_eq_true]
  split
  · rfl
  · exact j

/-- Pre-expansion §460(e), incorporated by California. Do not
    shorten the contract's ACTUAL taxable year. -/
def inState (p : Alt.Contract) : Alt.Selected :=
  let long := !p.completedInEntryYear
  let home := Alt.homeContract p
  let test := long && !home
  let pcm := if !test || Alt.smallContract p then 0 else if Alt.residential p then 70 else 100
  ⟨long,false,long && home,pcm,test,test && Alt.smallContract p,
   long && home && (!p.receipts448c || p.estimatedMonths > 24)⟩

def projects : Article "CA:17564" := ⟨direct Alt.validContract inState⟩
def construction : Article "CA:24673.2" := ⟨projects.rule⟩
def boardPower : Article "CA:24673" :=
  ⟨branch (fun x : Bool × Bool × Bool × Bool => x.1 && x.2.1 && x.2.2.1)
     (fun x => x.2.2.2) (fun _ => true) (fun _ => false)⟩

structure Build where
  federal : Alt.Selected
  state : Alt.Selected
  deriving Repr, ToJson, DecidableEq
def compare (p : Alt.Contract) : Except String Build := do
  let us ← Alt.buildingTest p
  return ⟨us,inState p⟩
def building := Alt.firstPeriod
abbrev Project := Alt.Contract

theorem construction_cutoff :
    (inState (building false)).regularMinimumPCMpercent = 70 ∧
    (inState (building true)).regularMinimumPCMpercent = 70 ∧
    (Alt.requiredMethod (building true)).regularMinimumPCMpercent = 0 := by decide +kernel

end TaxLaw.Accounts
