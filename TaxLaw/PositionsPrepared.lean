import TaxLaw.PassThroughDue
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
structure Position where
  causedUnderstatementPayableOrExcessClaim : Bool
  knewOrShouldKnow : Bool
  shelterOrReportable : Bool
  moreLikelySustainedReasonable : Bool
  adequateOrdinaryDisclosure : Bool
  reasonableBasis : Bool
  substantialAuthority : Bool
  goodFaithAndCause : Bool
  willfulOrRecklessCaused : Bool
  caListedOrUndisclosedReportableOrGross : Bool
  feeIncome : Nat
  alreadyPaidOrdinaryCents : Nat
  finalDeterminationNoUnderstatement : Bool
  deriving Repr,FromJson,ToJson
def support (p : Position) :=
  if p.shelterOrReportable then p.moreLikelySustainedReasonable
  else if p.adequateOrdinaryDisclosure then p.reasonableBasis else p.substantialAuthority
def ordinary (p : Position) :=
  p.causedUnderstatementPayableOrExcessClaim && p.knewOrShouldKnow && !support p && !p.goodFaithAndCause
structure Assessment where
  initialOrdinaryCents : Nat
  additionalRecklessCentsAfterPaidOrdinary : Nat
  abateAndRefundAmountsPaid : Bool
  deriving Repr,ToJson,DecidableEq
def atRates (state guide : Bool) (p : Position) : Assessment :=
  if p.finalDeterminationNoUnderstatement then ⟨0,0,true⟩ else
  let reduced := state && !p.caListedOrUndisclosedReportableOrGross
  let base := if ordinary p then
    max (if reduced then 25000 else 100000) ((if guide && reduced then 75 else 50)*p.feeIncome) else 0
  let stronger := if p.willfulOrRecklessCaused && p.causedUnderstatementPayableOrExcessClaim then
    max 500000 ((if state && guide then 50 else 75)*p.feeIncome) - p.alreadyPaidOrdinaryCents else 0
  ⟨base,stronger,false⟩
def preparer : Article "US:6694" := ⟨onFacts (atRates false false)⟩
/-- RTC §19166 by reference and FTB 1024 give different fee fractions.
    Return both readings and no single decision if amounts diverge. -/
def stateClear (p : Position) :=
   let law := atRates true false p
   if law = atRates true true p then some law else none
def statePosition : Article "CA:19166" := ⟨onFacts stateClear⟩
theorem conflict_refused (p : Position) (h : atRates true false p ≠ atRates true true p) :
    stateClear p = none := by simp [stateClear,h]
theorem cleared (a b : Bool) (p : Position) (h : p.finalDeterminationNoUnderstatement) :
    atRates a b p = ⟨0,0,true⟩ := by simp [atRates,h]
structure Compared where
  federal : Assessment
  caByCrossReference : Assessment
  caFTB1024Table : Assessment
  commonCAModel : Option Assessment
  deriving Repr,ToJson,DecidableEq
def assess (p : Position) : Except String Compared :=
  .ok ⟨atRates false false p,atRates true false p,atRates true true p,stateClear p⟩
def prepared (amount : Nat) (adequate : Bool) : Position :=
  ⟨true,true,false,false,adequate,true,false,false,false,false,amount,0,false⟩
end TaxLaw.Preparers
