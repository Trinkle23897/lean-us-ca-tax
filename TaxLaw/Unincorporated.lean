import TaxLaw.EntityElection
import TaxLaw.Options

namespace TaxLaw.StateOwner
open Lean SourceReading
open California (Date)
open California.Enterprise (llcFee llcEstimatePenalty annualLP_LLC_LLP)

inductive Form where | lp | llc | llp
  deriving DecidableEq, Repr, ToJson, FromJson

structure WindingUp where
  precedingTimelyFinal : Date
  appropriateSOSFiling : Date
  neverResumedBusiness : Bool
  deriving Repr, ToJson, FromJson

def finished (w : WindingUp) :=
  w.neverResumedBusiness &&
    w.appropriateSOSFiling.stamp < (ISO.afterMonths w.precedingTimelyFinal 12).stamp

structure CallUp where
  soleOwnerOnActiveUSServiceUnderExecutiveOrder : Bool
  trainingProcessingOnlyOrPCS : Bool
  receipts : Nat
  expenses : Nat
  ceases : Bool
  deriving Repr, ToJson, FromJson

def deployed (q : CallUp) (income : Nat) :=
  income ≤ 250000 && q.soleOwnerOnActiveUSServiceUnderExecutiveOrder &&
    !q.trainingProcessingOnlyOrPCS && (q.receipts < q.expenses || q.ceases)

structure LLCGroup where
  overlappingCapitalBP : Nat
  overlappingProfitsBP : Nat
  otherMembersQualifiedAndPurposeConfirmed : Bool
  ftbDeterminesThisIsTheSingleAggregate : Bool
  additionalIncomeUnderElection : Nat
  deriving Repr, ToJson, FromJson

def combine (c : LLCGroup) :=
  (5000 < c.overlappingCapitalBP || 5000 < c.overlappingProfitsBP) &&
    c.otherMembersQualifiedAndPurposeConfirmed && c.ftbDeterminesThisIsTheSingleAggregate

structure Business where
  kind : Form
  /-- Excludes LLCs taxed as corporations and exempt LLCs. -/
  definitionAndFamilyOfReturnChecked : Bool
  active : Bool
  filingRequired : Bool
  registeredAnyDay : Bool
  starts : Date
  ends : Date
  closing : Option WindingUp
  /-- SOS accepted a qualifying first-year short form (Corp. 17707.02).
      No right to a refund of annual tax or fees already paid. -/
  acceptedFirstYearShortCancellation : Bool
  stateGrossIncome : Int
  stateCOGS : Nat
  tieredIncomeAlreadySubjectToLLCFee : Nat
  service : Option CallUp
  group : Option LLCGroup
  priorFee : Option Nat
  paidTimelyFee : Nat
  deriving Repr, ToJson, FromJson

def connected (r : Business) :=
  r.registeredAnyDay || (r.active && (r.kind == .llc || r.filingRequired))
def shortInactive (r : Business) :=
  !r.active && civilDay r.ends - civilDay r.starts < 15
def closedOut (r : Business) := !r.active && r.closing.any finished
def ownIncome (r : Business) :=
  (r.stateGrossIncome + r.stateCOGS - r.tieredIncomeAlreadySubjectToLLCFee).toNat
def groupFeeBase (r : Business) := ownIncome r +
  (r.group.map (fun c => if combine c then c.additionalIncomeUnderElection else 0)).getD 0
def limitedTax (r : Business) := annualLP_LLC_LLP (connected r)
  (shortInactive r || closedOut r ||
    (r.kind == .llc && (r.acceptedFirstYearShortCancellation ||
      r.service.any (fun a => deployed a (ownIncome r)))))

def entityScope (k : Form) (x : Business) :=
  x.definitionAndFamilyOfReturnChecked && x.kind == k && x.starts.year == 2025 &&
  x.starts.valid && x.ends.valid && x.starts.stamp ≤ x.ends.stamp

def tax (k : Form) := direct (entityScope k) limitedTax
def shortTerm (k : Form) := direct (entityScope k) shortInactive
def closing (k : Form) := direct (entityScope k) closedOut
def lp : Article "CA:17935" := ⟨tax .lp⟩
def lp15 : Article "CA:17936" := ⟨shortTerm .lp⟩
def lpLast : Article "CA:17937" := ⟨closing .lp⟩
def llc : Article "CA:17941" := ⟨tax .llc⟩
def llc15 : Article "CA:17946" := ⟨shortTerm .llc⟩
def llcLast : Article "CA:17947" := ⟨closing .llc⟩
def llp : Article "CA:17948" := ⟨tax .llp⟩
def llp15 : Article "CA:17948.2" := ⟨shortTerm .llp⟩
def llpLast : Article "CA:17948.3" := ⟨closing .llp⟩

/-- Pair of effective SOS filing date and acknowledgement deadline. -/
def registration : Article "CA:17944" := ⟨direct
  (fun dates : Date × Date => dates.1.valid && dates.2.valid && dates.1.stamp ≤ dates.2.stamp)
  (fun dates => (dates.2, California.Statute.plusDays 21 dates.1))⟩

def fee (r : Business) :=
  if r.kind == .llc && limitedTax r > 0 then llcFee (groupFeeBase r) else 0

def studyIrrelevant : Article "CA:17943" := ⟨direct
  (fun x : Business × Bool => entityScope .llc x.1) (fun x => fee x.1)⟩

theorem inactivity (x : Business) (h : shortInactive x = true ∨ closedOut x = true) :
    limitedTax x = 0 ∧ fee x = 0 := by
  rcases h with h | h <;> simp [limitedTax,fee,h,annualLP_LLC_LLP]

def estimate (r : Business) := r.kind == .llc &&
  (ISO.afterMonths {r.starts with day := 15} 5).stamp ≤ r.ends.stamp

def late (r : Business) := (llcEstimatePenalty (fee r) r.paidTimelyFee r.priorFee (estimate r)).toNat

theorem safe (r : Business) (n : Nat) (k : r.priorFee = some n)
    (paid : r.paidTimelyFee ≥ n) : late r = 0 := by
  simp [late,llcEstimatePenalty,k,paid]

structure Charges where
  activityOrRegistration : Bool
  annual : Nat
  totalForFee : Nat
  jointAndSeveral : Bool
  feeDue : Nat
  needsEstimate : Bool
  unpaidFee : Nat
  estimatedPenalty : Nat
  noRecoveryViaShortCancellation : Bool
  deriving DecidableEq, Repr, ToJson

def charged (r : Business) := Charges.mk (connected r) (limitedTax r)
  (if r.kind == .llc then groupFeeBase r else 0) (r.group.any combine)
  (fee r) (estimate r && fee r > 0) (fee r-r.paidTimelyFee) (late r)
  r.acceptedFirstYearShortCancellation

def expense : Article "CA:17942" := ⟨direct (entityScope .llc) charged⟩

def computeCharges (r : Business) : Except String Charges := do
  if !entityScope r.kind r || civilDay r.ends - civilDay r.starts ≥ 365 then
    throw "Verify 2025 taxable period, classification, and applicable entity return"
  if let some w := r.closing then
    let d := ISO.afterMonths w.precedingTimelyFinal 12
    if !w.precedingTimelyFinal.valid || !w.appropriateSOSFiling.valid || !d.valid ||
       w.precedingTimelyFinal.stamp < r.starts.stamp || (w.neverResumedBusiness && r.active) ||
       w.appropriateSOSFiling.stamp < w.precedingTimelyFinal.stamp ||
       w.appropriateSOSFiling.stamp == d.stamp then
      throw "Determine timeliness, actual SOS procedure and anniversary boundary"
  if r.tieredIncomeAlreadySubjectToLLCFee > (r.stateGrossIncome + r.stateCOGS).toNat ||
      (r.acceptedFirstYearShortCancellation && (r.active || groupFeeBase r > 0)) ||
      (r.kind != .llc && (r.service.isSome || r.acceptedFirstYearShortCancellation ||
        r.group.isSome || r.priorFee.isSome || r.paidTimelyFee > 0)) then
    throw "Review entity-specific relief, state sourcing and tiered interests"
  if let some c := r.group then
    if c.overlappingCapitalBP > 10000 || c.overlappingProfitsBP > 10000 ||
        (c.ftbDeterminesThisIsTheSingleAggregate && (!combine c || limitedTax r == 0)) then
      throw "Verify common control, administrative determination and other obligors"
  return charged r

def facts (n : Nat) : Business :=
  ⟨.llc,true,true,true,true,⟨2025,1,1⟩,⟨2025,12,31⟩,none,false,n,0,0,none,none,none,0⟩

def dormant (k : Form) (day : Nat) :=
  {facts 0 with kind := k, active := false, ends := ⟨2025,1,day⟩}
def reserveDuty (n : Nat) :=
  {facts n with service := some ⟨true,false,n,n+1000,false⟩,priorFee := some 0}
def combineOther (ok : Bool) :=
  {facts 180000 with group := some ⟨5000,5001,true,ok,120000⟩}

theorem two_thresholds :
    limitedTax (dormant .lp 15) = 0 ∧ limitedTax (dormant .lp 16) = 800 ∧
    fee (reserveDuty 250000) = 0 ∧ fee (reserveDuty 250001) = 900 ∧
    fee (combineOther false) = 0 ∧ fee (combineOther true) = 900 := by decide +kernel

end TaxLaw.StateOwner
