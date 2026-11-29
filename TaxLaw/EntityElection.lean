import TaxLaw.PassThrough
import TaxLaw.FederalCutoff

namespace TaxLaw.StateOwner
open Lean SourceReading PassThrough
open California (Date)

/-- §164(b)(6) legislative events, supplied for a particular text version. -/
structure Law where
  year : Nat
  extended : Bool
  repealedIn : Option Nat

def lastYear (renewed : Bool) := if renewed then 2030 else 2025

def eligibleYear (renewed : Bool) (x : Law) :=
  (if renewed then x.extended && x.year ≥ 2026 else x.year ≥ 2021) &&
    x.year ≤ lastYear renewed && !x.repealedIn.any (fun yr => yr < x.year)

def projectedRepeal (renewed : Bool) (x : Law) : Date :=
  let last := lastYear renewed
  ⟨min last (x.repealedIn.getD last) + 1,12,1⟩

def operation (renewed : Bool) := direct (fun _ => true)
  (fun x => (eligibleYear renewed x, projectedRepeal renewed x))

def expires : Article "CA:19906" := ⟨operation false⟩
def extended : Article "CA:19916" := ⟨operation true⟩

theorem distinct_years (x : Law) (h : eligibleYear true x = true) : eligibleYear false x = false := by
  simp [eligibleYear,lastYear] at *; grind

def referred : Article "CA:19907" := ⟨direct (fun _ => true) Conform.specified⟩

/-- The old 7704 test (modified by 17008.5) is explicit in BOTH parts. -/
def qualifyingEntity (e : EntityElection) :=
  entityEligible {e with doingBusiness := true, returnRequired := true}

def entityUse (renewed : Bool) := direct (fun t : Law × EntityElection => eligibleYear renewed t.1)
  (fun t => qualifyingEntity t.2)
def eligibleOld : Article "CA:19902" := ⟨entityUse false⟩
def eligibleNew : Article "CA:19912" := ⟨entityUse true⟩

def netAmount (e : EntityElection) := (e.members.map consentingAmount).sum
def requiredCents (firstRequired : Bool) (e : EntityElection) :=
  if firstRequired then max 100000 (50*e.previousTax) else 0
def shortCents (required : Bool) (e : EntityElection) :=
  requiredCents required e - 100*e.firstPaidByApplicableJuneDeadline

def allowed (renewed firstRequired : Bool) (e : EntityElection) :=
  entityEligible e && e.timelyOriginalElection && (renewed || shortCents firstRequired e == 0)

theorem old_agreement (e : EntityElection) :
    allowed false true e = true ↔ (PassThrough.elective e).isSome = true := by
  rw [PassThrough.conditions]
  simp [allowed, shortCents, requiredCents]
  grind

theorem shortfall (e : EntityElection) (g : entityEligible e = true)
    (o : e.timelyOriginalElection = true) (h : shortCents true e > 0) :
    allowed true true e = true ∧ allowed false true e = false := by
  simp [allowed,g,o]; omega

def amount (net : Nat) := (93*net + 500) / 1000

/-- Whole-dollar convention and no negative credit posted. Divide by
    consenting QNI, NOT the head count, total earnings or capital held. -/
def reduction (short share qni : Nat) :=
  if qni == 0 then 0 else (short*share + 400*qni)/(800*qni)

structure Credit where
  countedIncome : Nat
  grossCredit : Nat
  computedReduction : Nat
  allowable : Nat
  deriving DecidableEq, Repr, ToJson

def credit (short qni : Nat) (m : Share) :=
  let s := consentingAmount m
  let tax := amount s
  let red := reduction short s qni
  Credit.mk s tax red (tax-red)

theorem no_overcredit (u n : Nat) (q : Share) :
    (credit u n q).allowable ≤ amount (consentingAmount q) ∧
    (q.consent = false → (credit u n q).allowable = 0) := by
  constructor
  · simp only [credit]; omega
  · intro h; simp [credit, nonconsent q h, amount]

structure Computation where
  firstCents : Nat
  unpaidFirstCents : Nat
  bindingElection : Bool
  qualifiedNet : Nat
  additionalTax : Nat
  originalDueBalance : Nat
  excessOrUnapplied : Nat
  byOwner : List Credit
  deriving DecidableEq, Repr, ToJson

def outcome (renewed first : Bool) (e : EntityElection) :=
  let missed := shortCents first e
  let ok := allowed renewed first e
  let net := if ok then netAmount e else 0
  let total := amount net
  let paid := e.firstPaidByApplicableJuneDeadline
  Computation.mk (requiredCents first e) missed ok net total (total-paid) (paid-total)
    (if ok then e.members.map (credit (if renewed then missed else 0) net) else [])

structure Year where
  law : Law
  hasJuneInstallment : Bool
  facts : EntityElection

def election (renewed : Bool) (y : Year) :=
  outcome renewed (y.hasJuneInstallment && y.law.year ≥ 2022) y.facts

def covered (renewed : Bool) (y : Year) := eligibleYear renewed y.law

def rule (renewed : Bool) := direct (covered renewed) (election renewed)
def electiveOld : Article "CA:19900" := ⟨rule false⟩
def electiveNew : Article "CA:19910" := ⟨rule true⟩

def payable (renewed : Bool) := direct (covered renewed) (fun y =>
  let r := election renewed y
  (r.bindingElection, r.firstCents, r.originalDueBalance, r.excessOrUnapplied))
def paidOld : Article "CA:19904" := ⟨payable false⟩
def paidNew : Article "CA:19914" := ⟨payable true⟩

def recipientYear (renewed fiscalIntoNextOwnerYear : Bool) (entityYear : Nat) :=
  if fiscalIntoNextOwnerYear && entityYear == lastYear renewed then entityYear + 1 else entityYear

structure Claim where
  entity : Year
  qualifiedFiscalLastYear : Bool
  memberIndex : Nat
  netTaxLeft : Nat
  netAfterAllCredits : Nat

def useOnOriginal (renewed : Bool) (x : Claim) :=
  let y := recipientYear renewed x.qualifiedFiscalLastYear x.entity.law.year
  let award := (election renewed x.entity).byOwner[x.memberIndex]?
  award.map fun a =>
    let used := min a.allowable x.netTaxLeft
    (y,used,a.allowable-used,y+5,x.netAfterAllCredits+(if y ≥ 2022 then used else 0))

def allowance (renewed : Bool) :=
  direct (fun x : Claim => covered renewed x.entity) (useOnOriginal renewed)
def ownerOld : Article "CA:17052.10" := ⟨allowance false⟩
def ownerNew : Article "CA:17052.11" := ⟨allowance true⟩

theorem fiscal_expiry : recipientYear false true 2025 = 2026 ∧
    recipientYear true true 2030 = 2031 ∧ carryValid 2031 2036 = true := by decide +kernel

/-- Comparison only, NOT a full 2026 return. -/
structure Years where
  before : Computation
  after : Computation
  deriving DecidableEq, Repr, ToJson

def compareYears (e : EntityElection) : Except String Years := do
  if e.members.length > 200 || e.members.isEmpty then throw "Review list of consenting and other members"
  let before := outcome false true e
  let after := outcome true true e
  if after.byOwner.any (fun c => c.computedReduction > c.grossCredit) then
    throw "Reduction exceeds credit, review reporting"
  return ⟨before,after⟩

def exampleFTB (paid : Nat := 10000) : EntityElection :=
  let m := Share.mk .individual true 100000 0
  ⟨.partnership,true,true,false,false,[{m with consent := false},m,m,m],true,46500,paid⟩

theorem published_reduction :
    let e := exampleFTB 10000
    let r := outcome true true e
    r.additionalTax = 27900 ∧ r.unpaidFirstCents = 1325000 ∧ r.originalDueBalance = 17900 ∧
    r.byOwner.map Credit.allowable = [0,8748,8748,8748] ∧
    (outcome false true e).bindingElection = false := by decide +kernel

end TaxLaw.StateOwner
