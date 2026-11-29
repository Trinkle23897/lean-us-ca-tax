import TaxLaw.TrustIncome
import TaxLaw.ResidencyFlow

namespace TaxLaw.TrustIncome
open Lean SourceReading

/-- Domestic trust or estate and one resident beneficiary. Only
    ordinary and exempt investment interest, no PAB or other AMT
    preferences. No expenses, grants, withholding or state tax
    payments deductible this year. One calendar-year trustee,
    all taxed in CA. Any next-year payment is discretionary. -/
structure Cash where
  kind : Kind
  ordinary : Nat
  interestExemptBoth : Nat
  requiredNow : Nat
  discretionaryCurrent : Nat
  dayOfNextYear : Nat
  nextPayment : Nat
  federalElection65 : Bool
  nonIncomeCorpusDistributed : Bool
  beneficiaryWages : Nat
  singleBeneficiaryNoOtherItemsAndAllElectionsVerified : Bool
  deriving Repr, ToJson, FromJson

def required : Kind → Bool
  | .trust all _ => all | _ => false

def accelerated (x : Cash) :=
  if elected x.dayOfNextYear x.federalElection65 then x.nextPayment else 0

def ledger (x : Cash) : Distribution :=
  ⟨x.kind,false,x.nonIncomeCorpusDistributed,x.requiredNow,
   x.discretionaryCurrent + accelerated x,disposable ⟨x.ordinary,0,0,0,x.interestExemptBoth,0⟩,
   x.interestExemptBoth⟩

structure Result where
  qualifies651 : Bool
  carriedToPrior : Nat
  beneficiary : Paid
  retainedIncome : Nat
  taxBase1041 : Nat
  regularTax : Nat
  minimumAdded : Nat
  niit : Nat
  stateCredit : Nat
  stateTax : Nat
  combined : Int
  owner : Personal.Output
  deriving Repr, ToJson

def calculate (x : Cash) : Except String Result := do
  let book := ledger x
  if !x.singleBeneficiaryNoOtherItemsAndAllElectionsVerified || x.beneficiaryWages < 60000 ||
     !separate x.kind || x.dayOfNextYear > 365 || (x.nextPayment > 0 && x.dayOfNextYear == 0) ||
     (required x.kind && x.requiredNow != book.dni) ||
     x.requiredNow > book.dni || accelerated x > book.dni-x.requiredNow-x.discretionaryCurrent then
    throw "Check taxable year, election, trust accounting income, beneficiary, separate shares and cap"
  let p := pass book
  let kept := x.ordinary-p.taxableK1
  if p.taxableK1 > x.ordinary || p.exemptShare > x.interestExemptBoth then
    throw "Reconcile interest allocated"
  let agi := kept-individualDeduction x.kind
  let normal := regular false agi 0
  let amt := (Alt.estateTax ⟨kept,0,0,0,0⟩)-normal
  let niit := DRD.ratio 380 10000 (agi-15650)
  let localCredit := credit x.kind kept false
  let raw := California.schedule (California.bands .single) kept
  let ca : California.Fiduciary.Return541 := {
    kind := .trust,finalDistribution := false,taxable := kept,esbtSIncome := 0,schedulePIncome := kept}
  -- Replace only the regular credit. Preserve tentative minimum
  -- and the separate behavioral health tax.
  let before := California.Fiduciary.tax541 ca + min raw 1
  let applied := min raw.toNat localCredit
  let localTax := before.toNat - applied
  let h := {California.Examples.worker with
    wages := x.beneficiaryWages,
    taxableInterest := p.taxableK1,taxExemptInterest := p.exemptShare}
  let r ← Personal.calculate (ResidencyFlow.blank h .resident)
  return ⟨simple book, accelerated x,p,kept,agi,normal,amt,niit,applied,localTax,
    r.netTax+(normal+amt+niit+localTax:Nat),r⟩

def cashTrial (date : Nat) : Cash :=
  ⟨.trust false false,60000,15000,12500,0,date,40000,true,false,120000,true⟩
def allCurrent : Cash :=
  {cashTrial 0 with
    kind := .trust true false, requiredNow := 75000,
    nextPayment := 0, federalElection65 := false}

theorem different_year :
    (pass (ledger (cashTrial 65))).taxableK1 = 42000 ∧
    (pass (ledger (cashTrial 66))).taxableK1 = 10000 ∧
    simple (ledger allCurrent) = true := by decide +kernel

open California.Enterprise (Factor)

structure Situs where
  estate : Bool
  residentDecedent : Bool
  inState : Nat
  outsideState : Nat
  trusteeCounts : Factor
  noncontingentBeneficialInterests : Factor
  situsTrusteeAndInterestWeightsReviewed : Bool
  deriving Repr, FromJson, ToJson

def corporateFiduciary (majorPortionHere : Bool) := majorPortionHere
def valid (p : Factor) := decide (p.here ≤ p.total)
def proper (x : Situs) :=
  x.situsTrusteeAndInterestWeightsReviewed && (x.estate ||
   (x.trusteeCounts.total > 0 && valid x.trusteeCounts && valid x.noncontingentBeneficialInterests))

def first (x : Situs) := DRD.ratio x.trusteeCounts.here x.trusteeCounts.total x.outsideState
def second (x : Situs) := DRD.ratio x.noncontingentBeneficialInterests.here
  x.noncontingentBeneficialInterests.total (x.outsideState-first x)

def taxedHere (x : Situs) :=
  x.inState + (if x.estate then (if x.residentDecedent then x.outsideState else 0)
    else first x+second x)

def liability : Article "CA:17742" := ⟨direct proper taxedHere⟩
def byTrustee : Article "CA:17743" := ⟨direct (fun x => proper x && !x.estate) first⟩
def byRecipient : Article "CA:17744" := ⟨direct (fun x => proper x && !x.estate) second⟩
def nonresident : Article "CA:17734" :=
  ⟨direct (fun _ => true) (fun q : Int × Int => q.1)⟩ -- CA, other source

structure Division where
  stateSourced : Nat
  additionalForEstate : Nat
  additionalForTrustee : Nat
  additionalForInterest : Nat
  totalHere : Nat
  remaining : Nat
  deriving Repr, ToJson, DecidableEq

def scheduleG (x : Situs) : Except String Division := do
  if !proper x then throw "Check fiduciary administration, noncontingent beneficiary interests and source"
  let total := taxedHere x
  if x.estate then return ⟨x.inState,total-x.inState,0,0,total,x.inState+x.outsideState-total⟩
  let other := California.Fiduciary.allocateTrust x.inState x.outsideState
    x.trusteeCounts x.noncontingentBeneficialInterests
  if other != some (total:Int) then throw "Schedule G does not reconcile"
  return ⟨x.inState,0,first x,second x,total,x.inState+x.outsideState-total⟩

def fidCase (interest : Nat) : Situs :=
  ⟨false,false,0,90000,⟨1,3⟩,⟨interest,2⟩,true⟩

theorem state_example :
    (scheduleG (fidCase 1)).toOption = some ⟨0,0,30000,30000,60000,30000⟩ ∧
      taxedHere (fidCase 0) = 30000 := by decide +kernel

end TaxLaw.TrustIncome
