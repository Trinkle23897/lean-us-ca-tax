import TaxLaw.LegacyAssess
import TaxLaw.InterestOnTax
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

def personalDebt : Article "CA:13530" :=
  ⟨direct (fun q : Nat × Nat => q.1 > 0) (fun (unpaid,assetsUnderControl) =>
    (min unpaid assetsUnderControl,"until payment"))⟩
def payableAtDeath : Article "CA:13531" :=
  ⟨direct (fun d : Return => d.resultingTaxCents > 0) Return.triggered⟩
def startsAfterNine : Article "CA:13532" :=
  ⟨direct (fun d : Date × Nat => d.2 > 0) (fun (death,_) => later death 9)⟩
def remittance : Article "CA:13533" :=
  ⟨direct (fun amount : Nat => amount > 0) (fun n => ("Controller","Treasurer",n))⟩
def applies1998 : Article "CA:13534" :=
  ⟨direct (fun d : Return => d.triggered.year ≥ 1999 && d.resultingTaxCents > 0)
     (fun _ => (19980101,"6166 installments","6601(j) replaces 13550"))⟩
def gstPayer : Article "CA:16750" := ⟨direct (fun _ => true) GST.payer⟩
def whenSkipped : Article "CA:16751" :=
  ⟨direct (fun q : GST.Event × Date => q.1 == .distribution || q.1 == .termination)
    (fun q => q.2)⟩
def skipDelinquent : Article "CA:16752" :=
  ⟨direct (fun q : Return × Nat => q.2 > 0) (fun t => returnDue t.1)⟩
def beneficiary : Article "CA:16753" := ⟨remittance.rule⟩

-- Separate 6621(a)(2) spans from §13534 and any historical
-- transition. Input principal in cents. No premature rounding.
def daily := direct (fun q : Nat × List Reciprocal.Span => q.1 > 0)
   (fun (principal,periods) => Reciprocal.interestCents principal periods)
def interestOnDebt : Article "CA:13550" := ⟨daily⟩
def interestOnTransfer : Article "CA:16760" := ⟨daily⟩
def collectAsTax : Article "CA:13552" :=
  ⟨direct (fun _ : Nat × Nat × Nat => true) (fun (tax,interest,penalty) => tax+interest+penalty)⟩

structure Posted where
  toInterest : Nat
  toPenalty : Nat
  toTax : Nat
  unallocated : Nat
  deriving DecidableEq, Repr, ToJson
def payFirst (gst : Bool) (cash debt penalty interest : Nat) : Posted :=
  let i := min cash interest
  let p := min (cash-i) (if gst then 0 else penalty)
  let t := min (cash-i-p) debt
  ⟨i,p,t,cash-i-p-t⟩
def orderOf (gst : Bool) := direct (fun _ : Nat × Nat × Nat × Nat => true)
    (fun (p,t,b,i) => payFirst gst p t b i)
def threeAmounts : Article "CA:13551" := ⟨orderOf false⟩
def twoAmounts : Article "CA:16761" := ⟨orderOf true⟩
theorem each_payment (gst : Bool) (p t b i : Nat) :
    let z := payFirst gst p t b i
    z.toInterest+z.toPenalty+z.toTax+z.unallocated = p ∧
    (z.toTax > 0 → z.toInterest = i ∧ (gst = true ∨ z.toPenalty = b)) := by
  cases gst <;> simp [payFirst] <;> omega

def doubleSecurity : Article "CA:13555" :=
  ⟨direct (fun q : Nat × Bool × Bool => q.1 > 0 && q.2.1 && q.2.2)
    (fun (tax,_,_) => (2*tax,12,"superior court fixes due date and approves sureties"))⟩
def copyBond : Article "CA:13556" :=
  ⟨direct (fun under13555 : Bool => under13555)
     (fun _ => ("court clerk","certified copy immediately to Controller"))⟩
def revocation : Article "CA:13557" :=
  ⟨direct (fun q : Bool × Bool × Option Nat => q.1 && q.2.1 && !q.2.2.any (· ≤ 20))
    (fun _ => "on motion after deadline revoke personal representative's letters")⟩
end TaxLaw.Legacy
