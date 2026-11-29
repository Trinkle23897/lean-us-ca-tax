import TaxLaw.MarketDiscount
import TaxLaw.BusinessDays
namespace TaxLaw.Markets
open Lean SourceReading
open California (Date)

structure ShortBond where
  issued : Date
  bought : Date
  maturity : Date
  examined : Date
  exempt : Bool
  government : Bool
  redemption : Nat
  purchasePrice : Nat
  issuePrice : Nat
  acquisitionMethod1283 : Bool
  mandatoryHolder1281b1 : Bool
  avoidanceOrAcquiredInRequiredAccrualPeriod : Bool
  election1282 : Bool
  otherAccruedThisYear : Nat
  couponAlreadyIncludible : Nat
  discountAlreadyIncludible : Nat
  deriving Repr, ToJson, FromJson

def shortTerm (q : ShortBond) := !q.exempt && possible q.issued q.maturity &&
  !laterYear q.issued q.maturity && q.bought.valid && q.examined.valid &&
  q.issued.stamp ≤ q.bought.stamp && q.bought.stamp < q.maturity.stamp &&
  q.bought.stamp ≤ q.examined.stamp && q.examined.stamp ≤ q.maturity.stamp
def accruesShort (q : ShortBond) :=
  q.mandatoryHolder1281b1 || q.avoidanceOrAcquiredInRequiredAccrualPeriod || q.election1282
def overDays (total : Nat) (start stop maturity : Date) :=
  scaled total (civilDay stop-civilDay start) (civilDay maturity-civilDay start)
def portionShort (p : ShortBond) (includingAcquisitionElection : Bool) :=
  let purchased := p.government || (includingAcquisitionElection && p.acquisitionMethod1283)
  let start := if purchased then p.bought else p.issued
  let d := p.redemption-(if purchased then p.purchasePrice else p.issuePrice)
  scaled d (civilDay p.examined-civilDay p.bought) (civilDay p.maturity-civilDay start)
def shortNew (x : ShortBond) :=
  (portionShort x true-x.discountAlreadyIncludible)+(x.otherAccruedThisYear-x.couponAlreadyIncludible)
def passThroughAccrual (p : Nat) (earlierPeriod approvedToEnd : Bool) :=
  p ≥ 90 || (earlierPeriod && !approvedToEnd)

def shortAccrual : Article "US:1281" :=
  ⟨direct (fun x => shortTerm x && accruesShort x) shortNew⟩
def shortExpense : Article "US:1282" :=
  ⟨direct (fun x : ShortBond × InterestLimit => shortTerm x.1 && !accruesShort x.1 &&
      x.1.bought.year == x.1.examined.year)
    (fun x => interestTiming {x.2 with accrualSubjectToDeferral := shortNew x.1})⟩
def shortBasis : Article "US:1283" :=
  ⟨direct shortTerm (fun x =>
    (portionShort x true, if accruesShort x then shortNew x else 0,accruesShort x))⟩

structure Maturity where
  obligationIssuedByNaturalPersonBefore19970609 : Bool
  purchasedAfter19970608 : Bool
  retired : Bool
  gain : Nat
  intendedCallNotExemptNotPremium : Bool
  remainingGrossOID : Nat
  bill : Option ShortBond
def gain1271 (p : Maturity) :=
  match p.bill with
  | some b => if accruesShort b then 0 else
      min p.gain (portionShort b false-b.discountAlreadyIncludible)
  | none => if p.intendedCallNotExemptNotPremium then min p.gain p.remainingGrossOID else 0
def matured : Article "US:1271" :=
  ⟨direct (fun p : Maturity =>
     (!p.obligationIssuedByNaturalPersonBefore19970609 || p.purchasedAfter19970608) &&
      p.bill.all shortTerm && !(p.bill.isSome && p.intendedCallNotExemptNotPremium))
    (fun p => (p.retired,gain1271 p))⟩
theorem blocks_duplicated_accrual (p : Maturity) (b : ShortBond) (h : p.bill = some b)
    (t : accruesShort b) : gain1271 p = 0 := by simp [gain1271,h,t]
theorem only_secretary_release (d : Nat) :
    passThroughAccrual d true false = true ∧
     (passThroughAccrual d true true = true ↔ 90 ≤ d) := by simp [passThroughAccrual]

end TaxLaw.Markets
