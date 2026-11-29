import TaxLaw.PropertyPaidByTrust
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Kind Paid Distribution)

/-- One resident domestic trust (all trustees resident) or resident
    decedent estate. The only receipts are nonbusiness portfolio
    interest with legal tax status already determined. No expenses
    or deductions apart from distribution and personal exemption.
    No instrument overrides, separate shares, PAB, other preferences,
    prior amounts or contingent owner. -/
structure InterestClasses where
  taxableToBoth : Nat
  exemptFederalOnly : Nat
  exemptStateOnly : Nat
  exemptToBoth : Nat
  deriving Repr, ToJson, FromJson

def taxableInterest (ca : Bool) (q : InterestClasses) :=
  q.taxableToBoth + if ca then q.exemptFederalOnly else q.exemptStateOnly

def exemptCoupons (ca : Bool) (q : InterestClasses) :=
  q.exemptToBoth + if ca then q.exemptStateOnly else q.exemptFederalOnly

def grossCoupons (q : InterestClasses) := q.taxableToBoth+q.exemptFederalOnly+q.exemptStateOnly+q.exemptToBoth

theorem two_exemptions_one_dni (ca : Bool) (q : InterestClasses) :
    taxableInterest ca q+exemptCoupons ca q=grossCoupons q := by
  cases ca <;> simp [taxableInterest,exemptCoupons,grossCoupons] <;> omega

structure InterestReturn where
  account : Kind
  coupons : InterestClasses
  currentlyRequired : Nat
  otherCurrent : Nat
  nextDay : Nat
  nextPayment : Nat
  timelyElectionForAmount : Option Nat
  beneficiaryWages : Nat
  beneficiaryResident : Bool
  wagesSourcedHere : Nat
  oneIndependentAdultPortfolioOnlyWholeYearPositionsVerified : Bool
  deriving Repr, ToJson, FromJson

def electionFrom (t : InterestReturn) : NextDistribution :=
  let all := grossCoupons t.coupons
  ⟨all,all,t.currentlyRequired+t.otherCurrent,0,t.nextPayment,t.nextDay,
      true,t.timelyElectionForAmount.isSome,t.timelyElectionForAmount.getD 0⟩

def withinScope (t : InterestReturn) :=
  t.oneIndependentAdultPortfolioOnlyWholeYearPositionsVerified && TrustIncome.separate t.account &&
    t.beneficiaryWages≥60000 && t.wagesSourcedHere≤t.beneficiaryWages &&
    t.nextDay ≤ 365 && (t.nextPayment == 0 || t.nextDay > 0) &&
    (!TrustIncome.required t.account || t.currentlyRequired == grossCoupons t.coupons) &&
    t.currentlyRequired+t.otherCurrent ≤ grossCoupons t.coupons

def flowLedger (ca : Bool) (x : InterestReturn) (m : Choice65) : Distribution :=
  ⟨x.account,false,false,x.currentlyRequired,
     x.otherCurrent+(if ca then m.californiaToPrior else m.federalToPrior),
     grossCoupons x.coupons,exemptCoupons ca x.coupons⟩

structure InterestShare where
  classifiedSimple : Bool
  passed : Paid
  taxableRetained : Nat
  exemptRetained : Nat
  deriving Repr, ToJson, DecidableEq

def splitInterest (ca : Bool) (x : InterestReturn) (m : Choice65) : Option InterestShare :=
  let book := flowLedger ca x m
  let p := TrustIncome.pass book
  if !withinScope x || p.taxableK1 > taxableInterest ca x.coupons ||
     p.exemptShare > book.exemptInDNI || p.notCarriedByDNI != 0 then none
  else some ⟨TrustIncome.simple book,p,taxableInterest ca x.coupons-p.taxableK1,
             book.exemptInDNI-p.exemptShare⟩

def DistributionsAndRemainders (ca : Bool) (x : InterestReturn) (m : Choice65) (a : InterestShare) :=
   withinScope x ∧ PrincipalAfterCurrent a.classifiedSimple (flowLedger ca x m) a.passed ∧
     a.passed.notCarriedByDNI=0 ∧
     a.taxableRetained+a.passed.taxableK1=taxableInterest ca x.coupons ∧
     a.exemptRetained+a.passed.exemptShare=exemptCoupons ca x.coupons

theorem result_never_duplicated (ca : Bool) (x : InterestReturn) (m : Choice65) (a : InterestShare) :
    splitInterest ca x m=some a ↔ DistributionsAndRemainders ca x m a := by
  let d := flowLedger ca x m
  have bounded := two_exemptions_one_dni ca x.coupons
  have fact : withinScope x → TrustIncome.separate x.account := by
    simp [withinScope];grind
  have extra : d.exemptInDNI = exemptCoupons ca x.coupons := rfl
  have valid (s : Bool) (pass : withinScope x) : TrustIncome.limit s d ↔ TrustIncome.simple d = s := by
    simp [TrustIncome.limit,d,flowLedger,fact pass];omega
  have n : flowLedger ca x m=d := rfl
  simp only [splitInterest,DistributionsAndRemainders,←receivable_has_priority,n,extra,
             shareToRecipient]
  by_cases ok : withinScope x
  · cases a
    simp [ok,valid _ ok];grind
  · simp [ok]
end TaxLaw.FiduciaryLaw
