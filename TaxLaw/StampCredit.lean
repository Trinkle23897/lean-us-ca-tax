import TaxLaw.UntaxedTransfers
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
inductive Frequency where
 | monthly | twice | weekly
 deriving Repr,ToJson,FromJson,DecidableEq
structure StampLine where
 previous12StampCount : Nat
 licensedMonths : Nat
 cleanFilingAndPaymentMonths : Nat
 currentEmailAndOtherCriteria : Bool
 authorizedNoExtra : Bool
 securityBaseCents : Nat
 frequency : Frequency
 purchase : Date
 approvedRelease : Date
 netPurchaseTotalInPeriodCents : Nat
 days1Through15Cents : Nat
 weekAndPeriodVerified : Bool
 deriving Repr,ToJson,FromJson
def qualifies (x : StampLine) :=
 x.previous12StampCount≤72000*12 && x.licensedMonths≥60 &&
 x.cleanFilingAndPaymentMonths≥36 && x.currentEmailAndOtherCriteria
def firstPayment (n early : Nat) := max ((n+1)/2) early
theorem two_installments (n early : Nat) (h : early≤n) :
 firstPayment n early+(n-firstPayment n early)=n ∧
 n ≤ 2*firstPayment n early ∧ early≤firstPayment n early := by unfold firstPayment; omega
def floorPercent : Frequency → Nat
 | .monthly => 70 | .twice => 50 | .weekly => 25
def wedAfterWeek (d : Date) := California.Statute.plusDays (10-(civilDay d+1)%7) d
def priceUnits (count faceCents : Nat) :=
 count*(10000*faceCents-85*min faceCents 100)
theorem discount_limit (count cents : Nat) (h : 100≤cents) :
 priceUnits count cents = count*(10000*cents-8500) := by simp [priceUnits,Nat.min_eq_right h]
structure CreditTerms where
 generalMinimumCents : Nat
 eligibleForNoExtra : Bool
 deferredRuleCents : Option (Nat × Nat)
 installment1 : Date
 firstCents : Nat
 installment2 : Option Date
 secondCents : Nat
 deriving Repr,DecidableEq,ToJson
def terms (x : StampLine) : Except String CreditTerms := do
 let n := x.netPurchaseTotalInPeriodCents
 if !x.weekAndPeriodVerified || !x.purchase.valid || !x.approvedRelease.valid ||
     x.days1Through15Cents>n || (x.authorizedNoExtra && !qualifies x) then
    throw "Verify the election, dates, security approval and payment-period totals."
 let f := if x.authorizedNoExtra then .weekly else x.frequency
 let p := x.securityBaseCents
 let bounds := if x.authorizedNoExtra then none else some ((p*floorPercent f+99)/100,2*p)
 let amount := if f==.twice then firstPayment n x.days1Through15Cents else n
 let a := match f with
 | .monthly => following x.purchase 25
 | .twice => following x.purchase 5
 | .weekly => wedAfterWeek (if x.authorizedNoExtra then x.purchase else x.approvedRelease)
 return ⟨100000,qualifies x,bounds,a,amount,
    if f==.twice then some (following x.purchase 25) else none,n-amount⟩
def account (f : Frequency) (small : Bool) : StampLine :=
 ⟨864000,60,36,true,small,2000000,f,⟨2025,3,21⟩,⟨2025,3,24⟩,1000000,610000,true⟩
def secured_30142 : Article "CA:30142" :=
  ⟨onFacts terms⟩
def secured_30168 : Article "CA:30168" :=
  ⟨onFacts terms⟩
def paid_30166 : Article "CA:30166" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (licensed,quantity,faceCents,deferred) := q
    if licensed then some (priceUnits quantity faceCents,!deferred) else none)⟩
def margin_30167 : Article "CA:30167" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat × Nat =>
    let (approved,availableHere,authorizedTotalCents,usedTotal,authorizedHere,usedHere) := q
    if approved && availableHere then min (authorizedTotalCents-usedTotal) (authorizedHere-usedHere) else 0)⟩
def signatory_30169 : Article "CA:30169" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (orderAuthorizedInWriting,properWrittenRevocationDeliveredHere) := q
    orderAuthorizedInWriting && !properWrittenRevocationDeliveredHere)⟩
def maySuspend_30170 : Article "CA:30170" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (excess,overdue,impairedBond,agencyJeopardy) := q
    excess || overdue || impairedBond || agencyJeopardy)⟩
def addition_30171 : Article "CA:30171" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (late,dueCents,modifiedMonthlyInterestOrFractionCents) := q
    if late then (dueCents+5)/10+modifiedMonthlyInterestOrFractionCents else 0)⟩
def extend_30172 : Article "CA:30172" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (deferred,goodCause,timelyRequest,days) := q
    deferred && goodCause && timelyRequest && days≤5)⟩
def determine_30173 : Article "CA:30173" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool × Nat × Nat × Nat =>
    let (due,served,unpaid,fraud,principal,additions,overpayments) := q
    if unpaid && (fraud || served.stamp≤(months due 36).stamp) then some (principal+additions-overpayments) else none)⟩
def finality_30174 : Article "CA:30174" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (daysAfterService,unpaid,timelyPetition) := q
    daysAfterService>10 && unpaid && !timelyPetition)⟩
def petition_30175 : Article "CA:30175" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (daysAfterService,requiredSecurityDepositedAtFiling) := q
    daysAfterService≤10 && requiredSecurityDepositedAtFiling)⟩
end TaxLaw.Stamped
