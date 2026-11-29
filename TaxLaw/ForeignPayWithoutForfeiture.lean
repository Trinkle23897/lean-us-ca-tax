import TaxLaw.DeferredPublicPay
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
/-- Nonqualified-entity and vesting facts refer to the years
    specified in Notice 2009-8. Scope is post-2008 services with
    no change of sponsor status. The special investment-asset
    route requires operative regulations and a disposition. -/
structure PayTerms where
  serviceRecipient : ForeignSponsor
  deferredPlan409AdOrLinkedEquityAppreciation : Bool
  deductibleInCashAgainst882AtLapse : Bool
  gainRecognitionRule : GainAsset
  yearOfDeferral : Nat
  forfeitureRiskEnds : Date
  recipientYearEndIncludingLapse : Date
  paid : Option Date
  yearAmountDeterminableAtClose : Option Nat
  compensationDollars : Nat
  premiumInterestCents : Option Nat
  relevantYearsConditionsAndOverlapConfirmed : Bool
  deriving Repr, ToJson, FromJson

def lastOfTwelve (q : PayTerms) := ISO.afterMonths q.recipientYearEndIncludingLapse 12
def valid457A (q : PayTerms) :=
  q.relevantYearsConditionsAndOverlapConfirmed && q.yearOfDeferral ≥ 2009 &&
  q.forfeitureRiskEnds.valid && q.recipientYearEndIncludingLapse.valid &&
   q.forfeitureRiskEnds.stamp ≤ q.recipientYearEndIncludingLapse.stamp &&
   (lastOfTwelve q).valid && q.paid.all (fun t => t.valid && t.year ≥ q.yearOfDeferral)

def principal457A (q : PayTerms) (nq : Bool) : Accounts.Principal :=
  if q.serviceRecipient.corporationRatherThanPartnership then .foreignCorp (!nq) else .partnership (!nq)

def indifferentPay (q : PayTerms) (nq : Bool) : Accounts.Indifferent :=
  ⟨principal457A q nq,
    q.deferredPlan409AdOrLinkedEquityAppreciation &&
      !(q.serviceRecipient.corporationRatherThanPartnership && q.deductibleInCashAgainst882AtLapse),
    untilSale q.gainRecognitionRule,q.paid.any (fun t => t.stamp ≤ (lastOfTwelve q).stamp),
    q.yearOfDeferral,q.forfeitureRiskEnds.year,q.yearAmountDeterminableAtClose,
    q.compensationDollars,q.premiumInterestCents⟩

def Reaches457A (q : PayTerms) (nq : Bool) :=
  nq ∧ q.deferredPlan409AdOrLinkedEquityAppreciation ∧
  (q.serviceRecipient.corporationRatherThanPartnership → ¬q.deductibleInCashAgainst882AtLapse) ∧
  (untilSale q.gainRecognitionRule ∨ ∀ d, q.paid=some d → (lastOfTwelve q).stamp < d.stamp)

theorem cash_deduction_and_short_delay (x : PayTerms) (nq : Bool) :
    Accounts.taxable457A (indifferentPay x nq) ↔ Reaches457A x nq := by
  cases h:x.serviceRecipient.corporationRatherThanPartnership <;> cases k:x.paid <;>
    simp [Accounts.taxable457A,Accounts.indifferent,Reaches457A,indifferentPay,principal457A,h,k,and_assoc]

/-- The short-term test must be settled (including whether
    payment occurred). The state exclusion is solely §17551(h). -/
inductive DecisionA where
  | outside
  | awaitAmount
  | include (year dollars : Nat)
  | includeLate (year dollars interestOrigin addonCents : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

def firstYear (p : PayTerms) := max p.yearOfDeferral p.forfeitureRiskEnds.year

def later457A (p : PayTerms) (s : Accounts.Indifferent) : Option DecisionA :=
  match Accounts.nonqualified s with
  | none => some .awaitAmount
  | some (y,pct,interest) =>
    if y ≤ firstYear p then some (.include y p.compensationDollars) else
    interest.map (fun i => .includeLate y p.compensationDollars (firstYear p) (pct+i))

def assess457A (ca : Bool) (q : PayTerms) : Option DecisionA :=
  if ca then some .outside
  else if !valid457A q then none
  else do
    let nq ← nonqualifiedEntity q.serviceRecipient
    let a := indifferentPay q nq
    if !Accounts.taxable457A a then some .outside else later457A q a

def AtDetermination (p : PayTerms) : DecisionA → Prop
  | .outside => False
  | .awaitAmount => p.yearAmountDeterminableAtClose = none
  | .include y d => d=p.compensationDollars ∧ y=firstYear p ∧
      ∃ t, p.yearAmountDeterminableAtClose=some t ∧ t ≤ y
  | .includeLate y d z extra => p.yearAmountDeterminableAtClose=some y ∧
     d=p.compensationDollars ∧ z=firstYear p ∧ z<y ∧
       ∃ i, p.premiumInterestCents=some i ∧ extra=20*d+i

theorem premium_on_later_determination (q : PayTerms) (nq : Bool) (v : DecisionA)
    (t : Accounts.taxable457A (indifferentPay q nq)) :
    later457A q (indifferentPay q nq) = some v ↔ AtDetermination q v := by
  simp only [later457A,Accounts.nonqualified,t]
  cases e:q.yearAmountDeterminableAtClose with
  | none => cases v <;> simp [indifferentPay,AtDetermination,e]
  | some year =>
    by_cases d : year > max q.yearOfDeferral q.forfeitureRiskEnds.year <;>
      cases i:q.premiumInterestCents <;> cases v <;>
      simp [indifferentPay,AtDetermination,firstYear,e,d,i] <;> grind

def Special457A (ca : Bool) (q : PayTerms) (v : DecisionA) :=
  (ca ∧ v = .outside) ∨
  (¬ca ∧ valid457A q ∧ ∃ nq, nonqualifiedEntity q.serviceRecipient = some nq ∧
     ((¬Reaches457A q nq ∧ v=.outside) ∨ (Reaches457A q nq ∧ AtDetermination q v)))

theorem federal_only_rule (ca : Bool) (q : PayTerms) (v : DecisionA) :
    assess457A ca q = some v ↔ Special457A ca q v := by
  have premium (b : Bool) := premium_on_later_determination q b v
  simp only [Special457A,assess457A,←cash_deduction_and_short_delay]
  cases ca <;> cases nonqualifiedEntity q.serviceRecipient <;> simp <;> grind

def overseasPay (whenKnown : Option Nat) : PayTerms :=
  ⟨⟨true,1000000,790000,false⟩,true,false,⟨false,false,false,false,false,false⟩,
    2023,⟨2023,9,1⟩,⟨2023,12,31⟩,none,whenKnown,20000,some 23750,true⟩
end TaxLaw.RetirementLaw
