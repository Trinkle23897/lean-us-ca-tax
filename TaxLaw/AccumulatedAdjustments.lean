import TaxLaw.ShareholdersAfterDeath
namespace TaxLaw.SubSLaw
open Lean
/-- §1368(e), 26 CFR §1.1368-2(a)(5). One S-period account,
    after statutory exclusions. No pre-1983 balance, separate
    short periods or ordering override. Exchange redemption last. -/
structure Account where
 continuousPeriodBegins : Nat
 opening : Int
 taxableIncreases : Nat
 exemptIncome : Nat
 reductionsOtherThanDistributions : Nat
 relatedExemptExpenses : Nat
 federalTaxOfCYears : Nat
 ordinaryNonDividendPayments : Nat
 sharesBeforeRedemption : Nat
 redeemedInExchange302or303 : Nat
 deriving Repr,ToJson,FromJson
def usableAAA (q : Account) :=
 (q.opening+(q.taxableIncreases-q.reductionsOtherThanDistributions:Nat)).toNat
def adjustedAAA (q : Account) :=
 q.opening+q.taxableIncreases-q.reductionsOtherThanDistributions-min (usableAAA q) q.ordinaryNonDividendPayments
structure Running where
 periodBeginsNoEarlier : Nat
 eligibleBeforeNetNegative : Nat
 postponedNetNegative : Nat
 afterOrdinary : Int
 remainingNumerator : Int
 denominator : Nat
 deriving Repr,DecidableEq,ToJson
def accumulate (q : Account) : Option Running :=
 let d:=q.sharesBeforeRedemption
 let r:=q.redeemedInExchange302or303
 if d==0 || d<r then none else
 some ⟨max 19830101 q.continuousPeriodBegins,usableAAA q,q.reductionsOtherThanDistributions-q.taxableIncreases,
    adjustedAAA q,adjustedAAA q*(d-r:Nat),d⟩
theorem negative_after_distributions (q : Account) (v : Running) :
 accumulate q=some v ↔
 v.denominator=q.sharesBeforeRedemption ∧ v.denominator>0 ∧ q.redeemedInExchange302or303≤v.denominator ∧
 v.periodBeginsNoEarlier=max 19830101 q.continuousPeriodBegins ∧
 v.eligibleBeforeNetNegative=usableAAA q ∧
 v.postponedNetNegative=q.reductionsOtherThanDistributions-q.taxableIncreases ∧
 v.afterOrdinary+min v.eligibleBeforeNetNegative q.ordinaryNonDividendPayments+v.postponedNetNegative=
   q.opening+(q.taxableIncreases-q.reductionsOtherThanDistributions:Nat) ∧
 v.remainingNumerator=v.afterOrdinary*(v.denominator-q.redeemedInExchange302or303:Nat) := by
 have m : adjustedAAA q + min (usableAAA q) q.ordinaryNonDividendPayments+
    (q.reductionsOtherThanDistributions-q.taxableIncreases:Nat) =
   q.opening+(q.taxableIncreases-q.reductionsOtherThanDistributions:Nat):=by
   unfold adjustedAAA;omega
 cases v
 simp [accumulate];grind
theorem untaxed_doesnt_change (q : Account) (income expense tax : Nat) :
 accumulate {q with exemptIncome:=income,relatedExemptExpenses:=expense,federalTaxOfCYears:=tax}=
 accumulate q:=rfl
def negativeAAA : Account := ⟨19810101,15000,11000,4500,26000,2000,0,10000,100,20⟩
/-- Given the positive year-end balance for §1368(c)(1) after
    exceptions. Exact share before rounding, including exhaustion. -/
def distributeAAA (p : Nat × Nat × Nat) :=
 let (available,cash,total):=p
 if cash≤total && total>0 then some (cash*min total available,total) else none
theorem sized_by_value (p : Nat × Nat × Nat) (v : Nat × Nat) :
 distributeAAA p=some v ↔
 v.2=p.2.2 ∧ v.2>0 ∧ p.2.1≤v.2 ∧
 v.1=p.2.1*(if p.1<v.2 then p.1 else v.2) := by
 rcases p with ⟨p,c,t⟩
 rcases v with ⟨n,d⟩
 simp [distributeAAA];grind
end TaxLaw.SubSLaw
