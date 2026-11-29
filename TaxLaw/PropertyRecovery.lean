import TaxLaw.PropertyRefundInterest
namespace TaxLaw.ParcelRefund
open SourceReading Procedure Merchants Lean
-- Rev. Rul. 2019-11. This branch covers one real-property-tax refund.
-- The 2024 standard deduction was available, and there were no other
-- recoveries, AMT, carryovers, unused credits or reduction-floor interactions.
def restored (deducted standard capExcess returned : Nat) :=
 min (deducted-standard) (returned-capExcess)
theorem deduction_difference (salt cap other standard returned : Nat)
 (h : returned≤salt) :
 restored (min salt cap+other) standard (salt-cap) returned =
 (min salt cap+other)-max standard (min (salt-returned) cap+other) := by
 unfold restored
 omega
theorem unused_first (deducted std paid extra : Nat) (h : paid≤extra) :
 restored deducted std extra paid = 0 := by unfold restored; omega
theorem linked111 (deducted std unallowed paid : Nat) :
 let n := restored deducted std unallowed paid
 SALT.consequences (.deduction ⟨paid,n,0⟩) = .excluded (paid-n) := by
 simp only [SALT.consequences,SALT.benefited,Nat.add_zero]
 unfold restored
 congr 1
 omega
structure Prior where
 federal : SALT.Itemized2024
 federalItemized : Bool
 californiaItemized : Bool
 caTotalOnSchedule : Nat
 sameEligibleDomesticTaxPaidOnlyIn2024 : Nat
 singleRecoveryNoMinimumCarryCreditOrOtherLimitations : Bool
 deriving Repr,ToJson,FromJson
def cal24 (p : Prior) :=
 if p.federal.filing==.single || p.federal.filing==.mfs then 5540 else 11080
def usAmount (p : Prior) (n : Nat) :=
 if p.federalItemized then
   restored p.federal.totalItemized (SALT.standard24 p.federal) (SALT.overCap24 p.federal) n
 else 0
def caAmount (p : Prior) (n : Nat) :=
 if p.californiaItemized then restored p.caTotalOnSchedule (cal24 p) 0 n else 0
def updated (x : Personal.Input) (us ca countyInterest : Nat) : Personal.Input :=
 let c := x.base.california
 let d := (ca:Int)-us
 let h := x.base.household
 let add := {h with otherIncome:=h.otherIncome+us,taxableInterest:=h.taxableInterest+countyInterest}
 let state := {c with
   adjustments:=Personal.supportAdjustment c.adjustments d,
   preferences:={c.preferences with otherAdjustments:=c.preferences.otherAdjustments-ca}}
 {x with base:={x.base with household:=add,california:=state},
         otherFederalAMTI:=x.otherFederalAMTI-us}
theorem adjusted_difference (x : Personal.Input) (us ca interest : Nat) :
 let a := x.base.california.adjustments
 let b := (updated x us ca interest).base.california.adjustments
 (us:Int)+b.otherAdditions-b.otherSubtractions = (ca:Int)+a.otherAdditions-a.otherSubtractions := by
 simp only [updated,Personal.supportAdjustment]
 omega
theorem federal_amt_change (x : Personal.Input) (u c r : Nat) :
 let after := updated x u c r
 after.otherFederalAMTI+u=x.otherFederalAMTI := by simp [updated]
structure Received where
 claim : Request
 accrued : InterestFacts
 prior : Prior
 current : Personal.Input
 totalRefundReceivedCents : Nat
 cashReceivedOn : Date
 fullYearResidentBothYearsReceivedAndNoDuplication : Bool
 deriving Repr,ToJson,FromJson
structure Recovery where
 refundedProperty : Nat
 interestIncome : Nat
 recoveredUS : Nat
 recoveredCA : Nat
 federalAGI : Int
 californiaAGI : Int
 federalAMTI : Int
 californiaAMTI : Int
 federalIncomeTax : Int
 californiaIncomeTax : Int
 combined : Int
 increaseOnReceipt : Int
 deriving Repr,ToJson,DecidableEq
def recoveredIncome (r : Received) : Except String Recovery := do
 let q ← assess r.claim
 let x := r.current
 let a := r.accrued
 let p := r.prior
 let f := p.federal
 let value ← interest a
 let tax := a.principalCents/100
 if !q.orderPermittedOnTheseGrounds || !r.fullYearResidentBothYearsReceivedAndNoDuplication ||
   !p.singleRecoveryNoMinimumCarryCreditOrOtherLimitations || !f.noWorksheetExceptions ||
   r.claim.paid.year != 2024 || a.paid != r.claim.paid || !r.cashReceivedOn.valid ||
   r.cashReceivedOn.year != 2025 || r.cashReceivedOn.stamp<a.mailedOrDelivered.stamp ||
   r.claim.evaluation.stamp>a.mailedOrDelivered.stamp || r.claim.eligibleRefundCents != a.principalCents ||
   r.totalRefundReceivedCents != value.totalCents || value.interestCents%100 != 0 ||
   a.principalCents%100 != 0 || x.base.california.residence.source?.isSome ||
   x.base.household.filing != f.filing || f.filing==.mfs || f.spouseItemizedOnSeparateReturn ||
   f.ageOrBlindBoxes>(if f.filing==.mfj then 4 else 2) || f.taxableBeforeZero≤0 ||
   tax>p.sameEligibleDomesticTaxPaidOnlyIn2024 || p.sameEligibleDomesticTaxPaidOnlyIn2024>f.property5bc ||
   (p.californiaItemized && p.caTotalOnSchedule<p.sameEligibleDomesticTaxPaidOnlyIn2024) ||
   (p.federalItemized && f.totalItemized<f.incomeTax5a+f.property5bc-SALT.overCap24 f) ||
   x.localTaxes?.any (fun l => l.refund2024.isSome) then
   throw "Review prior SALT and standard deduction, actual payment, benefit exceptions and multiple refunds."
 let u := usAmount p tax
 let ca := caAmount p tax
 let rInterest := value.interestCents/100
 if p.californiaItemized && ca != tax then
   throw "Resolve California Schedule P treatment of a partial prior benefit."
 let before ← Personal.calculate x
 let after ← Personal.calculate (updated x u ca rInterest)
 return ⟨tax,rInterest,u,ca,after.federal.line.agi,after.california.worldAGI,
   after.federal.audit.rawAMTI,after.california.worldAMTI,after.federal.line.netTax,
   after.california.netTax,after.netTax,after.netTax-before.netTax⟩
def caseRefund : Request :=
 ⟨.value469,.ordinary none none none,⟨2024,12,2⟩,⟨2025,11,10⟩,140000,some ⟨2025,8,6⟩,
   false,true,true,false,false,true⟩
def moneyBack : InterestFacts :=
 ⟨140000,⟨2024,12,2⟩,.roll4831or4876,⟨2025,12,2⟩,⟨2025,12,9⟩,false,24000,true⟩
def propertyRecovered (over : Bool) : Received :=
 let f := SALT.Itemized2024.mk .single 0 false (if over then 6000 else 1600)
                  8900 0 15500 84500 true
 ⟨caseRefund,moneyBack,⟨f,true,true,14400,8900,true⟩,Cases.baseline,144200,⟨2025,12,10⟩,true⟩
def standardPrior : Received :=
 let r := propertyRecovered false
 {r with prior:={r.prior with federalItemized:=false,californiaItemized:=false}}
end TaxLaw.ParcelRefund
