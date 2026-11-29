import TaxLaw.IncreasingDeathBenefit
namespace TaxLaw.DefinitionLaw
open Lean
structure PremiumTest where
  premium : Nat
  reductions72eExcludingAnyIncludible : Nat
  includedInThatReductionOnlyBy72e4A : Nat
  additionalReductions7702f1AGainRecaptureOrPrescribed : Nat
  toMeetThisTestWithRequiredInterest : Bool
  returnedAmount : Nat
  returnedInterest : Nat
  daysAfterContractYearEnd : Nat
  deriving Repr,ToJson,FromJson
def priorReductions (seven : Bool) (p : PremiumTest) :=
 if seven then p.reductions72eExcludingAnyIncludible-p.includedInThatReductionOnlyBy72e4A
 else p.reductions72eExcludingAnyIncludible+p.additionalReductions7702f1AGainRecaptureOrPrescribed
def premiumTotals (seven : Bool) (x : PremiumTest) : Option (Nat × Nat) :=
 let v:=Conform.refundedForGPT x.returnedAmount x.returnedInterest x.daysAfterContractYearEnd
         x.toMeetThisTestWithRequiredInterest
 let red:=priorReductions seven x
 if x.includedInThatReductionOnlyBy72e4A>x.reductions72eExcludingAnyIncludible || red+v.1>x.premium
 then none else some (x.premium-red-v.1,v.2)
/-- The second number is mandatory interest income under this
    particular refund provision. Other taxable interest is separate. -/
theorem appropriate_reductions (seven : Bool) (x : PremiumTest) (v : Nat × Nat) :
 premiumTotals seven x=some v ↔
   x.includedInThatReductionOnlyBy72e4A≤x.reductions72eExcludingAnyIncludible ∧
   (if x.toMeetThisTestWithRequiredInterest ∧ x.daysAfterContractYearEnd≤60
    then priorReductions seven x+v.1+x.returnedAmount=x.premium ∧ v.2=x.returnedInterest
    else priorReductions seven x+v.1=x.premium ∧ v.2=0) := by
 cases v;unfold premiumTotals Conform.refundedForGPT;grind
structure Lapse where
 sumBefore : Nat
 guidelineLimit : Nat
 premium : Nat
 amountNeededToPreventTerminationThroughYearEnd : Nat
 endingSurrenderValue : Nat
 deriving Repr,ToJson,FromJson
def ignored (x : Lapse) :=
 if x.sumBefore+x.premium>x.guidelineLimit then
    Conform.preventionPremium x.premium x.amountNeededToPreventTerminationThroughYearEnd x.endingSurrenderValue
 else 0
theorem limited_extension (x : Lapse) (v : Nat) :
 some (ignored x)=some v ↔ v=(if x.premium+x.sumBefore>x.guidelineLimit ∧
   x.premium≤x.amountNeededToPreventTerminationThroughYearEnd ∧ x.endingSurrenderValue=0
   then x.premium else 0) := by unfold ignored Conform.preventionPremium;grind
end TaxLaw.DefinitionLaw
