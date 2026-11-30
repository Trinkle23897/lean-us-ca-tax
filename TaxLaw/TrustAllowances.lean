import TaxLaw.IncomeOfHolderOfPower

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome
deriving instance Repr, ToJson, FromJson for TrustIncome.Charity

structure Pooled642 where
  lifeAndIrrevocableQualifyingRemainder : Bool := false
  comminglesAllDonors : Bool := false
  noExemptInvestment : Bool := false
  onlyEligibleTransfers : Bool := false
  charityMaintainedAndNoDonorOrBeneficiaryTrustee : Bool := false
  incomeAtAnnualFundYield : Bool := false
  longTermGainPermanentlySetAside : Nat := 0
  precedingReturnBP : List Nat := []
  publishedRateIfShort : Option Nat := none
  deriving Repr, ToJson, FromJson

def Pooled642.qualifies (x : Pooled642) :=
  x.lifeAndIrrevocableQualifyingRemainder && x.comminglesAllDonors && x.noExemptInvestment &&
    x.onlyEligibleTransfers && x.charityMaintainedAndNoDonorOrBeneficiaryTrustee && x.incomeAtAnnualFundYield

structure Estate642 where
  year : Nat := 2025
  kind : TrustIncome.Kind
  disabilityExemption2026 : Option Nat := none
  charity : TrustIncome.Charity := ⟨0,false,false,false,0,0,0,0⟩
  pooled : Pooled642 := {}
  nonexemptPrivateFoundation : Bool := false
  charityElectedByNextYearEnd : Nat := 0
  irrevocableRemainder : Bool := false
  establishedByWill : Bool := false
  noRightToChange : Bool := false
  deathBefore19721009NoRepublication : Bool := false
  disabilityWithoutRepublication : Bool := false
  foreignTaxNotAllocatedToBeneficiaries : Nat := 0
  depreciationDepletionNetOfBeneficiaries : Nat := 0
  amortization : Nat := 0
  netOperatingLossDeduction : Nat := 0
  expenseEligibleForBothTaxBases : Nat := 0
  transferTaxNotAllowedAndWaiverFiled : Bool := false
  irdExpense : Nat := 0
  finalYear : Bool := false
  unabsorbedCapitalAndNetLoss : Nat := 0
  finalExcessExcluding642bc : Nat := 0
  taxableCemeteryCorporationCreatedPerpetualCareFund : Bool := false
  qualifyingGravesPurchasedEarlier : Nat := 0
  careDistributed : Nat := 0
  deriving Repr, ToJson, FromJson

namespace Estate642
def estate (x : Estate642) := x.kind== .estate
def disability (x : Estate642) := match x.kind with | .trust _ d => d | _ => false
def exemption (x : Estate642) : Option Nat :=
  if x.year != 2025 && x.year != 2026 then none
  else if x.disability && x.year==2026 then x.disabilityExemption2026
  else some (individualDeduction x.kind)
def setAside (x : Estate642) :=
  x.estate || (x.charity.oldTrustEligibleDateSpecificTermsAndSources && x.charity.oldTrustOrWillExecute≤19691009 &&
    (x.noRightToChange || if x.establishedByWill then
       x.deathBefore19721009NoRepublication || x.disabilityWithoutRepublication else x.irrevocableRemainder))
def charitableExpense (x : Estate642) :=
  let p := x.pooled
  let a := x.charity
  let extra := if p.qualifies then p.longTermGainPermanentlySetAside else 0
  if !separate x.kind || !a.termsAndUseAllow || x.nonexemptPrivateFoundation then 0 else
    granted false {a with estate:=x.estate,oldTrustEligibleDateSpecificTermsAndSources:=x.setAside,
                          paid:=a.paid+x.charityElectedByNextYearEnd+extra}
def waiver (x : Estate642) :=
  x.irdExpense+(if x.transferTaxNotAllowedAndWaiverFiled then x.expenseEligibleForBothTaxBases else 0)
def cemetery (x : Estate642) :=
  if x.taxableCemeteryCorporationCreatedPerpetualCareFund && separate x.kind && !x.estate then
    min x.careDistributed (5*x.qualifyingGravesPurchasedEarlier) else 0
def lines (x : Estate642) : List EstimateLine :=
  let ok := separate x.kind
  let d := x.disability
  let a := x.charity
  let w := x.establishedByWill
  let trust := ok && !x.estate
  let special := x.setAside && trust
  let charity := ok && a.termsAndUseAllow && !x.nonexemptPrivateFoundation
  let p := x.pooled
  let rate := if p.precedingReturnBP.length<3 then p.publishedRateIfShort.getD 600
              else ((p.precedingReturnBP.take 3).foldl max 0)
  let finalYear := ok && x.finalYear
  let t := metTest
  let ex := fun b => knownDollars (if b then x.exemption else none)
  [baseLine ok x.foreignTaxNotAllocatedToBeneficiaries,ex x.estate,ex (trust && !required x.kind && !d),
   ex (trust && required x.kind && !d),ex d,t d,t d,t d,t d,t d,
   taxLine d "A possible non-disabled remainderman does not itself disqualify the trust.",
   baseLine d 4150,ex d ++ missingEstimate (d && x.exemption.isNone) "Enter the applicable indexed exemption.",
   ex ok,baseLine charity x.charitableExpense,t (charity && x.setAside),
   t (special && !w),t (special && !w && x.irrevocableRemainder),t (special && !w && x.noRightToChange),
   t (special && w),t (special && w && x.deathBefore19721009NoRepublication),
   t (special && w && x.noRightToChange),t (special && w && x.disabilityWithoutRepublication),
   baseLine (charity && x.setAside) a.setAside,baseLine (charity && p.qualifies) p.longTermGainPermanentlySetAside,
   baseLine charity (a.deniedOther+if x.estate then 0 else a.unrelatedExcess),
   t p.qualifies,t p.lifeAndIrrevocableQualifyingRemainder,t p.comminglesAllDonors,t p.noExemptInvestment,
   t p.onlyEligibleTransfers,t p.charityMaintainedAndNoDonorOrBeneficiaryTrustee,t p.incomeAtAnnualFundYield,
   rateAtRow p.qualifies rate 10000,
   taxLine x.nonexemptPrivateFoundation "Use §170.",
   baseLine ok x.netOperatingLossDeduction,baseLine ok x.depreciationDepletionNetOfBeneficiaries,
   baseLine ok x.amortization,baseLine ok x.waiver,t finalYear,baseLine finalYear x.unabsorbedCapitalAndNetLoss,
   baseLine finalYear x.finalExcessExcluding642bc,
   baseLine finalYear (x.unabsorbedCapitalAndNetLoss+x.finalExcessExcluding642bc),
   t (trust && x.taxableCemeteryCorporationCreatedPerpetualCareFund),t x.taxableCemeteryCorporationCreatedPerpetualCareFund,
   t trust,baseLine trust x.cemetery]
end Estate642

def unadministered : Estate642 :=
  {kind:= .estate,expenseEligibleForBothTaxBases:=28000,irdExpense:=450}
theorem interest_deduction_outside_waiver :
    unadministered.waiver=450 ∧
    ({unadministered with transferTaxNotAllowedAndWaiverFiled:=true} : Estate642).waiver=28450 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
