import TaxLaw.WaterServiceCapital
import TaxLaw.CarryBenefit
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw

def leases110 (p : Lender.Buildout × LeaseInformation) : List EstimateLine :=
  let (x,r) := p
  let eligible := Lender.lease false x
  let amount := baseLine eligible (Lender.allowance false x).exempt
  let term := x.federalTermMonths168
  let use := taxLine x.fromLessorForBusinessNonresidentialWork "Business improvements."
  [amount,numbers (term>0 && term≤180 && x.inRetailSpaceServingGeneralPublic) term,use,amount,
   taxLine eligible "Treat as nonresidential lessor property under §168(i)(8)(B).",
   use,taxLine (x.revertsAtTermination && x.fromLessorForBusinessNonresidentialWork) "Qualified long-term real property.",
   numbers (term>0 && term≤180) term,taxLine x.inRetailSpaceServingGeneralPublic "Retail space.",
   taxLine eligible "Both parties report." ++ missingEstimate (eligible && !filed110 r) "Check party's statement.",
   baseLine eligible x.amountOrRentReduction,taxLine (eligible && filed110 r) "Prescribed information filed."]

structure RecoveredDeduction111 where
  prior : MatchedBenefit
  credit : Bool
  section46orFTC : Bool
  downwardOrLikeAdjustment : Bool
  deductibleUnderOrdinaryIncomeTax : Bool
  deductionOnly531or541 : Bool
  priorReductionPortion531or541 : Nat
  deriving Repr, ToJson, FromJson

def recoveryRows111 (p : RecoveredDeduction111) : List EstimateLine :=
  let b := toBenefit p.prior
  let ok := (ProtectedLaw.reduction p.prior).isSome
  let ordinary := ok && p.deductibleUnderOrdinaryIncomeTax && !p.credit
  let amount := baseLine ordinary (unbenefited b)
  let special := !p.credit && p.deductionOnly531or541 && !p.deductibleUnderOrdinaryIncomeTax &&
    p.priorReductionPortion531or541 ≤ b.amount
  let main := ok && p.credit && p.downwardOrLikeAdjustment && !p.section46orFTC
  let increase := baseLine main (SALT.benefited b)
  [amount,increase,baseLine (p.credit && ok) b.amount,taxLine (p.credit && p.downwardOrLikeAdjustment) "Adjustment this year.",
   increase,baseLine main (unbenefited b),taxLine (p.credit && p.section46orFTC) "Special credit outside (b).",
   baseLine ok b.separateUnexpiredCarryPortion,taxLine (ordinary || special) "Apply (d) to §§531 and 541.",
   amount,baseLine special (b.amount-p.priorReductionPortion531or541)]

def publicMoney115 (p : Lender.PublicIncome) : List EstimateLine :=
  [baseLine (publicBenefit p).isSome p.amount,
   baseLine (p.publicUtilityOrEssentialFunction && p.accruesToStateSubdivisionOrDC) p.amount,
   baseLine p.accruesToPossessionGovernmentOrSubdivision p.amount]

deriving instance DecidableEq for ProtectedLaw.Notice118

def capitalRows118 (q : Lender.Capital × Challenge118) : List EstimateLine :=
  let (x,p) := q
  let ok := (waterReceipt x).isSome
  let aid := x.aidInConstructionExcludingStartOrStopCharges
  let utility := ok && Lender.utility x
  let refuse := fun k => taxUnless (ok && k) utility "Outside capital definition."
  let customer := aid || x.fromCustomerOrPotentialCustomerAsSuch
  let govt := x.governmentalOrCivicOtherThanAsShareholder
  let u := fun k => baseLine (utility && k) x.received
  let spending := aid && !x.waterOrSewerFacilities
  let spent := baseLine spending x.properlyAllocatedTangible1231SameOrLikePropertySpent
  let timing := taxLine (spending && x.spentByEndOfSecondFollowingTaxYearWithRecords) "Timely recorded expenditure."
  let regulated := taxLine x.regulatedUtilityRequiredToServePublicWaterOrSewer "Required service by regulated utility."
  let notice := p.treatedAmountAsConstructionAid && p.deficiencyAttributableToIt && p.inPrescribedManner
  let trigger := fun k => numbers (notice && p.notified==k) p.firstDayAfterThreeYears
  [baseLine ok (Lender.exemptCapital x).exclude,refuse (customer || govt),refuse customer,refuse govt,
   u true,u true,u aid,u x.protectiveGovernmentCapital,u (spending && Lender.spent x),u x.excludedFromRateBase,
   u spending,spent,spent,[clause spending False (.rate x.useBps 10000)],timing,timing,
   regulated,baseLine aid x.received,taxLine (8000≤x.useBps && x.useBps≤10000) "Predominant use.",regulated,
   taxLine (utility && aid) "Basis zero. No deduction or credit.",
   numbers notice 3,numbers notice p.firstDayAfterThreeYears,trigger .spent,trigger .willNotSpend,trigger .missedPeriod,
   taxLine (stillOpen118 p) "Assessment period remains open.",taxLine ok "Basis under §362.",taxLine ok "Debt under §108(e)(6)."]

theorem use_at_four_fifths :
    (Lender.exemptCapital (pipes 7999)).exclude=0 ∧
    (Lender.exemptCapital (pipes 8000)).exclude=50000 := by decide

end TaxLaw.IncomeDeductionsLaw
