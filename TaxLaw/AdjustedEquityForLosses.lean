import TaxLaw.BuiltInAtChange

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Notice 2008-78 III permits reliance on the facts and circumstances
-- and four safe harbors instead of the statutory two-year presumption.
structure EquityContribution where
  made : Date
  attributableValue : Nat
  issuedMillionths : Nat
  controllingOwner : Bool
  relatedParty : Bool
  substantialNegotiationOrArrangement : Bool
  qualifyingServicesOrPlan : Bool
  preLossOrQualifyingFormation : Bool
  principalLimitationAvoidanceOrIncrease : Bool
  deriving Repr, ToJson, FromJson
def contributionHarbor (a : EquityContribution) (d : Date) :=
  let initial := !a.controllingOwner && !a.relatedParty && a.issuedMillionths ≤ 200000 &&
    (ISO.afterMonths a.made 6).stamp < d.stamp
  let older := (!a.relatedParty || a.issuedMillionths ≤ 100000) && (ISO.afterMonths a.made 12).stamp < d.stamp
  a.qualifyingServicesOrPlan || a.preLossOrQualifyingFormation ||
    (!a.substantialNegotiationOrArrangement && (initial || older))
def contributionRemoved (a : EquityContribution) (d : Date) :=
  a.principalLimitationAvoidanceOrIncrease && !contributionHarbor a d
def validContribution (a : EquityContribution) (d : Date) :=
  a.made.valid && a.made.stamp ≤ d.stamp && a.issuedMillionths ≤ 1000000 &&
    (ISO.afterMonths a.made 6).valid && (ISO.afterMonths a.made 12).valid

structure EquityFor382 where
  stockIncludingPreferred : Nat
  contraction : Nat := 0
  foreignOnlyUSConnectedItems : Bool := false
  contributions : List EquityContribution := []
  overlapOfInvestmentAndContributions : Nat := 0
  beforeTotal : Nat := 0
  beforeInvestment : Nat := 0
  beforeDebt : Nat := 0
  afterTotal : Nat := 0
  afterInvestment : Nat := 0
  ricReitRemic : Bool := false
  valuesAfterSubsidiaryAndRegulatoryAdjustments : Bool
  deriving Repr, ToJson, FromJson
def dualHalf (s : Elections.Holding) :=
  CompanyGroupLaw.sharesOK s && 2*s.votes.owned ≥ s.votes.total && 2*s.value.owned ≥ s.value.total
def substantialInvestment (v : EquityFor382) :=
  !v.ricReitRemic && v.afterTotal > 0 && 3*v.afterInvestment ≥ v.afterTotal
def investmentReduction (v : EquityFor382) :=
  if substantialInvestment v then
    v.beforeInvestment-DRD.ratio v.beforeInvestment v.beforeTotal v.beforeDebt else 0
def contributionsReduction (v : EquityFor382) (d : Date) :=
  ((v.contributions.filter (contributionRemoved · d)).map (·.attributableValue)).sum
def validEquityValue (v : EquityFor382) (d : Date) :=
  v.valuesAfterSubsidiaryAndRegulatoryAdjustments && v.beforeInvestment ≤ v.beforeTotal &&
    v.afterInvestment ≤ v.afterTotal && v.contributions.all (validContribution · d) &&
    v.overlapOfInvestmentAndContributions ≤ min (investmentReduction v) (contributionsReduction v d)
def equityAfterCorrections (v : EquityFor382) (d : Date) :=
  v.stockIncludingPreferred-v.contraction-
    (contributionsReduction v d+investmentReduction v-v.overlapOfInvestmentAndContributions)

def investmentThird (n : Nat) : EquityFor382 :=
  {stockIncludingPreferred := 600000,beforeTotal := 900000,beforeInvestment := n,beforeDebt := 300000,
   afterTotal := 900000,afterInvestment := n,valuesAfterSubsidiaryAndRegulatoryAdjustments := true}
def equityIssueExample : EquityContribution :=
  ⟨⟨2024,12,30⟩,30000,200000,false,false,false,false,false,true⟩
theorem exact_third_and_one_reduction :
    let d := midyearStockWindow.day
    let x := investmentThird 300000
    equityAfterCorrections (investmentThird 299999) d = 600000 ∧
    equityAfterCorrections x d = 400000 ∧
    equityAfterCorrections {x with contributions := [equityIssueExample],
                                    overlapOfInvestmentAndContributions := 30000} d = 400000 ∧
    ¬contributionHarbor equityIssueExample d ∧ contributionHarbor equityIssueExample ⟨2025,7,1⟩ ∧
    ¬dualHalf ⟨⟨1,2⟩,⟨49,100⟩⟩ := by decide +kernel

structure CreditorStock where
  votingMillionths : Nat
  valueMillionths : Nat
  acquiredInSatisfactionOfDebt : Bool
  continuousOwnershipBegan : Date
  ordinaryBusinessSameBeneficialOwner : Bool
  deemedQualifiedUnderRegulations : Bool := false
  deriving Repr, ToJson, FromJson
def oldDebtAtFiling (a : CreditorStock) (filed : Date) :=
  decide ((ISO.afterMonths a.continuousOwnershipBegan 18).stamp ≤ filed.stamp)
def qualifiedCreditor (a : CreditorStock) (filed : Date) :=
  a.acquiredInSatisfactionOfDebt && (oldDebtAtFiling a filed ||
    a.ordinaryBusinessSameBeneficialOwner || a.deemedQualifiedUnderRegulations)
structure CourtReduction where
  filed : Date
  oldCompanyUnderCourtImmediatelyBefore : Bool
  courtReorganizationOrDebtStockExchange : Bool
  shareholderVotes : Nat
  shareholderValue : Nat
  creditors : List CreditorStock
  electOut : Bool
  -- Interest on converted claims, including all taxable years ending
  -- within the statutory three-year interval. Recompute attributes.
  priorThreeYearsInterest : Nat
  currentToChangeInterest : Nat
  -- Adjusted under Reg. §1.382-9(k) and (l), respectively.
  adjustedPostChangeStock : Nat
  adjustedPreChangeAssets : Nat
  stockIssuerAndAllCourtRulesConfirmed : Bool
  deriving Repr, ToJson, FromJson
def equityHeldInCourt (c : CourtReduction) (qualifiedOnly : Bool) : Elections.Holding :=
  let claims := c.creditors.filter (fun a => !qualifiedOnly || qualifiedCreditor a c.filed)
  ⟨⟨c.shareholderVotes+(claims.map (·.votingMillionths)).sum,1000000⟩,
    ⟨c.shareholderValue+(claims.map (·.valueMillionths)).sum,1000000⟩⟩
def validCourtReduction (c : CourtReduction) (d : Date) :=
  c.stockIssuerAndAllCourtRulesConfirmed && c.filed.valid && c.filed.stamp ≤ d.stamp &&
  CompanyGroupLaw.sharesOK (equityHeldInCourt c false) &&
  c.creditors.all (fun a => a.continuousOwnershipBegan.valid &&
    a.continuousOwnershipBegan.stamp ≤ d.stamp && (ISO.afterMonths a.continuousOwnershipBegan 18).valid)
def eligibleCourtOwners (c : CourtReduction) :=
  c.oldCompanyUnderCourtImmediatelyBefore && !c.electOut && dualHalf (equityHeldInCourt c true)
def valueAfterCancellation (c : CourtReduction) := min c.adjustedPostChangeStock c.adjustedPreChangeAssets
def repeatedCourtShift (w : TestingWindow) (previousRelief : Bool) :=
  previousRelief && w.previousChange.any (fun prior =>
    prior.stamp < w.day.stamp && w.day.stamp ≤ (ISO.afterMonths prior 24).stamp)
def financialRescue (day : Nat) : CourtReduction :=
  ⟨⟨2025,5,18⟩,true,true,300000,290000,
     [⟨200000,210000,true,⟨2023,11,day⟩,false,false⟩],false,31000,1000,900000,800000,true⟩
theorem filing_not_change_controls_creditor :
    eligibleCourtOwners (financialRescue 18) ∧ ¬eligibleCourtOwners (financialRescue 19) ∧
    ¬eligibleCourtOwners {financialRescue 18 with electOut := true} ∧
    valueAfterCancellation (financialRescue 19) = 800000 ∧
    repeatedCourtShift {midyearStockWindow with previousChange := some ⟨2023,6,30⟩} true ∧
    ¬repeatedCourtShift {midyearStockWindow with previousChange := some ⟨2023,6,29⟩} true :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
