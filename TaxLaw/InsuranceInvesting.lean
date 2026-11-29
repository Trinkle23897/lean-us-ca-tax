import TaxLaw.CasualtyDiscount
namespace TaxLaw.Insurers
open Lean SourceReading

structure Health where
  legacyUnder833c2or4OrAuthorizedSuccessor : Bool
  substantiallyAllHealth : Bool
  adjustedIndividualAndSmallGroupBP : Nat
  fullYearOpenConversions : Bool
  equalFullHighRiskAndUnder65Coverage : Bool
  communityRatedBP : Nat
  privateInurement : Bool
  adjustedClinicalAndQualityBP : Nat
  healthClaimsAndCostPlus : Nat
  claimOrContractAdmin : Nat
  beginningHealthSurplusAdjusted : Int
  deriving Repr, ToJson, FromJson

def smallHealthGroup (stateSpecified people : Nat) := 0 < people && people ≤ min 15 stateSpecified
def stockStatus (x : Health) :=
  x.legacyUnder833c2or4OrAuthorizedSuccessor ||
    (x.substantiallyAllHealth && x.adjustedIndividualAndSmallGroupBP ≥ 1000 &&
      x.fullYearOpenConversions && x.equalFullHighRiskAndUnder65Coverage &&
      x.communityRatedBP ≥ 3500 && !x.privateInurement)
def qualifySpecial (x : Health) := stockStatus x && x.adjustedClinicalAndQualityBP ≥ 8500
def blueAmount (x : Health) (healthTaxableCents : Nat) :=
  if qualifySpecial x then
    min healthTaxableCents ((25*(x.healthClaimsAndCostPlus+x.claimOrContractAdmin:Int) -
      100*x.beginningHealthSurplusAdjusted).toNat)
  else 0
def healthRules : Article "US:833" :=
  ⟨direct (fun p : Health × Nat => stockStatus p.1)
    (fun p => ("treat as stock insurer", if qualifySpecial p.1 then 100 else 80,blueAmount p.1 p.2))⟩

theorem low_health_ratio (p : Health) (t : Nat) (h : p.adjustedClinicalAndQualityBP < 8500) :
    blueAmount p t = 0 ∧
      stockStatus {p with adjustedClinicalAndQualityBP := 8500} = stockStatus p := by
  simp [blueAmount,qualifySpecial,stockStatus,show ¬p.adjustedClinicalAndQualityBP ≥ 8500 by omega]

structure Investment where
  grossIncluding103AndOtherBusiness : Nat
  exempt103 : Nat
  specialDRDAdjusted : Nat
  permittedOtherDeductions : Nat
  investmentCosts : Nat
  includesAssignedGeneral : Bool
  investedAssetsOpen : Nat
  investedAssetsClose : Nat
  deriving Repr, ToJson, FromJson
def thirdPartyPremises (deduction notOccupiedRental wholeRental : Nat) :=
  deduction*notOccupiedRental/wholeRental

-- Cap = 0.25% mean + 1/4 positive excess over 3.75% mean.
-- Work in multiples of 1/3200 dollar before rounding once to cents.
def investmentCapCents (x : Investment) :=
  let both := x.investedAssetsOpen+x.investedAssetsClose
  let excess := 800*(x.grossIncluding103AndOtherBusiness-x.permittedOtherDeductions)-15*both
  (4*both+excess+16)/32
def useCosts (x : Investment) (elect : Bool) :=
  if elect && x.includesAssignedGeneral then min (investmentCapCents x) (100*x.investmentCosts)
  else 100*x.investmentCosts
def netInvestment (x : Investment) (elect : Bool) : Int :=
  100*((x.grossIncluding103AndOtherBusiness:Int)-x.exempt103-x.specialDRDAdjusted-x.permittedOtherDeductions) -
      useCosts x elect
def investmentMethod : Article "US:834" :=
  ⟨direct (fun x => x.exempt103 ≤ x.grossIncluding103AndOtherBusiness)
    (fun x => (useCosts x true,netInvestment x true))⟩

theorem pooled_investment_expense (x : Investment) (a : x.includesAssignedGeneral) :
    useCosts x true ≤ investmentCapCents x ∧ netInvestment x false ≤ netInvestment x true := by
  simp only [netInvestment,useCosts,a,Bool.true_and,Bool.false_and,ite_true,Bool.false_eq_true,ite_false]
  omega

structure Exchange where
  regular831aReciprocal : Bool
  attorneyUnder11 : Bool
  disclosuresAgreed : Bool
  matchedMethod : Bool
  attorneyCalendarYear : Bool
  currentOrContinuingElection : Bool
  revocationWithConsent : Bool
  paidOrDue : Nat
  allocableAttorneyCosts : Nat
  attributableTaxPaid : Nat
  relevantRefundOrCredit : Nat
def reciprocal (x : Exchange) :=
  x.regular831aReciprocal && x.attorneyUnder11 && x.disclosuresAgreed && x.matchedMethod &&
    x.attorneyCalendarYear && x.currentOrContinuingElection && !x.revocationWithConsent
def counsel : Article "US:835" :=
  ⟨direct reciprocal (fun x => (min x.paidOrDue x.allocableAttorneyCosts,2100,
    x.attributableTaxPaid,x.relevantRefundOrCredit > 0 |> decide))⟩

end TaxLaw.Insurers
