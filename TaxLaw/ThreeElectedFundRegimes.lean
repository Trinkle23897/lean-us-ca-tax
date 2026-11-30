import TaxLaw.CompanyBusinessTests
import TaxLaw.RestorationAndSettlementFunds

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts EntityIncomeLaw

structure ReserveSite where
  ledger : Reserve
  /-- If supplied, applicable annual rates in basis points for each full half-year. -/
  rateBP : Option (Nat × Nat) := none
  reclaim : Bool := false
  wasteSite : Bool := false
  disturbedAfterCERCLAListing : Bool := false
  revoked : Bool := false
  finalInclusion : Option Nat := none
  deriving Repr, ToJson, FromJson

def siteInterest (x : ReserveSite) : Nat :=
  if x.ledger.firstYear then 0 else match x.rateBP with
  | none => x.ledger.interestCompoundedAtApplicableRates
  | some (a,b) => DRD.ratio ((20000+a)*(20000+b)-400000000) 400000000 x.ledger.opening

def siteAccount (x : ReserveSite) : Reserve :=
  { x.ledger with
    electedQualifiedAssetsAndPortion := x.ledger.electedQualifiedAssetsAndPortion &&
      !(x.wasteSite && x.disturbedAfterCERCLAListing),
    completionRevocationDisposal := x.revoked || x.ledger.completionRevocationDisposal,
    interestCompoundedAtApplicableRates := siteInterest x }

def reserveForSite (x : ReserveSite) : List Finding :=
  let s := siteAccount x
  let r := mine s
  let initial := if s.firstYear then 0 else s.opening
  let interest := siteInterest x
  let before := initial + interest + s.currentCostDisturbedOrProducedThisYear
  let use := r.isSome
  let result := r.getD (0,0,0)
  let reclaim := use && x.reclaim
  let closing := use && !x.reclaim
  let endOfReserve := s.completionRevocationDisposal
  [amountIf use result.1,
   amountIf reclaim s.currentCostDisturbedOrProducedThisYear,
   amountIf closing s.currentCostDisturbedOrProducedThisYear,
   amountIf use initial,
   amountIf use interest,
   instructionIf use "Federal short-term §1274(d) rate for applicable periods.",
   instructionIf use "Semiannual compounding.",
   amountIf use s.closingOrReclamationCash,
   amountIf use s.currentCostDisturbedOrProducedThisYear,
   amountIf use (s.closingOrReclamationCash - before),
   amountIf use s.closingOrReclamationCash,
   amountIf use before,
   amountIf reclaim result.2.1,
   amountIf reclaim (before - s.closingOrReclamationCash),
   amountIf reclaim s.totalEligibleCurrentCosts,
   amountIf closing result.2.1,
   amountIf closing (before - s.closingOrReclamationCash),
   amountIf closing s.totalEligibleCurrentCosts,
   amountIf use result.2.2,
   amountIf (endOfReserve && x.finalInclusion.isSome) (x.finalInclusion.getD 0) ++ reviewIf (endOfReserve && x.finalInclusion.isNone) "Determine terminal inclusion.",
   instructionIf x.revoked "Include appropriate amount upon revocation.",
   instructionIf s.completionRevocationDisposal "Include upon completed closing or disposition.",
   instructionIf use "Allocate non-election periods by regulations.",
   instructionIf x.revoked "Revocation irreversible.",
   instructionIf use "Follow prescribed time and manner.",
   instructionIf use "Maintain separately per property.",
   instructionIf use "Reclamation reserve.",
   instructionIf use "Closing reserve.",
   instructionIf use "Current cost definitions.",
   instructionIf use "Estimate performance at current year-end under applicable plan.",
   instructionIf use "Estimate full closing at current year-end.",
   instructionIf use "Allocate estimated closing cost.",
   instructionIf (closing && !x.wasteSite) "Mine units of production.",
   instructionIf (closing && x.wasteSite) "Waste disposal units of capacity.",
   instructionIf use "Qualified cost.",
   instructionIf (!x.wasteSite) "Land reclamation or mine closing under plan.",
   instructionIf (!x.wasteSite) "Federal mining requirements.",
   instructionIf (!x.wasteSite) "§511 or §528 of 1977 Act as of January 1, 1984.",
   instructionIf (!x.wasteSite) "Part of title V permit.",
   instructionIf (!x.wasteSite) "Or substantially similar federal or state requirements.",
   instructionIf x.wasteSite "Waste-site land reclamation or closing.",
   instructionIf x.wasteSite "Solid Waste Disposal Act as then in force.",
   instructionIf x.wasteSite "Comparable federal, state or local law.",
   instructionIf (x.wasteSite && x.disturbedAfterCERCLAListing) "Exclude portion disturbed after national listing.",
   instructionIf use "Apply §614 property definition.",
   instructionIf use "Reserve property by election."]

structure PlantFund where
  plant : Nuclear
  pay : Nat
  fund : FundGross
  disqualified : Bool := false
  substantiallyComplete : Bool := false
  specialPV : Option Nat := none
  specialBasis : Nat := 0
  specialFMV : Nat := 0
  previouslyDeductedOrExcludedRatable : Nat := 0
  requestedNewSchedule : Bool := false
  /-- Number of first-year-inclusive deduction years at time of transfer. -/
  remainingYears : Nat := 0
  specialPreviouslyUsed : Nat := 0
  fundTransferred : Bool := false
  deriving Repr, ToJson, FromJson

def nuclearSpecialBase (x : PlantFund) : Option Nat := do
  let pv ← x.specialPV
  guard (x.requestedNewSchedule && x.plant.electedCostAndFundQualified && x.remainingYears > 0 &&
    x.specialFMV <= pv && x.previouslyDeductedOrExcludedRatable <= x.specialFMV)
  let base := min x.specialFMV x.specialBasis - x.previouslyDeductedOrExcludedRatable
  guard (x.specialPreviouslyUsed <= base)
  return base

def decommissionFund (x : PlantFund) : List Finding :=
  let rule := instructionIf true
  let n := x.plant
  let ordinary := assessFund ⟨.plant n,x.pay,0,0,true⟩
  let ok := ordinary.isSome
  let payment := ((ordinary.map (·.qualifiedPayment)).getD 0)
  let special := nuclearSpecialBase x
  let valid := special.isSome
  let base := special.getD 0
  let g := fundCharge true false x.fund
  [amountIf ok payment ++ reviewIf (!ok) "Check plant, qualified fund, timely ruling and annual payments.",
   amountIf ok (n.authorizedLimit - n.priorOrdinaryContributions),
   amountIf ok n.deemedInclusionsExcludingAuthorizedCosts,
   rule "Include distributions other than administration and incidental expense.",
   rule "Include prescribed deemed distributions, termination and disposition amounts.",
   amountIf ok n.economicPerformanceCosts,
   rule "Ruling amounts.",
   rule "Request and obtain schedule, request anew on license renewal.",
   amountIf ok n.authorizedLimit,
   rule "Fund decommissioning within remaining useful life.",
   rule "Prevent excessive or accelerated funding.",
   rule "Secretary reviews at least once and more often on request.",
   rule "Separate fund for each elected plant.",
   optionalAmount (g.map (·.amount)) ++ ratioIf g.isSome 20 100,
   amountIf g.isSome x.fund.deductible468AorQualified468BContributions,
   amountIf g.isSome x.fund.operatingExpensesDeductibleByCorporationAndPermittedForFund,
   rule "Replacement tax on fund income.",
   rule "Subtitle F.",
   rule "Treat fund as corporation.",
   rule "Treat tax as §11.",
   rule "Limit contributions to permitted deductible payments or special transfer.",
   rule "Exclusive permitted uses.",
   rule "Plant decommissioning liabilities.",
   rule "Administration, tax and incidentals.",
   rule "Invest other balances.",
   rule "Apply §4951 as for §501(c)(21) trust.",
   instructionIf x.disqualified "Deemed full distribution effective upon disqualification.",
   instructionIf x.substantiallyComplete "Terminate fund.",
   amountIf x.specialPV.isSome (x.specialPV.getD 0),
   shareIf (valid && !x.fundTransferred) base x.remainingYears,
   amountIf valid x.previouslyDeductedOrExcludedRatable,
   instructionIf valid "Acceleration conditions.",
   instructionIf valid "Permitted transfer into fund.",
   instructionIf x.fundTransferred "Fund itself then transferred.",
   amountIf (valid && x.fundTransferred) (base - x.specialPreviouslyUsed),
   instructionIf valid "Do not recognize gain or loss.",
   amountIf valid (min x.specialBasis x.specialFMV),
   instructionIf x.requestedNewSchedule "New ruling schedule requested." ++ reviewIf (x.specialPV.isSome && !valid) "Verify transfer limit, life, ratable prior benefit and schedule.",
   instructionIf valid "Do not add permitted transfer to fund basis.",
   instructionIf ok "Plant includes each unit.",
   instructionIf n.paidFor2025WithinAllowedPeriod "Payments on account within two and a half months deemed paid at year-end."]

structure TortSettlement where
  court : Tort
  courtDirectsPayment : Bool
  payment : Nat
  propertyFMV : Nat
  fund : FundGross
  districtConsent : Bool := false
  governmentCERCLA : Bool := false
  governmentControls : Bool := false
  governmentResidual : Bool := false
  deriving Repr, ToJson, FromJson

def exemptEscrow (x : TortSettlement) :=
  x.districtConsent && x.governmentCERCLA && x.governmentControls && x.governmentResidual

def tortFundCharge (x : TortSettlement) :=
  if designated x.court && !exemptEscrow x then fundCharge false false x.fund else none

def designatedSettlement (x : TortSettlement) : List Finding :=
  let rule := instructionIf true
  let s := x.court
  let valid := designated s
  let ok := (assessFund ⟨.settlement s,x.payment,0,0,true⟩).isSome &&
    x.courtDirectsPayment && x.propertyFMV <= x.payment
  let exempt := exemptEscrow x
  let g := tortFundCharge x
  [amountIf ok x.payment,
   optionalAmount (g.map (·.amount)) ++ ratioIf g.isSome 37 100,
   amountIf g.isSome (modifiedGross x.fund),
   amountIf g.isSome x.fund.operatingExpensesDeductibleByCorporationAndPermittedForFund,
   rule "Costs must meet corporate deduction rules.",
   rule "Deny other deductions.",
   rule "Test qualified payment.",
   amountIf ok x.payment ++ instructionIf ok "Exclude from fund gross income.",
   amountIf ok x.propertyFMV,
   rule "Fund owns property.",
   rule "Replacement tax.",
   rule "Subtitle F.",
   rule "Treat as corporation.",
   rule "Treat tax as §11.",
   amountIf ok (x.payment - s.insuranceSettledUntaxed) ++ instructionIf ok "Limit payer by excluded insurance proceeds.",
   rule "Definitions.",
   instructionIf (ok && x.payment > 0) "Qualified court-ordered payment.",
   rule "Exclude returnable payments to payer or related person.",
   rule "Exclude stock or debt of payer or related person.",
   instructionIf valid "Designated settlement fund.",
   instructionIf s.orderExtinguishesLiability "Court order extinguishing covered tort liability.",
   instructionIf s.restrictedPayments "Qualified payments only.",
   ratioIf (s.administratorCount > 0) s.independent s.administratorCount,
   instructionIf s.personalDeathOrPropertyInjury "Personal injury, death or property damage liabilities.",
   instructionIf s.noRetainedInterest "No payer or related retained interest.",
   instructionIf s.elected "Election made.",
   rule "Elect at prescribed time and manner. Revoke only with consent.",
   rule "§267(b) relations.",
   instructionIf s.excludedLiability "Workers compensation and §461(f) excepted outside subsection (g).",
   instructionIf (!valid && s.personalDeathOrPropertyInjury && !s.excludedLiability) "Nondesignated trust or escrow payment generally fails performance absent regulatory exception.",
   instructionIf (!exempt) "Apply current fund taxation, including grantor-trust rules.",
   amountIf exempt 0 ++ instructionIf exempt "United States beneficial owner, federal exemption.",
   instructionIf x.districtConsent "U.S. district court decree.",
   instructionIf x.governmentCERCLA "Solely CERCLA settlement at government direction.",
   instructionIf x.governmentControls "Government controls spending including earnings.",
   instructionIf x.governmentResidual "Remaining balances to government for lawful use.",
   rule "Government includes federal, state and subdivisions, DC, possessions and their agencies."]

def mineClosesLater : ReserveSite :=
  { ledger := ⟨true,false,100000,0,10000,3000,101040,false⟩, rateBP := some (400,400) }

def laterPlantTransfer : PlantFund :=
  { plant := ⟨true,110000,10000,true,20000,20000⟩, pay := 100000, fund := fundAmounts,
    specialPV := some 100000, specialBasis := 80000, specialFMV := 90000,
    remainingYears := 10, specialPreviouslyUsed := 8000, requestedNewSchedule := true, fundTransferred := true }

def designatedCourtEscrow : TortSettlement :=
  { court := ⟨true,true,2,3,true,true,true,false,0,12000⟩, courtDirectsPayment := true,
    payment := 100000, propertyFMV := 24000, fund := fundAmounts }

def cleanupEscrow : TortSettlement :=
  { designatedCourtEscrow with
    districtConsent := true, governmentCERCLA := true,
    governmentControls := true, governmentResidual := true }

theorem site_recomputes_cost_cap_after_interest_and_cash :
    mine (siteAccount mineClosesLater) = some (10000,10000,101040) := by decide +kernel

theorem escrow_exemption_precedes_fund_tax :
    (tortFundCharge designatedCourtEscrow).map (·.amount) = some 7400 ∧
    exemptEscrow cleanupEscrow = true ∧ tortFundCharge cleanupEscrow = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
