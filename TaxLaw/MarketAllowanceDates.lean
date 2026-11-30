import TaxLaw.ActiveCommunityInvestment
import TaxLaw.FuelCredit
import TaxLaw.Options

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive MarketFailure where
  | lostStatus | changedUse | redeemed
  deriving Repr, DecidableEq, ToJson, FromJson

structure MarketIssue where
  allocation : Date
  issue : Date
  allocationRemainingAtIssue : Nat
  originalPrice : Nat
  equityIsQualifyingStock : Bool
  equityIsPartnershipCapital : Bool
  solelyCashAtIssue : Bool
  priorHolderQualified : Bool
  designated : Bool
  redemptionRule1202Satisfied : Bool
  domesticCorporateOrPartnershipIssuer : Bool
  lowIncomeMission : Bool
  communityBoardRepresentation : Bool
  secretaryCertification : Bool
  specializedSmallBusinessInvestmentCompany : Bool
  communityDevelopmentFinancialInstitution : Bool
  successfulRecord : Bool
  unrelatedMajorityPriority : Bool
  assets : List (LocalUse × Nat)
  alternativeSubstantiallyAllMet : Bool
  heldOnAllowanceDate : Bool
  firstUncuredEvent : Option (Date × MarketFailure)
  earlierUsedDecrease : Nat
  interest6621 : Nat
  unusedCreditToReverse : Nat
  subsidyLimitsComplianceAndEventHistoryConfirmed : Bool
  deriving Repr, ToJson, FromJson

def deemedCde (x : MarketIssue) :=
  x.specializedSmallBusinessInvestmentCompany || x.communityDevelopmentFinancialInstitution
def cdeAtIssue (x : MarketIssue) :=
  deemedCde x || (x.domesticCorporateOrPartnershipIssuer &&
    x.lowIncomeMission && x.communityBoardRepresentation && x.secretaryCertification)
def qualifyingIssue (x : MarketIssue) :=
  cdeAtIssue x && (x.equityIsQualifyingStock || x.equityIsPartnershipCapital) &&
    (x.solelyCashAtIssue || x.priorHolderQualified) && x.designated && x.redemptionRule1202Satisfied &&
    ISO.within x.allocation 60 x.issue && x.originalPrice ≤ x.allocationRemainingAtIssue
def grossAssetPercent (x : MarketIssue) :=
  100 * qualifiedLocalAmount x.assets / (x.assets.map Prod.snd).sum
def seventhAnniversary (x : MarketIssue) := ISO.afterMonths x.issue 84
def allowanceDate (x : MarketIssue) : Date := {x.issue with year := 2025}
def nmtcKnown (x : MarketIssue) :=
  x.subsidyLimitsComplianceAndEventHistoryConfirmed && x.allocation.valid &&
    x.issue.valid && x.allocation.year ≥ 2001 && (seventhAnniversary x).valid &&
    (ISO.afterMonths x.allocation 60).valid && (allowanceDate x).valid &&
    !(x.firstUncuredEvent.any (fun e => !e.1.valid || e.1.stamp < x.issue.stamp))
def earlyFailure (x : MarketIssue) :=
  x.firstUncuredEvent.filter (fun e => e.1.stamp < (seventhAnniversary x).stamp)
def marketRecaptureDue (x : MarketIssue) :=
  nmtcKnown x && qualifyingIssue x && (earlyFailure x).any (fun e => e.1.year == 2025)
def market2025 (x : MarketIssue) : Nat × Nat :=
  let ended := (earlyFailure x).any (fun e => e.1.year ≤ 2025)
  let issueOK := nmtcKnown x && qualifyingIssue x
  let p := Production.Community.mk issueOK (grossAssetPercent x) x.alternativeSubstantiallyAllMet
    x.originalPrice (x.heldOnAllowanceDate && x.issue.year ≤ 2025 && !ended)
    (2025-x.issue.year) ended x.earlierUsedDecrease x.interest6621
  -- A year whose anniversary is the eighth candidate date can still contain
  -- a recapture event before the seventh anniversary. Test the actual day.
  (if issueOK then (Production.communityCredit p).1 else 0,
   if marketRecaptureDue x then x.earlierUsedDecrease+x.interest6621 else 0)

def marketAllocation (y : Nat) :=
  if y < 2001 then 0 else if y = 2001 then 1000000000 else
  if y ≤ 2003 then 1500000000 else if y ≤ 2005 then 2000000000 else
  if y = 2008 || y = 2009 || y ≥ 2020 then 5000000000 else 3500000000
def lastAllocationCarry (excessYear : Nat) := max excessYear 2025 + 5

def marketRows (x : MarketIssue) : CreditRows :=
  let k := nmtcKnown x
  let issued := k && qualifyingIssue x
  let age := 2025-x.issue.year
  let year := x.allocation.year
  let allowance := issued && x.issue.year ≤ 2025 && age < 7
  let amount := market2025 x
  let cde := cdeAtIssue x
  let gross := grossAssetPercent x
  let allUsed := gross ≥ 85 || x.alternativeSubstantiallyAllMet
  let due := marketRecaptureDue x
  let event := fun (kind : MarketFailure) => due && (earlyFailure x).any (fun e => e.2 == kind)
  let allocation := fun (b : Bool) => money (k && b) (marketAllocation year)
  [[money k amount.1, clause (!k) False (.review "Confirm investment, anniversary dates, substantial use tests, subsidy limits and recapture history.")],
   [clause allowance False (.rateBps (100*Production.marketPct age))],
   [clause (allowance && age < 3) False (.rateBps 500)],
   [clause (allowance && age ≥ 3) False (.rateBps 600)],
   [clause allowance False (.date (allowanceDate x))],
   [clause issued False (.date x.issue)],
   [clause (allowance && age > 0) False (.date (allowanceDate x))],
   [note k "Test issue and proceeds."],
   [note (issued && allUsed) "Qualified equity investment."],
   [note x.solelyCashAtIssue "Original-issue cash, directly or via underwriter."],
   [note allUsed "Substantially all proceeds invested."],
   [note x.designated "Designation by the CDE."],
   [clause k False (.date (ISO.afterMonths x.allocation 60)), note k "Reallocation permitted after issue deadline."],
   [money k x.allocationRemainingAtIssue],
   [note (gross ≥ 85) "At least 85 percent of gross assets in qualified investments."],
   [note (issued && x.priorHolderQualified) "Successor to a qualified holder."],
   [note x.redemptionRule1202Satisfied "Apply §1202(c)(3) redemption rule."],
   [money issued x.originalPrice],
   [note x.equityIsQualifyingStock "Stock excluding nonqualified preferred stock."],
   [note x.equityIsPartnershipCapital "Capital interest in a partnership."],
   [note k "Determine issuer status."],
   [note cde "Qualified community development entity."],
   [note x.lowIncomeMission "Primary mission serves low-income communities or persons."],
   [note x.communityBoardRepresentation "Accountability through resident board representation."],
   [note x.secretaryCertification "Treasury CDE certification."],
   [note (deemedCde x) "Entity deemed qualified."],
   [note x.specializedSmallBusinessInvestmentCompany "Specialized small business investment company."],
   [note x.communityDevelopmentFinancialInstitution "Community development financial institution."]] ++
   communityUses x.assets ++
  [[allocation true],
   [allocation (year == 2001)],
   [allocation (year == 2002 || year == 2003)],
   [allocation (year == 2004 || year == 2005)],
   [allocation (year == 2006 || year == 2007)],
   [allocation (year == 2008)],
   [allocation (year == 2009)],
   [allocation (2010 ≤ year && year ≤ 2019)],
   [allocation (year ≥ 2020), note true "Continuation beyond 2025 applies from 2026."],
   [note cde "Treasury selects and allocates among CDEs."],
   [note x.successfulRecord "Priority for successful capital or technical assistance record."],
   [note x.unrelatedMajorityPriority "Priority for equity-majority ownership by unrelated persons."],
   [note k "Unused national allocation increases the following year's limit."],
   [clause k False (.count (lastAllocationCarry year)), note k "Final carry year for an outstanding allocation excess under the post-2025 rule."],
   [money due amount.2],
   [money due amount.2],
   [money due x.earlierUsedDecrease],
   [money due x.interest6621],
   [note due "Interest from each prior return due date is nondeductible."],
   [note due "Recapture event during seven-year holding period."],
   [note (event .lostStatus) "Issuer lost CDE status."],
   [note (event .changedUse) "Proceeds ceased qualifying use."],
   [note (event .redeemed) "Issuer redeemed the investment."],
   [money due x.unusedCreditToReverse, note due "Adjust unused §39 balances separately from tax increase."],
   [note due "Omit increase from credit limits and §55."],
   [money k amount.1, note k "Reduce basis by determined credit except for §1202."],
   [note k "Apply implementing regulations."],
   [note k "Account for direct and indirect federal benefits."],
   [note k "Apply anti-abuse rules."],
   [note k "Test use of proceeds during the credit period."],
   [note k "Require investment reporting."],
   [note k "Apply rules for newly formed entities."],
   [note cde "National allocation must provide proportional access to nonmetropolitan counties."]]

def marketIssue (migration : Nat) : MarketIssue :=
  let t := CommunityTract.mk false 1500 84000 100000 0 false false false 3400 false false migration
  let b := ActiveEnterprise.mk t true false false 5000 true true false 499 499 true false
  ⟨⟨2016,7,1⟩,⟨2021,7,1⟩,100000,100000,true,false,true,false,true,true,
   true,true,true,true,false,false,true,false,[(.activeInvestmentOrLoan b,85),(.other,15)],
   false,true,none,14000,400,7000,true⟩
def marketEnd (d : Date) : MarketIssue :=
  {(marketIssue 1000) with issue := ⟨2018,7,1⟩, firstUncuredEvent := some (d,.redeemed)}

theorem location_and_last_recapture_day :
    market2025 (marketIssue 999) = (0,0) ∧ market2025 (marketIssue 1000) = (6000,0) ∧
    market2025 (marketEnd ⟨2025,6,30⟩) = (0,14400) ∧
    market2025 (marketEnd ⟨2025,7,1⟩) = (0,0) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
