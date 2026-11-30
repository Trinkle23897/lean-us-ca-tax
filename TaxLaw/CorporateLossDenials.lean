import TaxLaw.StateBadBankLoans
import TaxLaw.SharedInterestCeiling
import TaxLaw.SecuritiesWrittenOff

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open DamageLaw CompanyGroupLaw
open California (Date)

structure AdvantageClaim where
  acquired : Date
  qualifiedStockPurchase : Bool
  electedAssetBasis : Bool
  planAdopted : Option Date
  liquidatedUnderPlan : Bool
  attributes : Expense.Purchase
  benefit : Nat
  exercisedDenial : Bool := false
  nonavoidanceRestored : Nat := 0
  nonavoidanceReallocated : Nat := 0
  deriving Repr, ToJson, FromJson

def acquisitionBasisTests (state : Bool) (x : AdvantageClaim) : Expense.Purchase :=
  {x.attributes with
    avoidancePrincipalForAcquisition := x.attributes.avoidancePrincipalForAcquisition &&
      (!state || x.acquired.stamp≥19401008)
    qualifyingStockPurchaseAndNo338Or24519Election := x.qualifiedStockPurchase && !x.electedAssetBasis
    liquidatedWithPlanAdoptedWithinTwoYears := x.liquidatedUnderPlan && x.planAdopted.any
      (fun day => x.acquired.stamp≤day.stamp && day.stamp≤(ISO.afterMonths x.acquired 24).stamp)}

def lostAllowance (ca : Bool) (x : AdvantageClaim) : Option Nat := do
  if !x.acquired.valid || x.planAdopted.any (!·.valid) then return ← none
  let decision ← limitsOnPurchases ca (acquisitionBasisTests ca x)
  let withheld := match decision.1 with
    | .denySubjectToAgencyAdjustment => x.benefit
    | .mayDeny => if x.exercisedDenial then x.benefit else 0
    | .none => 0
  let returned := x.nonavoidanceReallocated+x.nonavoidanceRestored
  if returned>withheld || (returned>0 && !decision.2) then return ← none
  return withheld-returned

def acquiredBenefitRows (ca : Bool) (x : AdvantageClaim) : List Finding :=
  let attr := acquisitionBasisTests ca x
  let amount := lostAllowance ca x
  let ok := amount.isSome
  let eligible := ok && (!ca || x.acquired.stamp≥19401008)
  let acquired := ok && Expense.purchase attr
  let liquid := ok && Expense.windingUp attr
  let relief := acquired || (liquid && !ca)
  let ins := instructionIf
  [optionalAmount amount ++ reviewIf (!ok) "Check dates, percentages, and any agency allowance.",
   ins (eligible && attr.newControlByVotingPowerOrValueBP≥5000) "Persons acquire at least 50% voting power or total share value, directly or indirectly.",
   ins (eligible && attr.unrelatedCorporateAssetWithCarryoverBasis) "Corporation takes carryover basis property from another corporation not previously controlled by it or its shareholders.",
   ins acquired (if ca then "Mandatory denial, subject to FTB adjustments." else "Secretary may deny the otherwise unavailable allowance."),
   ins liquid "Separate liquidation test.",
   ins x.qualifiedStockPurchase "Qualified stock purchase.",
   ins (!x.electedAssetBasis) (if ca then "No §24519 election." else "No §338 election."),
   ins attr.liquidatedWithPlanAdoptedWithinTwoYears "Liquidation plan adopted within two years.",
   ins (attr.avoidancePrincipalForLiquidation && attr.advantageOtherwiseUnavailable) "Principal purpose to avoid tax through an otherwise unavailable benefit.",
   ins liquid "Agency may disallow.",
   ins x.qualifiedStockPurchase (if ca then "Use §24519 acquisition date and stock purchase definitions." else "Use §338 definitions."),
   ins relief "Statutory adjustment authority applies.",
   amountIf relief x.nonavoidanceRestored,
   amountIf relief x.nonavoidanceReallocated ++ ins relief "Distribute or allocate income and allowances subject to a nonavoidance finding.",
   amountIf relief (x.nonavoidanceRestored+x.nonavoidanceReallocated)]

def lossTakeover : AdvantageClaim :=
  { acquired := ⟨2025,5,1⟩, qualifiedStockPurchase := false, electedAssetBasis := false,
    planAdopted := none, liquidatedUnderPlan := false,
    attributes := ⟨5000,false,true,false,false,false,true⟩, benefit := 83000 }

structure CampaignLoan where
  receivable : Receivable
  nationalStateOrLocalCommittee : Bool
  year : LenderYear
  deriving Repr, ToJson, FromJson

def partyLoss (ca : Bool) (p : CampaignLoan) :=
  let r := p.receivable
  let a := p.year.loan
  let loan := {a with entry := {a.entry with political := committeeDebt ca r}}
  if r.ordinaryDueFromPartiesThatYear>r.ordinaryAccrualsInAccrualYear || loan.deductionByReserveMethod then none
  else if ca then stateLoanClaim {p.year with loan := loan}
  else let q := badLoan false loan
       if q.1 == .agencyApprovalRequired || q.1 == .refer165g582 then none else some q.2

def campaignRows (ca : Bool) (x : CampaignLoan) : List Finding :=
  let p := x.receivable
  let c := p.payor
  let debt := committeeDebt ca p
  let fraction := p.ordinaryDueFromPartiesThatYear*10>p.ordinaryAccrualsInAccrualYear*3
  let ins := instructionIf
  [ins (partyBlocks ca p) (if ca then "Bar §§24347–24348 bad debt outside §23039 banks." else
    "Bar §§165(g) and 166 bad debt outside §581 banks.") ++ optionalAmount (partyLoss ca x),
   ins debt.partyDebtor "Debtor meets the political party definition.",
   ins (c.partyOrAnyLevelCommittee && !x.nationalStateOrLocalCommittee) "Political party.",
   ins (c.partyOrAnyLevelCommittee && x.nationalStateOrLocalCommittee) "National, state or local party committee.",
   ins (c.groupAttemptsToInfluenceElectionOfElectorsOrPublicCandidates && political c) "Electoral organization taking contributions or making expenditures, regardless of electoral success.",
   ins c.receivedMoneyThingsOfValueOrPromisesIncludingUnenforceable "Money, value, subscriptions, advances and promises regardless of enforceability.",
   ins c.spentMoneyThingsOfValueOrMadePromisesIncludingUnenforceable "Distributions, advances, gifts or other expenditures including unenforceable commitments.",
   ins (debt.accrualOrdinaryBonaFideReceivable && fraction && p.substantialContinuingCollection)
     "Ordinary accrual-sale exception.",
   ratioIf (p.ordinaryAccrualsInAccrualYear>0) p.ordinaryDueFromPartiesThatYear p.ordinaryAccrualsInAccrualYear ++
     ins fraction "Strictly more than 30%.",
   ins p.substantialContinuingCollection "Substantial continuing collection."]

def campaignGoods (partyAmount : Nat) : CampaignLoan :=
  let a := friendNote true
  ⟨owed partyAmount,false,{bankDebtCA with loan := {a with entry := {a.entry with corporate := true}}}⟩

theorem agency_power_and_accrual_boundary :
    lostAllowance true lossTakeover = some 83000 ∧ lostAllowance false lossTakeover = some 0 ∧
    partyLoss true (campaignGoods 30000) = some 0 ∧
    partyLoss false (campaignGoods 30001) = some 14000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
