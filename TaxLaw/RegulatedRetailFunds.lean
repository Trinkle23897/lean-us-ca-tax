import TaxLaw.MarketEntries
import TaxLaw.FundsFromRetail
import TaxLaw.CaliforniaSectorAccounts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure RegulatedTrustData where
  fiscalStart : Nat := 0
  taxes : Nat := 0
  penaltiesInterestOther : Nat := 0
  fundEarnings : Nat := 0
  refunds : Nat := 0
  baseline2020 : Nat := 0
  reserveOpeningWithInterest : Nat := 0
  priorGeneralSupport : Nat := 0
  population : Nat := 0
  researchMonths : Nat := 0
  nonprofitDollars : Nat := 0
  trainingDollars : Nat := 0
  programDollars : Nat := 0
  financeOrder : Bool := false
  permitsStorefront : Bool := false
  allowsBothDeliveries : Bool := false
  enforcementApplication : Bool := false
  needsDemonstrated : Bool := false
  periodicEvaluation : Bool := false
  financeConfirmsFundingExceedsYouthDemand : Bool := false
  expertsInvited : Bool := false
  agenciesDetermineSharing : Bool := false
  meets2014Levels : Bool := false
  enhancesFunding : Bool := false
  majorityAndFurthersPurpose : Bool := false
  maintains2027Floors : Bool := false
  publicUniversitySelected : Bool := false
  publicReports : Bool := false
  universityContractApproved : Bool := false
  consolidation : Bool := false
  recommendation : Bool := false
  eligibleCosts : List Nat := []
  confirmedResearchTopics : List Nat := []
  implementedYouthPrograms : List Nat := []
  fundedRestoration : List Nat := []
  reportElements : List Nat := []
  grantDate : Option California.Date := none
  amendmentDate : Option California.Date := none
  publishedReport : Option California.Date := none

  deriving Repr, FromJson, ToJson

structure RegulatedTrustAllocations where
  netReceipts : Nat
  claimsForCosts : List Nat
  missingForCosts : Nat
  tierTwo : List Nat
  yearAllocation : Nat
  allocatedReserve : Nat
  generalTransfer : Nat
  reserveClosing : Nat
  unmetBaseline : Nat
  subaccountsFifths : (Nat × Nat × Nat)
  finalReleaseFifths : Option (Nat × Nat × Nat)
  deadline : Option California.Date
  eligibleLocality : Option Bool
  reportMet : Bool
  amendAllocations : Bool
  deriving Repr, DecidableEq, ToJson

def budgetRetail (x : RegulatedTrustData) : RegulatedTrustAllocations :=
  let y := x.fiscalStart
  let net := x.taxes+x.penaltiesInterestOther+x.fundEarnings-x.refunds
  let paused := y == 2022 || y == 2023
  let costs := (List.range 8).map fun k =>
    let amount := x.eligibleCosts[k]?.getD 0
    if paused && [0,1,2,4,7].contains k then 0
    else if k == 0 then min amount (x.taxes / 25) else amount
  let claims :=
    [if 2018 ≤ y && y ≤ 2028 then 10000000 else 0,
     if 2018 ≤ y && y ≤ 2022 then 3000000 else 0,
     10000000 * min 5 (y-2017), 2000000]
  let awarded := cappedReleases (net-costs.sum) claims
  let bridged := 2021 ≤ y && y ≤ 2023
  let current := if bridged then min awarded.2 x.baseline2020 else awarded.2
  let short := if bridged then x.baseline2020-current else 0
  let draw := min short x.reserveOpeningWithInterest
  let topup := if x.financeOrder && (y == 2022 || y == 2023) then
      RetailExcise.fillGap 150000000 x.priorGeneralSupport (short-draw) else 0
  let held := x.reserveOpeningWithInterest-draw+awarded.2-current
  let total := current+draw+topup
  { netReceipts := net
    claimsForCosts := costs
    missingForCosts := costs.sum-net
    tierTwo := awarded.1
    yearAllocation := current
    allocatedReserve := draw
    generalTransfer := topup
    reserveClosing := held
    unmetBaseline := short-draw-topup
    subaccountsFifths := RetailExcise.fifths total
    finalReleaseFifths := if y == 2024 then some (RetailExcise.fifths held) else none
    deadline := if y < 2017 then none else if bridged then some ⟨y+1,11,1⟩ else some ⟨y+1,7,15⟩
    eligibleLocality := (x.grantDate.filter fun t => t.valid && t.stamp ≥ 20250627).map
       (fun _ => x.permitsStorefront || (x.population ≤ 10000 && x.allowsBothDeliveries))
    reportMet := (List.range 8).all (fun k => x.reportElements.contains (k+1)) &&
       x.publishedReport.any (fun t => t.valid && t.stamp ≤ 20250301)
    amendAllocations := x.amendmentDate.any (fun t => t.valid && t.stamp ≥ 20280701) &&
       x.majorityAndFurthersPurpose && x.maintains2027Floors }

def applyBudgetRetail (x : RegulatedTrustData) := some (budgetRetail x)
def retailFundYear (y : Nat) : RegulatedTrustData :=
  {fiscalStart := y, taxes := 162000000, eligibleCosts := [9900000],
   priorGeneralSupport := 149000000, financeOrder := true,
   baseline2020 := 110000000, reserveOpeningWithInterest := 4000000}

theorem retail_reserve_and_combined_ceiling :
    (budgetRetail (retailFundYear 2023)).generalTransfer = 1000000 ∧
    (budgetRetail (retailFundYear 2023)).unmetBaseline = 5000000 ∧
    (budgetRetail (retailFundYear 2024)).claimsForCosts[0]? = some 6480000 ∧
    (budgetRetail (retailFundYear 2024)).finalReleaseFifths = some (12000000,4000000,4000000) := by decide +kernel

def regulatedBudget34018Rows (x : RegulatedTrustData) : TradeRows :=
  let v := budgetRetail x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true (x.taxes+x.penaltiesInterestOther-x.refunds)],
   [val true v.netReceipts],
   [traceIf true "Outside General Fund and constitutional revenue measures"]]

def regulatedBudget34019Rows (x : RegulatedTrustData) : TradeRows :=
  let v := budgetRetail x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let y := x.fiscalStart
  let cost (k : Nat) := val true (v.claimsForCosts[k]?.getD 0)
  let fixed (k : Nat) := val true (v.tierTwo[k]?.getD 0)
  let topic (k : Nat) := ok (x.confirmedResearchTopics.contains k)
  let youth (k : Nat) := ok (x.implementedYouthPrograms.contains k)
  let project (k : Nat) := ok (x.fundedRestoration.contains k)
  let flow := v.subaccountsFifths

  [[dateIf true ⟨y+1,6,15⟩, val true v.missingForCosts],
   [cost 0],
   [cost 1],
   [cost 2],
   [cost 3],
   [cost 4],
   [cost 5],
   [cost 6],
   [cost 7],
   [ok (y == 2022 || y == 2023)],
   [fixed 0, ok (x.publicUniversitySelected && x.publicReports && x.researchMonths ≤ 24)],
   [topic 1],
   [topic 2],
   [topic 3],
   [topic 4],
   [topic 5],
   [topic 6],
   [topic 7],
   [topic 8],
   [topic 9],
   [topic 10],
   [topic 11],
   [fixed 1],
   [fixed 2, ok (2*x.nonprofitDollars ≥ v.tierTwo[2]?.getD 0)],
   [fixed 3],
   [day v.deadline],
   [ratioIf true flow.1 5],
   [youth 1],
   [youth 2],
   [youth 3],
   [youth 4],
   [youth 5],
   [youth 6],
   [youth 7],
   [youth 8],
   [youth 9],
   [youth 10],
   [ok x.needsDemonstrated],
   [ok x.periodicEvaluation],
   [ratioIf true flow.1 125],
   [traceIf x.financeConfirmsFundingExceedsYouthDemand "Plan covering adults required"],
   [ok x.expertsInvited],
   [dateIf (y ≥ 2021) ⟨max 2023 (y+1),7,10⟩],
   [ratioIf true flow.2.1 5],
   [project 1],
   [project 2],
   [project 3],
   [ok x.agenciesDetermineSharing, traceIf (y < 2023) "First consideration for restoration"],
   [ok (x.meets2014Levels && x.enhancesFunding)],
   [ratioIf true flow.2.2 5],
   [val true x.trainingDollars],
   [val true x.programDollars],
   [ok (v.eligibleLocality == some true), ok (v.eligibleLocality == some true && x.enforcementApplication)],
   [ok (x.agenciesDetermineSharing && (y < 2022 || (x.trainingDollars ≥ 10000000 && x.programDollars ≥ 40000000)))],
   [ok x.enhancesFunding],
   [ok v.amendAllocations]]

def regulatedBudget34019_01Rows (x : RegulatedTrustData) : TradeRows :=
  let v := budgetRetail x
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let y := x.fiscalStart
  let baselineDraw (k : Nat) := val (y == k) v.allocatedReserve

  [[val (2021 ≤ y && y ≤ 2023) v.yearAllocation, day v.deadline],
   [baselineDraw 2021],
   [baselineDraw 2022],
   [baselineDraw 2023],
   [dateIf true ⟨2026,1,1⟩, val (y == 2024) v.reserveClosing]]

def regulatedBudget34019_1Rows (x : RegulatedTrustData) : TradeRows :=
  let v := budgetRetail x
  let val (b : Bool) (n : Nat) := valueIf b n
  let y := x.fiscalStart

  [[val (y == 2022) 10000, val (y == 2023) 150000000],
   [val x.financeOrder v.generalTransfer],
   [val (y == 2022) v.generalTransfer, dateIf (y == 2022) ⟨2023,11,1⟩],
   [val (y == 2023) v.generalTransfer, dateIf (y == 2023) ⟨2024,11,1⟩],
   [dateIf true ⟨2026,12,31⟩]]

def regulatedBudget34020_1Rows (x : RegulatedTrustData) : TradeRows :=
  let v := budgetRetail x
  let ok (b : Bool) := traceIf b "Applicable"
  let scope (k : Nat) := ok (x.reportElements.contains k)

  [[dateIf true ⟨2025,3,1⟩, ok v.reportMet],
   [scope 1],
   [scope 2],
   [scope 3],
   [scope 4],
   [scope 5],
   [scope 6],
   [scope 7],
   [scope 8],
   [ok x.recommendation],
   [ok x.universityContractApproved],
   [ok x.consolidation]]

def retailFinanceCalcRule (k : String) (x : RegulatedTrustData) : Option (Resolution RegulatedTrustAllocations) := do
  guard (["CA:34018@RTC34018.202247443","CA:34019@RTC34019.2025181","CA:34019.01@RTC34019.01.20225634","CA:34019.1@RTC34019.1.20225635","CA:34020.1@RTC34020.1.20225636"].contains k)
  let r ← applyBudgetRetail x
  return .onlyWhen true r r

theorem retailFinanceCalc_exact (k : String) (x : RegulatedTrustData) (r : RegulatedTrustAllocations) :
    resolve (retailFinanceCalcRule k) x = some r ↔ permits (retailFinanceCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RetailFinanceQuestion where
  | regulatedBudget34018 (facts : RegulatedTrustData)
  | regulatedBudget34019 (facts : RegulatedTrustData)
  | regulatedBudget34019_01 (facts : RegulatedTrustData)
  | regulatedBudget34019_1 (facts : RegulatedTrustData)
  | regulatedBudget34020_1 (facts : RegulatedTrustData)
  deriving Repr, ToJson, FromJson

def retailFinancePlan : RetailFinanceQuestion → Plan TradeEffect
  | .regulatedBudget34018 x => ⟨"CA:34018@RTC34018.202247443",regulatedBudget34018Rows x⟩
  | .regulatedBudget34019 x => ⟨"CA:34019@RTC34019.2025181",regulatedBudget34019Rows x⟩
  | .regulatedBudget34019_01 x => ⟨"CA:34019.01@RTC34019.01.20225634",regulatedBudget34019_01Rows x⟩
  | .regulatedBudget34019_1 x => ⟨"CA:34019.1@RTC34019.1.20225635",regulatedBudget34019_1Rows x⟩
  | .regulatedBudget34020_1 x => ⟨"CA:34020.1@RTC34020.1.20225636",regulatedBudget34020_1Rows x⟩

abbrev retailFinanceRule := readPlan retailFinancePlan
theorem retailFinance_cases (k : String) (x : RetailFinanceQuestion) (v : Judgments TradeEffect) :
    resolve (retailFinanceRule k) x = some v ↔ permits (retailFinanceRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
