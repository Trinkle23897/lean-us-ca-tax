import TaxLaw.CompanyAndInvestorAmounts
import TaxLaw.DividendDeductionScreens
import TaxLaw.InsurerElections

namespace TaxLaw.CorporateEarningsLaw
open Lean

-- A path follows actual dividend rights through insurers and the
-- allocable shares of controlled partners, ending in the taxpayer
-- or a member of its combined report. Use disjoint routes.
structure InsurerPath where
  fractionsBP : List Nat
  throughInsurers : Bool
  throughControlledPartners : Bool
  deriving Repr, FromJson, ToJson
def pathWeight (p : InsurerPath) : Rat :=
  p.fractionsBP.foldl (fun (r : Rat) (part : Nat) => r*(part : Rat)/10000) 1
def insurerWeight (paths : List InsurerPath) := (paths.map pathWeight).sum
structure CaptiveGroupYear where
  recipient : BondLaw.InsurerPayment
  insurerIs25105Member : Bool
  totalGroupPremiumUnweighted : Nat
  -- Remove outside risks described in §24410(d)(4).
  fromGroupBeforeWeights : Nat
  riskMeasures24410d : List BondLaw.Members
  -- For each historical carrier-year, previously included dollars
  -- still in investment income, before §24410(d) related exclusions.
  priorInInvestment : List (List Nat)
  substantialStateTaxAvoidance : Option Bool
  regulatoryNoAvoidance : Bool
  currentEP : Nat
  ownershipPaths : List InsurerPath
  statementRequired : Bool
  statementNet : Option Int
  netWithoutStatement : Int
  interest : Nat
  dividendsOutsideGroup : Nat
  rent : Nat
  realized : Int
  grossExcludingAffiliateDividends : Nat
  netPremiumThisYear : Nat
  ftbInclusion : Option Nat
  unusedPriorInclusion : Nat
  subsequentDistribution : Nat
  paidToEligibleRecipientOrSuccessor : Bool
  historyClassOwnershipAndMethodsConfirmed : Bool
  deriving Repr, FromJson, ToJson
def excludeEarlier (c : BondLaw.Carrier) (prior : List Nat) : BondLaw.Carrier :=
  let years := c.priorFiveOrFewer.zipWith (fun y n =>
    {y with investmentAfterAdjustments := y.investmentAfterAdjustments - (n*y.scale : Nat)}) prior
  {c with priorFiveOrFewer := years}
def adjustedInsurers (x : CaptiveGroupYear) : BondLaw.Insurers :=
  let g := x.recipient.firm
  {g with all25105 := g.all25105.zipWith excludeEarlier x.priorInInvestment}
def predominantlyCaptive (x : CaptiveGroupYear) :=
  x.fromGroupBeforeWeights*2 > x.totalGroupPremiumUnweighted ||
    x.riskMeasures24410d.any (fun m => 2*BondLaw.exposure m.groupRisk > BondLaw.exposure m.totalRisk)
def maximumPremiumPct (x : CaptiveGroupYear) :=
  if predominantlyCaptive x then 40 else if x.recipient.firm.startYear ≥ 2008 then 15 else 10
def premiumTest24455 (x : CaptiveGroupYear) : Bool :=
  let firms := (adjustedInsurers x).all25105
  100 * BondLaw.averages firms true ≤ maximumPremiumPct x * BondLaw.averages firms false
def incomeNet (x : CaptiveGroupYear) :=
  if x.statementRequired then x.statementNet.getD 0 else x.netWithoutStatement
def investmentAttributed (x : CaptiveGroupYear) : Rat :=
  let income : Int := x.interest+x.dividendsOutsideGroup+x.rent+x.realized
  (incomeNet x : Rat)*income/x.grossExcludingAffiliateDividends
def proRata24455 (x : CaptiveGroupYear) : Rat := x.currentEP*insurerWeight x.ownershipPaths
def qualifying24455 (x : CaptiveGroupYear) :=
  x.recipient.constitutionalInsurerIncludingOutOfState && x.insurerIs25105Member &&
    premiumTest24455 x && x.substantialStateTaxAvoidance == some true && !x.regulatoryNoAvoidance
def inclusionCap24455 (x : CaptiveGroupYear) : Rat :=
  if qualifying24455 x then
    min (proRata24455 x) (max 0 (investmentAttributed x - x.netPremiumThisYear)) else 0
def actual24455 (x : CaptiveGroupYear) := x.ftbInclusion.getD 0
def ready24455 (x : CaptiveGroupYear) :=
  let facts := x.recipient
  let carriers := facts.firm.all25105
  let relevant := x.insurerIs25105Member && facts.constitutionalInsurerIncludingOutOfState && premiumTest24455 x
  x.historyClassOwnershipAndMethodsConfirmed && facts.firm.startYear == 2025 &&
    BondLaw.usablePayment facts && BondLaw.computed (adjustedInsurers x) &&
    x.priorInInvestment.length == carriers.length &&
    (carriers.zip x.priorInInvestment).all (fun z => z.1.priorFiveOrFewer.length == z.2.length) &&
    x.fromGroupBeforeWeights ≤ x.totalGroupPremiumUnweighted &&
    x.riskMeasures24410d.all BondLaw.memberData && x.grossExcludingAffiliateDividends > 0 &&
    x.ownershipPaths.all (fun p => !p.fractionsBP.isEmpty && p.fractionsBP.all (· ≤ 10000)) &&
    insurerWeight x.ownershipPaths ≤ 1 && (!x.statementRequired || x.statementNet.isSome) &&
    (!relevant || x.regulatoryNoAvoidance || x.substantialStateTaxAvoidance.isSome)
def inclusionSettled (x : CaptiveGroupYear) :=
  ready24455 x && (x.ftbInclusion.isSome || inclusionCap24455 x == 0) &&
    (actual24455 x : Rat) ≤ inclusionCap24455 x
def nextInsurerCredit (x : CaptiveGroupYear) :=
  let used := if x.paidToEligibleRecipientOrSuccessor then
    min x.subsequentDistribution (x.unusedPriorInclusion+actual24455 x) else 0
  (used,x.subsequentDistribution-used,x.unusedPriorInclusion+actual24455 x-used)
def allowance24410 (facts : BondLaw.InsurerPayment) (amount : Nat) :=
  (BondLaw.insurerDRD {facts with dividend := amount}).map (·.1)
def allowanceDollars (facts : BondLaw.InsurerPayment) (amount : Nat) : Option Nat := do
  let (n,d) ← allowance24410 facts amount
  guard (n ≥ 0 && d > 0 && n.toNat ≤ amount*d)
  return (n.toNat+d/2)/d

theorem previously_included_first (x : CaptiveGroupYear) :
    let (used,left,cost) := nextInsurerCredit x
    used+left = x.subsequentDistribution ∧ used+cost = x.unusedPriorInclusion+actual24455 x ∧
      (x.paidToEligibleRecipientOrSuccessor → left = 0 ∨ cost = 0) := by
  cases h : x.paidToEligibleRecipientOrSuccessor <;> simp [nextInsurerCredit,h] <;> omega
def premiumGroup (related : Nat) : CaptiveGroupYear :=
  let payerRisk : BondLaw.Members := ⟨37500,3750,0,.casualty 200,.casualty 1000⟩
  let groupRisk : BondLaw.Members := ⟨100000,related,0,.casualty 400,.casualty 2000⟩
  let previous : BondLaw.InsurerYear := ⟨62500,0,some ⟨62500,62500,0,.casualty 1,.casualty 1⟩,1⟩
  let affiliate : BondLaw.Carrier := ⟨2,[previous,previous],true,true⟩
  let group : BondLaw.Insurers := ⟨2025,(BondLaw.onlyOne 35000).all25105 ++ [affiliate]⟩
  let pay := {BondLaw.insurerDividend 80000 with firm := group,insurerMemberExposure? := some payerRisk}
  {recipient := pay,insurerIs25105Member := true,
   totalGroupPremiumUnweighted := 100000,fromGroupBeforeWeights := related,
   riskMeasures24410d := [groupRisk], priorInInvestment := [[0,0],[0,0]],
   substantialStateTaxAvoidance := some true,regulatoryNoAvoidance := false,currentEP := 80000,
   ownershipPaths := [⟨[6000],false,false⟩,⟨[4000,5000],true,true⟩],statementRequired := true,
   statementNet := some 100000,netWithoutStatement := 0,interest := 60000,
   dividendsOutsideGroup := 40000,rent := 0,realized := -10000,grossExcludingAffiliateDividends := 100000,
   netPremiumThisYear := 30000,ftbInclusion := some 40000,unusedPriorInclusion := 10000,
   subsequentDistribution := 45000,paidToEligibleRecipientOrSuccessor := true,
   historyClassOwnershipAndMethodsConfirmed := true}
theorem captive_group_boundary :
    ¬inclusionSettled (premiumGroup 50000) ∧ inclusionSettled (premiumGroup 50001) ∧
    allowanceDollars (premiumGroup 50001).recipient 40000 = some 13600 ∧
    nextInsurerCredit (premiumGroup 50001) = (45000,0,5000) := by decide +kernel
theorem removal_changes_ratio :
    premiumTest24455 {premiumGroup 50001 with priorInInvestment := [[12500,12500],[0,0]]} ∧
    ¬premiumTest24455 {premiumGroup 50001 with priorInInvestment := [[12501,12501],[0,0]]} :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
