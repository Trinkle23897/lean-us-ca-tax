import TaxLaw.ParentLiquidationReading
import TaxLaw.IssuerLiquidationReading
import TaxLaw.RepurchasingFamilyShares
import TaxLaw.SuccessorOperatingReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- Two domestic, independently taxed C corporations and a resident
-- individual minority holder. The distributed property goes to the
-- corporation. Split the remainder by actual liquidation rights
-- after reserving both liabilities of the winding-up company.
structure WindupCosts where
  land : Nat
  majorityStock : Nat
  minorityStock : Nat
  deriving Repr, FromJson, ToJson
structure WindupYear where
  issuer : Corp.Corporation2025
  recipient : Corp.Corporation2025
  history : List SubsidiaryHolding
  plan : WindupDates
  unencumberedLand : Nat
  cashBeforeIncomeTaxes : Nat
  us : WindupCosts
  state : WindupCosts
  minorityWages : Nat
  minorityLot : Taxable.Holding
  -- Value fractions give liquidation entitlements. No §367,
  -- insurer, RIC, PHC, consolidated or unitary group adjustment,
  -- capital loss, non-income tax reserve, or inherited attributes.
  timingDomesticScopeBasesAndAllOtherItemsVerified : Bool
  deriving Repr, FromJson, ToJson
def majorityOwner (x : WindupYear) (b : WindupCosts) (net : Nat) : EndingOwner :=
  {dates := x.plan,corporation := true,parentHistory := x.history,netPaidForShares := net,
   basisAllocatedUnder1001 := b.majorityStock,receivesAtLeastSomeForShares := true,
   datesHistoryAndApplicableOverridesVerified := x.timingDomesticScopeBasesAndAllOtherItemsVerified}
def landWindup (x : WindupYear) (b : WindupCosts) : EndingAssets :=
  let asset := {windingSite with value := x.unencumberedLand,basis := b.land,on := x.plan.on}
  {owner := majorityOwner x b asset.value,properties := [asset],index := 0,
   allItemsAndRegimesChecked := x.timingDomesticScopeBasesAndAllOtherItemsVerified}
def minorityReceipt (x : WindupYear) (b : WindupCosts) (paid : Nat) : Option RepurchaseAllocation := do
  let minor := {majorityOwner x b paid with
    corporation := false,parentHistory := [],basisAllocatedUnder1001 := b.minorityStock}
  let receipt ← receiptAtEnd minor
  guard (receipt.characterization == .stockExchange && receipt.exchangeGain ≥ 0 && paid > 0)
  pure (allocateRepurchase ⟨paid,b.minorityStock,0⟩ 0 true)
def finalRegister (history : List SubsidiaryHolding) : Option ShareRegister :=
  let last := history.foldl (fun (h : Option SubsidiaryHolding) x =>
    if h.any (fun t => x.since.stamp < t.since.stamp) then h else some x) none
  last.map (·.registry)
structure FinalTaxAccounts where
  successionClose : Option California.Date
  issuer : CompanyTaxes
  parent : CompanyTaxes
  minority : InvestorTaxes
  parentCash : Nat
  minorityCash : Nat
  usExchange : Int
  stateExchange : Int
  carryUS : Nat
  carryState : Nat
  deriving Repr, ToJson, DecidableEq
def finalTaxAccounts (x : WindupYear) : Option FinalTaxAccounts := do
  guard (x.timingDomesticScopeBasesAndAllOtherItemsVerified &&
    singleLossBase x.issuer && singleLossBase x.recipient &&
    x.plan.on.stamp == 20251231 && x.plan.on.stamp == x.minorityLot.soldOrHeldThrough.stamp &&
    !x.plan.seriesUnderPlan && x.plan.allTransferred && x.plan.remainedInLiquidation &&
    0 < x.unencumberedLand && max x.us.land x.state.land ≤ x.unencumberedLand)
  let u ← postEnding (landWindup x x.us)
  let s ← postEnding (landWindup x x.state)
  let register ← finalRegister x.history
  let share := equityRatio register .direct .allValue
  guard (u.parent == s.parent && (1:Rat)/2 < share && share < 1)
  let issuer ← (Corp.calculate (Payout.gainCompany x.issuer u.subsidiaryGain s.subsidiaryGain)).toOption
  guard (0 ≤ issuer.netTax && issuer.netTax.toNat ≤ x.cashBeforeIncomeTaxes)
  let total := x.cashBeforeIncomeTaxes-issuer.netTax.toNat+x.unencumberedLand
  let majority := DRD.ratio share.num.toNat share.den total
  let minority := total-majority
  guard (x.unencumberedLand ≤ majority && majority < total)
  let f ← receiptAtEnd (majorityOwner x x.us majority)
  let c ← receiptAtEnd (majorityOwner x x.state majority)
  guard (f.exchangeGain ≥ 0 && c.exchangeGain ≥ 0)
  let parent ← (Corp.calculate (Payout.gainCompany x.recipient f.exchangeGain c.exchangeGain)).toOption
  let d : SuccessionFacts :=
    {via := .liquidation,assetExchangeOtherwiseQualifies := u.parent,domesticNoSpecialClose := true,
     predecessorYear := EnterpriseLaw.calendar25,industry := .operating,completed := x.plan.through}
  let inherited ← inherits381 d
  let m ← minorityReceipt x x.us minority
  let n ← minorityReceipt x x.state minority
  let tax ← cashOwnerTaxes x.minorityLot x.minorityWages m n
  let basisUS ← u.ownerBasis
  let basisCA ← s.ownerBasis
  return ⟨inherited.bind (·.forcedClose),companyTaxLines issuer,companyTaxLines parent,tax.2,
    majority-x.unencumberedLand,minority,f.exchangeGain,c.exchangeGain,basisUS,basisCA⟩
def endingAccountsRule (key : String) (x : WindupYear) : Option (Resolution FinalTaxAccounts) :=
  if ["US:331","US:332","US:334","US:336","US:337","US:381","17321","24451","24461"].contains key
    then (finalTaxAccounts x).map fun v => .onlyWhen true v v else none
theorem endingAccounts_cases (k : String) (x : WindupYear) (r : FinalTaxAccounts) :
    resolve (endingAccountsRule k) x = some r ↔ permits (endingAccountsRule k) x r :=
  prescribed_effect _ _ _

def singleAssetLiquidation (votes : Nat) : WindupYear :=
  let lot := {(Payout.redemptionTest .other).holding with
    exDividend := singleWindup.on,soldOrHeldThrough := singleWindup.on}
  ⟨Cases.company,Cases.company,(windingParent votes).parentHistory,singleWindup,
   80000,100000,⟨40000,68000,20000⟩,⟨52000,73000,21000⟩,120000,lot,true⟩
def finalAccountsAt (votes : Nat) :=
  (finalTaxAccounts (singleAssetLiquidation votes)).map fun v =>
    ((v.successionClose.isSome,v.issuer.totalTax,v.parent.totalTax),
     (v.carryUS,v.carryState,v.usExchange,v.stateExchange),
     (v.minorityCash,v.minority.federalAGI,v.minority.californiaAGI))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 10000000 in
theorem ownership_changes_three_returns :
    finalAccountsAt 8000 = some ((true,27984,27984),(40000,52000,0,0),(30403,130403,129403)) ∧
    finalAccountsAt 7999 = some ((false,38339,40319),(80000,80000,45329,40329),(28332,128332,127332)) :=
  by refine ⟨?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
