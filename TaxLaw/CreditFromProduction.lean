import TaxLaw.FactoringBoycottIncome
import TaxLaw.SharedSourceIncome

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (AllowedCredit)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- Single additional product line with one foreign basket. The
-- production fraction determines federal source. California nexus
-- and sales factors in the return cover the entire new business.
structure ForeignProductionYear where
  beforeProduct : Corp.Corporation2025
  product : SourceActivity
  levy : ForeignLevy
  proofOfPayment : TaxPaymentProof
  split : Option SplitOwnership
  ledger : International.HistoryFTC
  branchIncome : Bool
  verifiedForeignShareOfStateDeduction : Nat
  deduct901mAgainstForeignOnly : Bool
  singleCategoryWithoutLossAccountsAndOtherItemsDomestic : Bool
  deriving Repr, ToJson, FromJson
structure ProductionTaxes where
  federalSource : International.Divided
  disqualifiedTaxDeducted : Nat
  credit : AllowedCredit
  taxes : CompanyTaxes
  deriving DecidableEq, Repr, ToJson
def creditOnProduction (x : ForeignProductionYear) : Option ProductionTaxes := do
  let c := x.beforeProduct
  let levy := x.levy
  let p := potentialLevy levy
  let act := x.product
  let proof := x.proofOfPayment
  guard (validLevy levy && levy.claimant == .domesticCorporation && !p.prohibitedCountryNoOverride &&
    accrualProved proof && proof.relevantTaxYearEnd.valid2025 && (act.kind matches .madeInventory ..) &&
    x.singleCategoryWithoutLossAccountsAndOtherItemsDomestic && c.us.losses.isEmpty && c.us.regularFTC == 0)
  let source ← netSplitActivity act
  let deduction := if x.deduct901mAgainstForeignOnly then p.coveredAcquisitionDisqualified else 0
  let net := (source.foreign:Int)-deduction-x.verifiedForeignShareOfStateDeduction
  let candidate := {c with
    operatingProfit := c.operatingProfit + source.domestic + source.foreign,
    federalAdjustment := c.federalAdjustment - deduction}
  let trial ← (Corp.calculate candidate).toOption
  guard (x.verifiedForeignShareOfStateDeduction ≤ trial.caTaxDeductibleFederally &&
    proof.totalForeignNet == net && 0 ≤ net && net ≤ trial.federal.loss.taxable)
  let a : International.UsedCredit :=
    ⟨p,taxesAsRefunded proof,x.split.map splitTaxEvent,if x.branchIncome then .branch else .general,
      net,trial.federal.loss.taxable,trial.federal.regular,x.ledger,true⟩
  let r ← (International.checkPayment a).toOption
  let us := {candidate.us with regularFTC := r.year.usedCurrent+r.year.usedCarried}
  let both ← (Corp.calculate {candidate with us}).toOption
  return ⟨source,deduction,{r with redetermine := International.recalculate proof.gross},companyTaxLines both⟩
def productionCreditRule (k : String) (x : ForeignProductionYear) : Option (Resolution ProductionTaxes) :=
  if ["US:11","US:863","US:901","US:903","US:904","US:905","US:909","23151","23501"].contains k then
    (creditOnProduction x).map (fun r => .onlyWhen true r r) else none
theorem productionCredit_cases (k : String) (x : ForeignProductionYear) (r : ProductionTaxes) :
    resolve (productionCreditRule k) x = some r ↔ permits (productionCreditRule k) x r :=
  prescribed_effect _ _ _

def manufacturingCredit (purchase : Bool) : ForeignProductionYear :=
  -- The whole $200,000 California base includes $80,000 foreign
  -- income. This example allocates 40% of the state tax against it.
  let net := if purchase then 67928 else 72928
  let paid : TaxPaymentProof := ⟨⟨true,false,false,0,20000,true,false,0,false⟩,0,0,⟨2025,12,31⟩,net,[net],true⟩
  ⟨Cases.company,madeAbroad 20,overseasLevy purchase,paid,none,⟨List.replicate 10 0,900⟩,false,7072,purchase,true⟩
def productionWithOlderGap :=
  let x := manufacturingCredit true
  {x with
   proofOfPayment := {x.proofOfPayment with totalForeignNet := 64928,byCountry := [64928]},
   levy := {x.levy with acquisition := some {basisPurchase with priorAggregateCarry := 12000}}}
def productionSplit := {manufacturingCredit false with split := some (minoritySplitter 1000)}
def productionInLieu := {manufacturingCredit false with levy := substituteLevy}
def mergedForeignLines (x : ForeignProductionYear) :=
  (creditOnProduction x).map fun r =>
    (r.taxes.californiaTax,r.taxes.federalTax,r.credit.year.usedCurrent,r.credit.year.carryBack,
     r.credit.year.oldestToLatestNext.sum,r.credit.suspendedToOtherYear)
set_option maxRecDepth 60000 in
theorem production_and_basis_on_both_returns :
    mergedForeignLines (manufacturingCredit false) = some (17680,22972,15315,900,3785,0) ∧
    mergedForeignLines (manufacturingCredit true) = some (17680,22972,14265,735,0,0) ∧
    mergedForeignLines productionWithOlderGap = some (17680,24607,12000,0,0,0) ∧
    mergedForeignLines productionSplit = some (17680,22972,15315,685,0,4000) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
