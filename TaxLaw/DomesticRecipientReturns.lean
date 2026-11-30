import TaxLaw.ShareholderProperty
import TaxLaw.IntercompanyDividends

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- A single domestic payer distributes at year-end. Tax liabilities
-- and any gain on distributed property are reflected in its E&P.
-- One current §179 deduction is the only §312(k)/(n) difference.
-- Its tax amount is jurisdiction-specific. All allocations are
-- proportionate to the net dollar distribution for this event.
structure PayerBalance where
  accumulated : Int
  currentAfterTaxBefore179 : Int
  allowed179 : Nat
  recipientStockBasis : Nat
  deriving Repr, FromJson, ToJson
structure DomesticReceiptYear where
  recipientBeforeDistribution : Corp.Corporation2025
  register : ShareRegister
  window : DividendWindow
  property : Payout.Assets
  netDistributedAllOwners : Nat
  us : PayerBalance
  ca : PayerBalance
  soleProRataYearEndAndEarningsAssumptionsVerified : Bool
  independentDomesticNoOtherLimitsDebt1059OrEliminations : Bool
  deriving Repr, FromJson, ToJson
def recipientCeiling (x : DomesticReceiptYear) (modified : Bool) (y : PayerBalance) :=
  let ordinary := ratable179 ⟨y.allowed179,0,false,true⟩
  let actual := Payout.pool y.accumulated (y.currentAfterTaxBefore179 - if modified then y.allowed179 else ordinary)
  DRD.ratio (min x.netDistributedAllOwners actual) x.netDistributedAllOwners (Payout.amount x.property)
def taxableReceipt (x : DomesticReceiptYear) (state otherwise : Bool) : PropertyReceipt :=
  let y := if state then x.ca else x.us
  ⟨⟨.moneyPropertyOrSecurities,false,.withRespectToStock⟩,⟨2025,12,31⟩,x.property,
   x.soleProRataYearEndAndEarningsAssumptionsVerified,y.recipientStockBasis,recipientCeiling x false y,0,
   some ⟨x.register,otherwise,false,some (recipientCeiling x true y)⟩⟩
def corporateLot (x : DomesticReceiptYear) (dividend : Nat) : ReceivedLot :=
  let direct := shareStake x.register .direct .value243
  ⟨⟨2025,12,31⟩,.normal,dividend,true,false,none,x.register,
   {part := .us243,grossDividend := dividend,period := x.window,limits := {income := 0}},
   ⟨direct,false,0,0,0⟩⟩
def afterDividends (x : DomesticReceiptYear) (u s : Payout.Shareholder) : Option DRD.Result := do
  let d ← facts243 (corporateLot x u.dividend)
  -- DRD.calculate adds the federal dividend to common operating income.
  let f := Payout.gainCompany x.recipientBeforeDistribution u.taxableGain
    ((s.dividend : Int)-u.dividend+s.taxableGain)
  (DRD.calculate ⟨f,d,x.independentDomesticNoOtherLimitsDebt1059OrEliminations,none⟩).toOption
structure RecipientTax where
  modifiedFederalEarnings : Bool
  us : Payout.Shareholder
  state : Payout.Shareholder
  rate : Nat
  allowed243 : Nat
  allowed24402 : Nat
  company : CompanyTaxes
  deriving Repr, ToJson, DecidableEq
def receiptTaxes (x : DomesticReceiptYear) : Option RecipientTax := do
  guard (Payout.commonC x.recipientBeforeDistribution && x.independentDomesticNoOtherLimitsDebt1059OrEliminations &&
    0 < x.netDistributedAllOwners && Payout.amount x.property ≤ x.netDistributedAllOwners)
  let usOrdinary ← apply301 false (taxableReceipt x false false)
  let ca ← apply301 true (taxableReceipt x true false)
  let defaultTax ← afterDividends x usOrdinary ca
  let event := taxableReceipt x false (defaultTax.allowedUS > 0)
  let modified ← event.corporateOwner.bind (useSpecial301 false)
  let us ← apply301 false event
  let final ← if modified then afterDividends x us ca else some defaultTax
  return ⟨modified,us,ca,final.eligible.percent,final.allowedUS,final.allowedUnder24402,companyTaxLines final.company⟩
def domesticReceiptRule (k : String) (x : DomesticReceiptYear) : Option (Resolution RecipientTax) :=
  if ["US:243","US:246","US:301","US:312","US:316","US:317","US:318","24402","24451","24452"].contains k then
    (receiptTaxes x).map fun r => .onlyWhen true r r else none
theorem domesticReceipt_cases (k : String) (x : DomesticReceiptYear) (r : RecipientTax) :
    resolve (domesticReceiptRule k) x = some r ↔ permits (domesticReceiptRule k) x r :=
  prescribed_effect _ _ _

def corporateYearEnd (addOption addShare : Bool) : DomesticReceiptYear :=
  let marginal := if addShare then [[]] else if addOption then [[ShareEdge.via .option]] else []
  let r : ShareRegister :=
    ⟨[commonBlock 1 1999 1999 [[]],commonBlock 2 1 1 marginal,commonBlock 3 8000 8000 []],true,true⟩
  let days : DividendWindow :=
    {acquired := ⟨2022,1,1⟩,exDay := ⟨2025,12,10⟩,through := ⟨2025,12,31⟩}
  ⟨Cases.company,r,days,⟨100000,0,0,0,0,0,0⟩,500000,⟨0,525000,125000,30000⟩,
    ⟨0,505000,25000,30000⟩,true,true⟩
def ownershipReceiptLines (x : DomesticReceiptYear) :=
  (receiptTaxes x).map fun v =>
    ((v.modifiedFederalEarnings,v.us.dividend,v.us.remainingBasis),
     (v.allowed243,v.state.dividend),(v.company.federalTax,v.company.californiaTax))
set_option maxRecDepth 80000 in
theorem one_share_option_and_direct_ownership :
    ownershipReceiptLines (corporateYearEnd false false) = some ((false,100000,30000),(50000,100000),(27787,17680)) ∧
    ownershipReceiptLines (corporateYearEnd true false) = some ((true,80000,10000),(40000,100000),(25687,17680)) ∧
    ownershipReceiptLines (corporateYearEnd false true) = some ((true,80000,10000),(52000,100000),(23167,17680)) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
def shortCorporateLot : DomesticReceiptYear :=
  let q := corporateYearEnd false true
  {q with window := {q.window with acquired := ⟨2025,11,16⟩}}
set_option maxRecDepth 80000 in
theorem failure_of_246_blocks_301e :
    (receiptTaxes shortCorporateLot).map (fun v =>
      (v.modifiedFederalEarnings,v.us.dividend,v.allowed243,v.allowed24402)) =
      some (false,100000,0,0) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
