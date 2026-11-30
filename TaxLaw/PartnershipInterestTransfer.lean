import TaxLaw.BasesOnPartnershipDistribution

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open PropertyPartnerLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def saleStepUp (x : FirmPartner.Purchase) : List Finding :=
  let rule := instructionIf true
  let ok := supported x
  let r := FirmPartner.special x
  let elect := ok && x.investmentElection.any FirmPartner.alternative
  let f := x.investmentElection.getD ⟨false,false,false,false,0,false,false,false,0⟩
  [reviewIf (!ok) "Check transfer eligibility, basis and inconsistent elections." ++
   instructionIf (ok && !r.required) "No common adjustment on transfer.",
   instructionIf (ok && r.required) "Election or substantial built-in loss.",
   amountIf (ok && r.required) r.transfereeOnly.toNat,
   amountIf (ok && r.required) (-r.transfereeOnly).toNat,
   balanceIf ok r.transfereeOnly ++ instructionIf ok "Adjust only for transferee. Determine proportionate share considering §704(c).",
   rule "Allocate under §755.",
   instructionIf (ok && r.severe) "Substantial built-in loss immediately after transfer.",
   amountIf ok (x.insideAssetCost - x.insideMarketValue),
   amountIf ok x.hypotheticalAllocatedLoss,
   rule "Apply avoidance regulations. Each alternative requires over $250000.",
   instructionIf elect "Electing investment partnership has no deemed substantial loss.",
   amountIf elect r.afterSpecialDisallowance,
   amountIf elect r.transfereeBasisNotReduced,
   amountIf elect x.distributionReduction732,
   rule "Electing investment partnership.",
   instructionIf f.effectiveIrrevocableElection "Election.",
   instructionIf f.fundButForAct3c1or7 "Investment company but for 1940 Act §3(c)(1) or (7).",
   instructionIf f.neverInBusiness "No trade or business.",
   instructionIf f.substantiallyAllInvestment "Substantially all assets investment.",
   ratioIf x.investmentElection.isSome f.cashBP 10000,
   instructionIf f.noBuiltInLossContributions "No built-in loss contributions.",
   instructionIf f.allPrivateBeforeMonth24 "Private interests before close of initial 24 months.",
   instructionIf f.actualRedemptionRestrictions "Substantive redemption limits.",
   countIf x.investmentElection.isSome f.termMonths,
   rule "Revoke only with Treasury consent.",
   rule "Apply implementing and avoidance rules.",
   instructionIf x.securitizationFund "No substantial loss for securitization partnership.",
   rule "Require sole issuance business, specified principal, discrete converting pool and no expected disposition."]

structure MemberExchange where
  sale : FirmPartner.Sale
  swap : Swap
  rightSource : Claim
  inventory : Inventory
  tiers : List (Nat × Nat)
  foreign : ForeignLimit
  deriving Repr, ToJson, FromJson

def ordinaryOnTransfer (x : MemberExchange) : List Finding :=
  let rule := instructionIf true
  let r := FirmPartner.onTransfer false x.sale
  let p := x.swap
  let goods := p.allInventoriesAfterAttribution
  let hot := FirmPartner.appreciated (worth goods) (aggregate goods)
  let f := x.rightSource
  let s := x.inventory
  let indirect := through (claim false f,x.tiers)
  let n := indirect.getD (0,1)
  [balanceIf true r.amountRealized,
   balanceIf true (FirmPartner.receivables false x.sale.fs),
   balanceIf true x.sale.fs.inventory,
   balanceIf true r.ordinary ++ balanceIf true r.capital,
   instructionIf p.hotForOtherOrOtherForHot "Disproportionate distribution.",
   rule "Hot categories.",
   instructionIf p.exchangedReceivable "Unrealized receivables.",
   instructionIf (p.exchangedInventory && hot) "Substantially appreciated inventory.",
   rule "In exchange for interest in other property.",
   rule "Or inverse exchange for money or other partnership property.",
   instructionIf (exchange p) "Treat as sale or exchange with partnership as constituted after distribution.",
   rule "Exceptions.",
   instructionIf p.contributedPortion "Partner-contributed property.",
   instructionIf p.payment736a "§736(a) retirement payments.",
   rule "Apply aggregate inventory test.",
   amountIf hot (worth goods) ++ amountIf hot (aggregate goods) ++ instructionIf hot "Value exceeds 120 percent of adjusted basis.",
   countIf true (goods.length - (qualified goods).length),
   amountIf (right f) (claim false f),
   instructionIf (f.source == .noncapitalGoods) "Delivery of noncapital goods.",
   instructionIf (f.source == .services) "Past or future services.",
   amountIf (extended f.purpose && !right f) (claim false f) ++ instructionIf (extended f.purpose) "Include potential ordinary recapture, discount and short-term obligation amounts. Exclude from §736.",
   instructionIf (bySubject s) "Inventory.",
   instructionIf s.partnership1221a1 "Stock or other §1221(a)(1) property.",
   instructionIf (s.partnershipNoncapitalAndNon1231 && !s.onlyUnderFormer1246) "Noncapital and non-§1231.",
   instructionIf s.partner1221a1OrNoncapitalNon1231 "Apply also in selling or distributee partner hands.",
   amountIf x.foreign.qualifyingDeemedForeignSale (limit false x.foreign),
   rule "Look through partnership tiers.",
   rule "Unrealized receivables.",
   rule "Inventory.",
   shareIf indirect.isSome n.1 n.2]

structure RetainedDistribution where
  allocation : Direction
  reductions : Blocked
  deriving Repr, ToJson, FromJson

def adjustmentToProperty (x : RetainedDistribution) : List Finding :=
  let q := x.allocation
  let ok := accept q
  let r := delayed x.reductions
  let decrease := q.distribution && q.proposed < 0
  [balanceIf ok q.proposed,
   instructionIf (decide (nearer q)) "Narrows the basis and value difference.",
   instructionIf q.methodPermittedByRegulations "Alternative allocation authorized.",
   instructionIf (q.originalCapitalClass == q.recipientCapitalClass) "Same statutory class.",
   instructionIf q.originalCapitalClass "Capital and §1231(b).",
   instructionIf (!q.originalCapitalClass) "Other class.",
   amountIf decrease r.2.1 ++ amountIf decrease r.2.2.1 ++
     instructionIf decrease "Floor at zero. Apply unused class reduction to later acquisitions.",
   instructionIf decrease "Special limits for §734(b) decrease.",
   instructionIf (decrease && q.protectedPartnerStock) "Exclude corporate partner and related stock.",
   amountIf decrease (min x.reductions.otherwiseToStock x.reductions.otherAfter),
   amountIf decrease r.2.2.2]

def inventoryAboveTest (one : Nat) : MemberExchange :=
  ⟨(FirmPartner.kumar 2200).us,stocked one,energy,disputed,[(1,2),(3,5)],foreignExample⟩

def barredCostReduction : RetainedDistribution :=
  ⟨⟨true,true,true,true,500,0,-300,false⟩,⟨900,600,300,200,250⟩⟩

/-- One ordinary contribution, intervening basis adjustments, one current
    nonliquidating distribution of securities and cash, then sale. No
    additional loss limitation, §751(b), §737 or special basis allocation.
    Receipt character and the security exception determination are premises. -/
structure MemberHistory where
  entry : FirmPartner.Deposit
  interveningBasisChange : Int
  paidOut : Quoted
  sold : FirmPartner.Sale
  deriving Repr, ToJson, FromJson

structure MemberSaleLedger where
  contributionGain : Nat
  enteringBasis : Nat
  beforeDistribution : Nat
  distribution : QuoteResult
  sale : FirmPartner.Gain
  deriving Repr, ToJson, DecidableEq

def historyToExit (ca : Bool) (q : MemberHistory) : Option MemberSaleLedger := do
  let entry ← PropertyPartnerLaw.deposit q.entry
  let adjusted := (entry.outsideCost:Int) + q.interveningBasisChange
  guard (adjusted >= 0 && q.paidOut.preContributionNet == 0)
  let d ← distribute {q.paidOut with outsideAdjusted := adjusted.toNat}
  let sale := FirmPartner.onTransfer ca {q.sold with taxBasis := d.retainedInterestBasis}
  return ⟨entry.recognizedAtTransfer+entry.moneyExcessGain,entry.outsideCost,adjusted.toNat,d,sale⟩

structure PartnerEvents where
  federal : MemberHistory
  california : MemberHistory
  sameEventsAndClassificationsCleared : Bool
  deriving Repr, ToJson, FromJson

structure SaleLedgers where
  federal : MemberSaleLedger
  california : MemberSaleLedger
  ordinarySaleAdjustment : Int
  capitalSaleAdjustment : Int
  deriving Repr, ToJson, DecidableEq

def partnershipLife (x : PartnerEvents) : Option SaleLedgers := do
  guard x.sameEventsAndClassificationsCleared
  let u ← historyToExit false x.federal
  let c ← historyToExit true x.california
  return ⟨u,c,c.sale.ordinary-u.sale.ordinary,c.sale.capital-u.sale.capital⟩

def memberTaxBasisRule (k : String) (x : PartnerEvents) : Option (Resolution SaleLedgers) :=
  if ["US:721","US:731","US:751","17855"].contains k then
    (partnershipLife x).map (fun r => .onlyWhen true r r)
  else none

theorem memberTaxBasis_cases (k : String) (x : PartnerEvents) (v : SaleLedgers) :
    resolve (memberTaxBasisRule k) x = some v ↔ permits (memberTaxBasisRule k) x v :=
  prescribed_effect _ _ _

def contributedAndSold (change : Nat) : PartnerEvents :=
  let base : MemberHistory :=
    ⟨⟨0,48000,70000,false,⟨0,2000,0,10000⟩,true⟩,12000,
     ⟨0,8000,55000,20000,55000,5000,0,false,0,0,0,true⟩,
     ⟨75000,2000,3000,0,⟨3000,0,4000,1000⟩⟩⟩
  ⟨base,{base with entry := {base.entry with cost := 48000+change}},true⟩

theorem distributions_and_sales_trace_both_outside_bases :
    (partnershipLife (contributedAndSold 2000)).map (fun r =>
      (r.federal.distribution.securityGain,r.california.distribution.securityGain,
       r.federal.distribution.deliveredSecurityBasis,r.ordinarySaleAdjustment,r.capitalSaleAdjustment))
      = some (6000,4000,26000,-4000,2000) := by decide +kernel

theorem one_seller_loss_forces_step_despite_overall_gain :
    (personal (FirmPartner.sameNet 0)).map (·.required) = some false ∧
    (personal (FirmPartner.sameNet 1)).map (·.transfereeOnly) = some (-250001) ∧
    (personal (FirmPartner.sameNet 1 true)).map (·.transfereeBasisNotReduced) = some 65000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
