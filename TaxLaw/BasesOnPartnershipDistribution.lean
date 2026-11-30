import TaxLaw.CompanyBusinessTests
import TaxLaw.BuyoutOfPartner

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open PropertyPartnerLaw

structure NoncashContribution where
  deposit : FirmPartner.Deposit
  affected : Authority
  debtOnProperty : Nat
  deriving Repr, ToJson, FromJson

def memberDeposit (x : NoncashContribution) : List Finding :=
  let q := x.deposit
  let r := PropertyPartnerLaw.deposit q
  [amountIf (r.isSome && !q.investmentCompany351) 0 ++ optionalAmount (r.map (·.insideCost)) ++
      optionalAmount (r.map (·.outsideCost)) ++ optionalAmount (r.map (·.moneyExcessGain)),
   amountIf (r.isSome && q.investmentCompany351) (q.value-q.cost),
   reviewIf x.affected.gainWouldEnterNonUSPersonIncome "Check §721(c) regulations for recognition benefiting foreign persons.",
   reviewIf x.affected.intangibleTransferred "Test intangible transfers under §367(d)(3)."]

def memberLiabilities (x : NoncashContribution) : List Finding :=
  let r := debt (x.deposit.debt,x.debtOnProperty,x.deposit.value)
  [amountIf true r.1,amountIf true r.2.1,amountIf true r.2.2,
   instructionIf true "Treat debt as on sale or exchange of other property. Include relief in proceeds."]

def propertyAfterContribution (x : Later) : List Finding :=
  let rule := instructionIf true
  let r := PropertyPartnerLaw.later false x
  let openPeriod := shortWindow false x
  let ok := r.isSome && traced x
  let a := ok && x.kind == .receivable
  let b := ok && x.kind == .inventory
  let c := ok && x.kind == .capital
  [instructionIf a "Receivable.",dateIf a x.incoming,instructionIf a "Test contributor's hands.",
   balanceIf a x.recognized,
   instructionIf b "Inventory.",dateIf b x.incoming,instructionIf b "Test contributor's hands.",
   balanceIf (b && openPeriod) x.recognized,
   instructionIf c "Capital item.",dateIf c x.incoming,amountIf c (x.originalCost-x.originalValue),
   optionalAmount (r.map (·.capitalLoss)),
   rule "Apply definitions.", rule "§751(c) receivable.", rule "§751(d) ignoring §1231(b) period.",
   instructionIf (traced x) "Trace successive nonrecognition substituted basis.",
   instructionIf (x.chain.contains .cStock351) "End tracing into C corporation stock under §351."]

def propertyAfterDistribution (x : Later) : List Finding :=
  let r := PropertyPartnerLaw.later true x
  let d := r.bind (·.holdingDaysExceptInventoryTest)
  [balanceIf (r.isSome && traced x && x.kind == .receivable) x.recognized,
   balanceIf (r.isSome && income true x && x.kind == .inventory) x.recognized,
   countIf d.isSome (d.getD 0),
   instructionIf true "Ignore §1231(b) holding period when testing inventory.",
   instructionIf (traced x) "Trace successive nonrecognition substituted basis.",
   instructionIf (x.chain.contains .cStock351) "Exclude §351 C stock replacements."]

/-- Two independent lots, a marketable distribution with a nonbinding
    §732(a) limit, and a plain current or liquidating distribution. -/
structure SecuritiesDistribution where
  quoted : Quoted
  security : Security
  kind : Test
  tier : Tier
  plain : Allocation
  deriving Repr, ToJson, FromJson

def actualSecurityValue (x : SecuritiesDistribution) : Option Nat := do
  let s := x.security
  guard (s.currentFMV == x.quoted.securityValue)
  let raw ← marketPart s.currentFMV x.kind
  if raw == 0 then return 0
  if raw == s.currentFMV then afterExceptions s else
    if s.natureAndExceptionsConfirmed && x.quoted.liquidAfterExceptions <= raw
    then some x.quoted.liquidAfterExceptions else none

def computeMarketDistribution (x : SecuritiesDistribution) : Option QuoteResult := do
  guard (!x.security.own || x.quoted.preContributionNet == 0)
  let value ← actualSecurityValue x
  distribute {x.quoted with liquidAfterExceptions := value}

def distributionRules731 (x : SecuritiesDistribution) : List Finding :=
  let rule := instructionIf true
  let s := x.security
  let f := s.investment
  let y := x.quoted
  let amount := actualSecurityValue x
  let liquidValue := amount.getD 0
  let value := (marketPart s.currentFMV x.kind).getD 0
  let valid := amount.isSome
  let checked := computeMarketDistribution x
  let ok := checked.isSome
  let ordinary := payAssets x.plain
  let r := checked.getD ⟨0,0,0,0,0,0,0,0,0⟩
  [reviewIf (!ok) "Check eligibility, §732 cap and basis." ++
   instructionIf ok "Compute partner-level gain and loss.",
   amountIf ok (r.cashGain + r.securityGain) ++ optionalAmount (ordinary.map (·.partnerGain)),
   amountIf ordinary.isSome ((ordinary.map (·.partnerLoss)).getD 0) ++ instructionIf true "Recognize loss only for complete liquidation limited to money, receivables and inventory.",
   amountIf ordinary.isSome x.plain.money,
   amountIf ordinary.isSome (hotDue x.plain),
   rule "Treat recognized amount as sale or exchange of interest.",
   balanceIf ordinary.isSome ((ordinary.map (·.firmRecognizes)).getD 0),
   rule "Use deemed money for gain and §737.",
   amountIf ok r.treatedAsMoney,
   amountIf ok y.securityValue,
   rule "Definitions.",
   optionalAmount (marketPart s.currentFMV x.kind),
   rule "Include additional instruments.",
   rule "Fund interests.",
   rule "Common trust.",
   rule "Regulated fund offering or having outstanding redeemable shares.",
   rule "Readily convertible into or exchangeable for money or marketable securities.",
   rule "Value determined substantially by marketable securities.",
   rule "Traded precious metals except active business and regulatory exclusions.",
   rule "Entity substantially holding liquid assets.",
   rule "Partial look-through under regulations.",
   rule "Include stock, other equity, debt, options, forwards, futures, notional principal contracts and derivatives.",
   amountIf valid (value - liquidValue),
   instructionIf s.own "Prior partner contribution subject to anti-abuse provisions.",
   instructionIf (exceptAcquisition s && !s.own) "Apply acquisition and infusion exceptions under regulations.",
   instructionIf (allExempt f) "Investment partnership with eligible partner.",
   amountIf ok (liquidValue - r.treatedAsMoney),
   amountIf ok y.partnerNetGainBefore,
   amountIf ok y.partnerNetGainAfter,
   rule "Allow aggregation as same class and issuer under regulations.",
   rule "Investment definitions.",
   instructionIf (f.neverOtherTrade && f.alwaysSubstantiallyListedAssets) "Investment partnership.",
   rule "Money.",
   rule "Corporate shares.",
   rule "Evidence of debt.",
   rule "Rate, currency or equity notional contracts.",
   rule "Foreign currency.",
   rule "Interests and derivatives in listed assets.",
   rule "Prescribed assets.",
   rule "Combinations.",
   rule "Disregard specified activities.",
   rule "Investment, trading and dealing in covered assets.",
   rule "Other prescribed activities.",
   instructionIf (f.onlyEligibleContributions && !f.linkedNonrecognitionWithIneligibleTransferor) "Eligible contributor.",
   instructionIf f.linkedNonrecognitionWithIneligibleTransferor "Ineligible transferor and linked transferee.",
   rule "Look through tiers absent exception.",
   instructionIf (traceTier x.tier == some true) "Attribute lower-tier businesses and assets pro rata.",
   rule "Trace contributed partnership interests to underlying assets.",
   instructionIf (traceTier x.tier == some false) "Count untraced interest as listed investment.",
   amountIf ok r.deliveredSecurityBasis,
   amountIf ok y.securityBasis,
   amountIf ok r.securityGain,
   rule "Allocate any increase proportionally to unrealized appreciation.",
   amountIf ok r.retainedInterestBasis ++ amountIf ok r.gainEntering734,
   amountIf ok r.ofWhichOrdinary,
   rule "Apply Treasury antiavoidance and implementing rules.",
   rule "Subordinate to §§736,751,737 to extent of overlap."]

/-- The allocation is after any §732(d) choice, separately shown below. -/
structure DeliveredLots where
  amounts : Allocation
  index : Nat
  choice : PropertyPartnerLaw.Choice
  corporate : CorporateRecipient
  deriving Repr, ToJson, FromJson

def distributedAssetCosts (x : DeliveredLots) : List Finding :=
  let rule := instructionIf true
  let q := x.amounts
  let r := payAssets q
  let ok := r.isSome
  let other := coldDue q
  let assigned := hotDue q + other
  let hot := (r.map (·.hotBases)).getD ⟨1,[]⟩
  let cold := (r.map (·.otherBases)).getD ⟨1,[]⟩
  let hotReady := x.index < hot.numerators.length
  let ready := x.index < cold.numerators.length
  let hotValue := (hot.numerators[x.index]?).getD 0
  let value := (cold.numerators[x.index]?).getD 0
  let cost := total q.other Asset.cost
  let increase := other-cost
  let decrease := cost-other
  let c := x.corporate
  let effect := control c
  [reviewIf (!ok) "Resolve preferential distributions and asset classes before dividing basis." ++
   amountIf (!q.liquidated && ok) assigned,
   amountIf (!q.liquidated && ok) (q.basisBefore - q.money),
   amountIf (q.liquidated && ok) assigned,
   rule "Apply distributed property basis order.",
   amountIf ok (hotDue q),
   shareIf hotReady hotValue hot.denominator,
   amountIf ok other,
   amountIf ok cost,
   shareIf ready value cold.denominator,
   amountIf ok increase,
   amountIf ok (min increase (total q.other up)),
   amountIf ok (increase - total q.other up) ++ instructionIf (ok && increase > total q.other up) "Spread residual by market values.",
   amountIf ok decrease,
   amountIf ok (min decrease (total q.other down)),
   amountIf ok (decrease - total q.other down) ++ instructionIf (ok && decrease > total q.other down) "Spread residual by adjusted bases after prior decreases.",
   optionalAmount ((choose x.choice).map (·.2.2)) ++ instructionIf (overrideDue x.choice) "Check compulsory §743-as-if adjustment despite no §754 election.",
   rule "Exclude §751(b) sales or exchanges.",
   rule "Check corporate stock distributions.",
   instructionIf c.directOrTracedDistribution "Corporate partner receives stock.",
   instructionIf (c.immediateControl || c.obtainsControlLater) "Direct or subsequent control.",
   amountIf (triggering c) (c.firmStockBefore - c.partnerStockAfter),
   amountIf (triggering c) effect.1,
   instructionIf (!c.immediateControl && c.provedNoPlan) "Exception for established absence of a control plan.",
   rule "No immediate control.",
   rule "Establish absence of plan.",
   amountIf (triggering c) (possibleReduction c),
   amountIf (triggering c) c.propertyAtControl,
   rule "Excess above reducible basis.",
   amountIf (triggering c) effect.2.1 ++ instructionIf (effect.2.1 > 0) "Long-term capital gain.",
   amountIf (triggering c) effect.2.2,
   rule "Control under §1504(a)(2).",
   rule "Trace substituted stock basis from distribution.",
   rule "Reapply through controlled tiers.",
   rule "Apply implementing rules."]

def residualMemberBasis (q : Allocation) : List Finding :=
  let r := payAssets q
  let current := !q.liquidated && r.isSome
  [amountIf current ((r.map (·.interestLeft)).getD 0),amountIf current q.money,amountIf current (hotDue q + coldDue q)]

def commonBasisChange (x : FirmPartner.Delivery) : List Finding :=
  let ok := FirmPartner.validDelivery x
  let t := FirmPartner.release x
  let a := FirmPartner.adjustAfter x
  let change := ok && (x.election754 || a.requiredAbsentElection)
  [instructionIf (ok && !change) "Do not adjust remaining property.",
   instructionIf change "Effective §754 election or mandatory adjustment.",
   amountIf change a.increasesCommonBasis,amountIf change t.cashGain,
   amountIf (change && !x.untaxedLowerTierInterest) (x.insideAfter732d - t.basisIgnoringSecuritiesRule),
   amountIf change a.reducesCommonBasis,amountIf change t.liquidationLoss,
   amountIf (change && x.completeLiquidation) (t.basisIgnoringSecuritiesRule - x.insideAfter732d),
   instructionIf x.untaxedLowerTierInterest "Exclude specified lower-tier basis difference.",
   instructionIf change "Allocate among remaining assets under §755.",
   amountIf ok (lower x) ++ instructionIf (ok && a.requiredAbsentElection) "Reduction strictly exceeds $250000.",
   instructionIf true "Apply §743(d)(2) regulations.",
   instructionIf x.securitization "No deemed substantial reduction for securitization partnership."]

def paymentToRetiree (q : Liquidation) : List Finding :=
  let ok := considered q
  let r := separated q
  let x := q.facts
  let service := x.generalPartner && !x.capitalMaterial
  [instructionIf ok "Liquidation of retiring or deceased partner.",
   amountIf ok r.distributive,amountIf ok r.guaranteed,amountIf ok r.property,
   instructionIf service "Remove specified items from property allocation.",
   amountIf (ok && service) x.rawReceivables,amountIf (ok && service) (x.goodwill - q.goodwillInAgreement),
   instructionIf service "Both conditions required.",
   instructionIf (!x.capitalMaterial) "Capital immaterial.",instructionIf x.generalPartner "General partner."]

structure RetainedGain where
  ordinaryDelivery : FirmPartner.Delivery
  remainingAssets : List Retained
  assetToAdjust : Nat
  deriving Repr, ToJson, FromJson

def preContributionTotal (x : RetainedGain) : Option (Nat × Assignment) := do
  let q := x.ordinaryDelivery
  guard (FirmPartner.validDelivery q && q.security.isNone)
  guard ((x.remainingAssets.map (fun p => p.distributedOn.stamp)).eraseDups.length <= 1)
  let portions ← x.remainingAssets.mapM recentPart
  let cap := if q.returnOfOwnPropertyIncludingTraceTest then 0 else q.fmv-(q.outsideCost-q.cashIncludingNet752)
  return netted (cap,portions)

def retainedAssetAdjustments (x : RetainedGain) : List Finding :=
  let q := x.ordinaryDelivery
  let r := preContributionTotal x
  let n := (r.map (·.1)).getD 0
  let adjustment := (r.map (·.2)).getD ⟨1,[]⟩
  let value := adjustment.numerators[x.assetToAdjust]?
  let rule := instructionIf true
  [amountIf r.isSome n,amountIf r.isSome (q.fmv - (q.outsideCost-q.cashIncludingNet752)),
   amountIf r.isSome ((x.remainingAssets.filterMap recentPart).sum.toNat),
   rule "Additional to §731 gain. Character in proportion to net precontribution gain by character.",
   rule "Net hypothetical §704(c)(1)(B) recognition.",
   rule "Property contributed in preceding seven years.",rule "Held immediately before distribution.",
   rule "Assume distribution to other partner.",
   amountIf r.isSome (q.outsideCost+n) ++ instructionIf r.isSome "Apply before §732, disregard for §731 gain.",
   shareIf value.isSome (value.getD 0) adjustment.denominator,
   instructionIf q.returnOfOwnPropertyIncludingTraceTest "Exclude returned contribution, tracing underlying entity assets.",
   rule "Exclude §751(b) exchange portion.",rule "Use deemed money for marketable securities under §731(c)."]

def mortgageEntry : NoncashContribution := ⟨FirmPartner.mortgage 14000,⟨false,false⟩,14000⟩
def unquotedExit : Allocation := {splitInventory false with liquidated := false}
def mixedDistribution (qualifiedDelay : Bool) : SecuritiesDistribution :=
  ⟨exampleSeven,{monthsHeld (if qualifiedDelay then 14 else 13) with currentFMV := 120},
    .financial true false false,⟨false,90,10,100⟩,unquotedExit⟩
def twoClassesDelivered : DeliveredLots := ⟨splitInventory true,0,afterTwoYears 1,latePlan⟩
def retainedGainAndLoss : RetainedGain :=
  ⟨FirmPartner.withdrawalCase false,
   [⟨⟨2019,6,1⟩,⟨2025,10,1⟩,true,false,24000⟩,⟨⟨2022,6,1⟩,⟨2025,10,1⟩,true,false,-11000⟩],0⟩

theorem retained_contributed_loss_offsets_gain_before_step_up :
    (preContributionTotal retainedGainAndLoss).map (·.1) = some 13000 := by decide +kernel

theorem excluded_security_is_still_nonmoney_property_for_737 :
    (computeMarketDistribution (mixedDistribution false)).map (fun p => (p.securityGain,p.extra737)) = some (15,25) ∧
    (computeMarketDistribution (mixedDistribution true)).map (fun p => (p.securityGain,p.extra737)) = some (0,40) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
