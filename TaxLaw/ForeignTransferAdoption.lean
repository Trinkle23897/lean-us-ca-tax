import TaxLaw.ForeignCorporateExchange
import TaxLaw.CompanyAndInvestorAmounts

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def exchangeRows367 (x : OutboundLot) : List Finding :=
  let valid := permittedLot x
  let general := valid && ordinaryTransfer x && !royaltyTransfer x
  let foreignShare := general && x.asset == .foreignPartySecurity && x.regulatoryStockException
  let stock := foreignShare && allowed361 x
  let other := valid && otherForeignExchange x
  let security := other && x.usPerson && x.securitiesSaleByUSPerson
  let assessed := other && x.adjustments.isSome
  let j := x.adjustments.getD {}
  let t := transferFor367 x
  [[clause general (stock ∨ x.designatedByRegulation) (.dollars (gainOrRoyalty x false).1),
    clause (¬valid) False (.review "Verify transaction, party status, partnership allocations, basis and regulatory findings.")],
   [clause foreignShare (¬allowed361 x) (.dollars 0)],
   [clause (valid ∧ x.partnershipShareBP.isSome) False (.dollars t.market),
    clause (valid ∧ x.partnershipShareBP.isSome) False (.dollars t.basis)],
   [clause (foreignShare ∧ x.event = .exchange361ab) (allowed361 x)
      (.instruction "The stock exception is unavailable under §361(a) or (b)."),
    clause (foreignShare ∧ x.event = .exchange361ab ∧ allowed361 x) False
      (.instruction "Domestic controlling coalition satisfies the basis and election requirements.")],
   amountIf (general && x.designatedByRegulation) 0,
   [clause assessed j.corporationStatusDeniedByRegulation (.instruction "Respect foreign corporation status."),
    clause (assessed ∧ j.corporationStatusDeniedByRegulation) False (.instruction "Apply the regulatory restriction."),
    clause (other ∧ x.adjustments.isNone) False (.review "Obtain the §367(b) regulatory adjustments.")],
   instructionIf security "Apply the regulatory rules for foreign stock or securities.",
   instructionIf (security && assessed) "Allocate current and deferred inclusions under the governing regulations.",
   [clause assessed False (.dollars j.currentGain),clause assessed False (.dollars j.currentDividend)],
   amountIf assessed j.deferredInclusion,
   [clause assessed False (.signedDollars j.earningsChange),clause assessed False (.signedDollars j.securityBasisChange),
    clause assessed False (.signedDollars j.assetBasisChange)],
   instructionIf (valid && spinDistribution x.event) "Treat the distribution as an exchange.",
   [clause (valid ∧ deemedShares367 x) False (.dollars t.market),
    clause (valid ∧ deemedShares367 x ∧ ¬x.deemedExchangeMeets351) False
      (.review "Determine recognition on the deemed exchange under the ordinary exchange rules.")]]

def intangibleRows367 (x : OutboundLot) : List Finding :=
  let eligible := permittedLot x && royaltyTransfer x
  let corp := eligible && !toPartnership367d x
  let sale := x.payments
  let value := intangibleIncome sale
  let revenue := amountIf eligible value
  let special := eligible && sale.commensurateValueMethodRequired != .ordinary
  let kind := fun a => instructionIf (x.asset == a) "Included in §367(d)(4)."
  [instructionIf corp "Foreign intangible transfer under §351 or §361.",
   instructionIf corp "Replace subsection (a).", amountIf corp value,
   instructionIf eligible "Treat the transferor as a seller.",
   instructionIf eligible "Consideration depends on productivity, use or disposition.",
   revenue, amountIf (eligible && sale.withinUsefulLife) (useIncome sale),
   amountIf (eligible && sale.dispositionDirectOrIndirect) (atDisposition sale),
   revenue, balanceIf corp (-(value : Int)),
   instructionIf eligible "Ordinary income in the applicable royalty category for §904(d).",
   instructionIf special "Apply the Secretary's required valuation method.",
   amountIf (special && sale.commensurateValueMethodRequired == .aggregate) value,
   amountIf (special && sale.commensurateValueMethodRequired == .realisticAlternatives) value,
   instructionIf special "Use the method found most reliable.",
   amountIf (eligible && toPartnership367d x) value,
   instructionIf (intangible367 x.asset) "Intangible property.",
   kind .patent,kind .creativeWork,kind .mark,kind .license,kind .methodOrInformation,
   kind .goodwillOrWorkforce,kind .otherIntangible]

def otherRows367 (x : OutboundLot) : List Finding :=
  let valid := permittedLot x
  let surplus := valid && x.usPerson && toForeign x && x.event == .contribution &&
    !deemedShares367 x && x.paymentSubjectTo367f
  [amountIf (valid && spinDistribution x.event && x.domesticDistributionToNonUSPerson) x.regulatoryDistributionGain,
   [clause (valid ∧ x.event = .liquidation332 ∧ x.liquidationToForeign80PercentHolder)
     x.liquidationReliefByRegulation (.instruction "Disapply §337(a) and (b)(1).")],
   amountIf surplus (x.market-x.adjustedBasis),amountIf surplus x.market,amountIf surplus x.adjustedBasis]

def retainedActiveBusiness (x : OutboundLot) : List Finding :=
  let valid := permittedLot x
  let general := valid && ordinaryTransfer x && !royaltyTransfer x
  [[clause True False (.instruction "California retains former §367(a)(3), subject to the former §361 restrictions."),
    clause general False (.dollars (gainOrRoyalty x true).1),
    clause (general ∧ localActive x) False (.instruction "Retain applicable loss and depreciation recapture."),
    clause (¬valid) False (.review "Verify active business abroad, excluded property, residual gain and regulatory reporting.")]]

inductive OffshoreCase where
  | foreign367 (lot : OutboundLot)
  | individual173211 (lot : OutboundLot)
  | corporation244541 (lot : OutboundLot)
  deriving Repr, FromJson, ToJson
def foreignTransferPlan : OffshoreCase → Plan Effect
  | .foreign367 x => ⟨"US:367",exchangeRows367 x ++ intangibleRows367 x ++ otherRows367 x⟩
  | .individual173211 x => ⟨"17321.1",retainedActiveBusiness x⟩
  | .corporation244541 x => ⟨"24454.1",retainedActiveBusiness x⟩
abbrev overseasContributionsRule := readPlan foreignTransferPlan
theorem overseasContributions_cases (k : String) (q : OffshoreCase) (v : Judgments Effect) :
    resolve (overseasContributionsRule k) q = some v ↔ permits (overseasContributionsRule k) q v :=
  prescribed_effect _ _ _

-- Same tangible lot and basis under both systems. The original
-- Reorg.move entry point handles Form 926 and both corporate taxes.
structure CompanyAssetAbroad where
  lot : OutboundLot
  firm : Corp.Corporation2025
  reported926 : Bool
  reportingRelief : Bool
  intentionalDisregard : Bool
  isolatedGainAndSameBasisAndOtherEffectsConfirmed : Bool
  deriving Repr, FromJson, ToJson
def companyAbroad (y : CompanyAssetAbroad) : Option Reorg.Outcome := do
  let x := y.lot
  guard (permittedLot x && ordinaryTransfer x && form367 x == .formation351 &&
    x.asset == .tangible && x.partnershipShareBP.isNone && x.adjustments.isNone)
  (Reorg.move ⟨y.firm,transferFor367 x,y.reported926,y.reportingRelief,y.intentionalDisregard,
    y.isolatedGainAndSameBasisAndOtherEffectsConfirmed⟩).toOption
structure OverseasTaxes where
  usGain : Nat
  stateGain : Nat
  reportRequired926 : Bool
  separatePenaltyCents : Nat
  company : CompanyTaxes
  deriving DecidableEq, Repr, ToJson
def overseasLines (r : Reorg.Outcome) : OverseasTaxes :=
  ⟨r.usGain,r.stateGain,r.reportRequired926,r.separatePenaltyCents,companyTaxLines r.company⟩
def outboundTaxRule (k : String) (x : CompanyAssetAbroad) : Option (Resolution OverseasTaxes) :=
  if ["US:367","24454.1"].contains k then
    (companyAbroad x).map fun y => .onlyWhen true (overseasLines y) (overseasLines y) else none
theorem outboundTax_cases (k : String) (x : CompanyAssetAbroad) (v : OverseasTaxes) :
    resolve (outboundTaxRule k) x = some v ↔ permits (outboundTaxRule k) x v :=
  prescribed_effect _ _ _
def oneForeignBuilding (active : Bool) : CompanyAssetAbroad :=
  ⟨{factoryAbroad with usedInActiveBusinessAbroad := active},Cases.company,true,false,false,true⟩
def recognizedAbroad (y : CompanyAssetAbroad) :=
  (companyAbroad y).map (fun r => (r.usGain,r.stateGain,r.separatePenaltyCents))
theorem two_reports_one_building :
    recognizedAbroad (oneForeignBuilding true) = some (200000,0,0) ∧
    recognizedAbroad (oneForeignBuilding false) = some (200000,200000,0) ∧
    recognizedAbroad {oneForeignBuilding false with reported926 := false} = some (200000,200000,10000000) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
