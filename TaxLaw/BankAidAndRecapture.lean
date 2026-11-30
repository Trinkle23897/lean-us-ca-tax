import TaxLaw.DistributionFromThrift

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
inductive AgencySource where
  | fslic406f | resolutionTrust | fdicAuthorized | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure BankAssistance where
  source : AgencySource
  charter : Financial.Charter
  buildingLoanDisregardingAssetMix : Bool
  received : Date
  acquisitionOrMergerProvidingPayment : Option Date := none
  money : Nat
  fairValuePlusIssuePriceOfObligations : Nat
  refundedBenefitByExemptAssistance : Nat
  requestedBenefit : Nat
  non381Acquisition : Bool
  continuingEquity : Bool
  netEquityOpeningAfter585And593 : Int
  lossBeforeAssistance : Int
  consolidatedLossBeforeAssistance : Nat
  nolToYear : Nat
  priorDeferred : Nat := 0
  previouslyRecognized : Nat := 0
  yearsSinceDeferral : Nat := 0
  remainingEquityForAnnualTest : Int := 0
  accelerateRemainder : Bool := false
  -- A single prior deferral vintage. Excludes agency transfers,
  -- acquiring and new entities, loss guarantees and special exchanges.
  verifiedOrdinaryFFARecipientUnder1597AndNoSpecialRules : Bool
  deriving Repr, ToJson, FromJson
def assistedThrift (x : BankAssistance) :=
  x.buildingLoanDisregardingAssetMix || x.charter.domesticBuildingLoan
def assistance597 (x : BankAssistance) :=
  match x.source with
  | .fslic406f | .resolutionTrust => assistedThrift x
  | .fdicAuthorized => Financial.institution x.charter || assistedThrift x
  | .other => false
def thriftAidCA (x : BankAssistance) :=
  x.source == .fslic406f && x.charter.domesticBuildingLoan && x.received.valid &&
    (x.received.stamp ≤ 19881231 || x.acquisitionOrMergerProvidingPayment.any (fun d => d.valid && d.stamp ≤ 19881231))
structure AssistanceAccounts where
  direct : Nat
  recaptured : Nat
  untaken : Nat
  assetBasis : Nat
  unreimbursedBenefit : Nat
  deriving DecidableEq, Repr, ToJson
def regulatedAssistance (x : BankAssistance) : Option AssistanceAccounts := do
  guard (assistance597 x && x.received.valid2025 && x.verifiedOrdinaryFFARecipientUnder1597AndNoSpecialRules &&
    x.previouslyRecognized ≤ x.priorDeferred && (x.priorDeferred == 0 || x.yearsSinceDeferral > 0))
  let avail := x.money+x.fairValuePlusIssuePriceOfObligations
  let shortfall := (-x.netEquityOpeningAfter585And593).toNat
  let loss := x.lossBeforeAssistance.toNat
  let cap := if x.continuingEquity then
    max shortfall x.nolToYear + max loss x.consolidatedLossBeforeAssistance
    else shortfall+(loss-x.netEquityOpeningAfter585And593.toNat)
  let direct := min avail cap
  let account := x.priorDeferred-x.previouslyRecognized+(avail-direct)
  let opening := if x.priorDeferred == 0 then x.netEquityOpeningAfter585And593 else x.remainingEquityForAnnualTest
  let annual := (x.lossBeforeAssistance-direct-(if x.continuingEquity then 0 else opening)).toNat
  let required := if x.continuingEquity then
     x.priorDeferred * (min 6 x.yearsSinceDeferral) / 6 - x.previouslyRecognized else 0
  let take := if x.accelerateRemainder then account else min account (max annual required)
  return ⟨direct,take,account-take,x.fairValuePlusIssuePriceOfObligations,
          x.requestedBenefit-x.refundedBenefitByExemptAssistance⟩
def bankAssistanceRows (x : BankAssistance) : List Finding :=
  let covered := assistance597 x
  let aid := x.money+x.fairValuePlusIssuePriceOfObligations
  let r := regulatedAssistance x
  let n := fun f => optionalAmount (r.map f)
  let sale := covered && x.non381Acquisition
  [n AssistanceAccounts.direct ++ n AssistanceAccounts.recaptured ++ n AssistanceAccounts.untaken ++
     reviewIf (covered && r.isNone) "Determine treatment under §§1.597-1 through -7, including effective dates and assistance guarantees.",
   instructionIf sale "Taxable asset acquisition.",
   instructionIf sale "Account for aid at the transferor, including net worth assistance.",
   instructionIf sale "Allocate acquired asset basis including rights to federal assistance under §1.597-5.",
   n AssistanceAccounts.assetBasis ++ instructionIf (covered && !sale) "Trace asset bases and tax attributes.",
   amountIf covered (x.requestedBenefit-x.refundedBenefitByExemptAssistance),
   amountIf covered aid,
   amountIf (covered && (x.source == .fslic406f || x.source == .resolutionTrust)) aid,
   amountIf (covered && x.source == .fdicAuthorized) aid,
   instructionIf covered "Issuing consideration does not remove assistance from this definition.",
   instructionIf (assistedThrift x) "Building and loan association without the §7701(a)(19)(C) asset test."]
def oldThriftAssistanceRows (x : BankAssistance) : List Finding :=
  let legacy := thriftAidCA x
  [amountIf legacy (x.money+x.fairValuePlusIssuePriceOfObligations),
   amountIf legacy 0 ++ instructionIf legacy "Retain asset basis.",
   instructionIf legacy "§24425 cannot deny deductions allocable to this exempt assistance.",
   dateIf (legacy && x.received.stamp > 19881231) (x.acquisitionOrMergerProvidingPayment.getD x.received) ++
     instructionIf (!legacy) "Check receipt date, FSLIC, qualifying merger and the full charter test."]
def fdicAssistance : BankAssistance :=
  {source := .fdicAuthorized, charter := ⟨true,true,true,true,true⟩,buildingLoanDisregardingAssetMix := true,
   received := ⟨2025,2,14⟩,money := 34000,fairValuePlusIssuePriceOfObligations := 5000,
   refundedBenefitByExemptAssistance := 0, requestedBenefit := 3000,non381Acquisition := false,
   continuingEquity := true,netEquityOpeningAfter585And593 := -6000, lossBeforeAssistance := 4000,
   consolidatedLossBeforeAssistance := 4000, nolToYear := 7000,priorDeferred := 60000,
   previouslyRecognized := 12000, yearsSinceDeferral := 2,
   verifiedOrdinaryFFARecipientUnder1597AndNoSpecialRules := true}
def historicalMerger (day : Date) : BankAssistance :=
  {fdicAssistance with
    source := .fslic406f, received := ⟨1989,1,2⟩, acquisitionOrMergerProvidingPayment := some day,
    verifiedOrdinaryFFARecipientUnder1597AndNoSpecialRules := false}
def institutionInReceivership : BankAssistance :=
  {fdicAssistance with
    continuingEquity := false,netEquityOpeningAfter585And593 := -20000000,
    money := 30000000,fairValuePlusIssuePriceOfObligations := 0,lossBeforeAssistance := 0,
    consolidatedLossBeforeAssistance := 0,nolToYear := 0,priorDeferred := 0,previouslyRecognized := 0,
    yearsSinceDeferral := 0,requestedBenefit := 0}
theorem receives_above_equity_gap :
    regulatedAssistance institutionInReceivership = some ⟨20000000,0,10000000,0,0⟩ := by decide +kernel
theorem ffa_and_sixth_recovery :
    regulatedAssistance fdicAssistance = some ⟨11000,8000,68000,5000,3000⟩ ∧
    thriftAidCA fdicAssistance = false ∧
    thriftAidCA (historicalMerger ⟨1988,12,31⟩) = true ∧
    thriftAidCA (historicalMerger ⟨1989,1,1⟩) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
