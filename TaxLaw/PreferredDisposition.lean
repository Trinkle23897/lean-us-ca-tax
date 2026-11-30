import TaxLaw.PreferredAndDeemedStock

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (clause)

-- Supply §318 constructive ownership, §304(b)(2) E&P and ratable
-- dividend capacity for the tranche actually sold. Exclude amounts
-- (including associated basis) subject to separate nonrecognition.
inductive ShareOrigin where
  | distribution305 | reorganizationOrSplit | traces306Basis | incorporation351 | ordinary
  deriving Repr, FromJson, ToJson, DecidableEq
structure CashInstead where
  value : Nat
  issuerDividendCapacity : Nat
  acquiringCapacity304b2 : Nat := 0
  deriving Repr, FromJson, ToJson
structure PreferredSale where
  event : ShareOrigin
  issuedCommon : Bool := false
  originallyOnCommon : Bool := true
  laterExchangeSameIssuerForCommon : Bool := false
  commonConvertibleToOther : Bool := false
  someExcluded305a : Bool := false
  somePartIIINonrecognition : Bool := false
  dividendEquivalentOrExchangedFor306 : Bool := false
  conveyedAsRights : Bool := false
  exerciseRightValueAtDistribution : Option Nat := none
  atDistribution : CashInstead
  atSubstantialChange : Option CashInstead := none
  proceeds : Nat
  nonrecognizedProceeds : Nat := 0
  remainingBasis : Nat
  redeemed : Bool := false
  buyerOwnershipNotAttributed : Bool := false
  absolutelyNoInterestLeft318 : Bool := false
  meets302b3or4 : Bool := false
  completeLiquidationPartII : Bool := false
  secretaryFindsNoAvoidanceBoth : Bool := false
  underlyingDisposedBeforeOrWithThis : Bool := false
  secretaryFindsNoAvoidanceOfDisposition : Bool := false
  underlyingRetainedForRestoration : Bool := false
  sourceUSAAtDistribution : Bool := false
  attributionCharacterAndAllocationsEstablished : Bool
  deriving Repr, FromJson, ToJson
def hypothetical306 (x : PreferredSale) (f : CashInstead) :=
  let recipient := if x.event == .incorporation351 then f.acquiringCapacity304b2 else 0
  min f.value (recipient+f.issuerDividendCapacity)
def original306 (x : PreferredSale) :=
  {x.atDistribution with value := x.exerciseRightValueAtDistribution.getD x.atDistribution.value}
def revised306 (x : PreferredSale) := x.atSubstantialChange.getD (original306 x)
def fraction306 (x : PreferredSale) :=
  max (hypothetical306 x (original306 x)) (hypothetical306 x (revised306 x))
def common306 (x : PreferredSale) := x.issuedCommon && !x.commonConvertibleToOther
def exchangeEnds306 (x : PreferredSale) :=
  x.originallyOnCommon && x.laterExchangeSameIssuerForCommon && !x.commonConvertibleToOther
def origin306 (x : PreferredSale) :=
  match x.event with
  | .distribution305 => x.someExcluded305a && !(common306 x && x.originallyOnCommon)
  | .reorganizationOrSplit => !common306 x && x.somePartIIINonrecognition && x.dividendEquivalentOrExchangedFor306
  | .traces306Basis => true
  | .incorporation351 => !common306 x
  | .ordinary => false
def stock306 (x : PreferredSale) := origin306 x && fraction306 x > 0 && !exchangeEnds306 x
def noPriorPlan (x : PreferredSale) :=
  x.secretaryFindsNoAvoidanceBoth ||
    (x.underlyingDisposedBeforeOrWithThis && x.secretaryFindsNoAvoidanceOfDisposition)
def disposition306 (x : PreferredSale) : Payout.Tainted :=
  ⟨stock306 x,fraction306 x,x.redeemed,x.buyerOwnershipNotAttributed && x.absolutelyNoInterestLeft318,
   x.meets302b3or4,x.completeLiquidationPartII,noPriorPlan x,x.proceeds-x.nonrecognizedProceeds,x.remainingBasis⟩
def valid306 (x : PreferredSale) :=
  x.attributionCharacterAndAllocationsEstablished && x.nonrecognizedProceeds ≤ x.proceeds &&
    !(x.underlyingDisposedBeforeOrWithThis && x.underlyingRetainedForRestoration)
def ordinary306 (x : PreferredSale) :=
  match Payout.onSale (disposition306 x) with
  | .incomeThenGain o _ => o
  | _ => 0
def gain306 (x : PreferredSale) :=
  match Payout.onSale (disposition306 x) with
  | .incomeThenGain _ g => g
  | _ => 0
def basisRestored306 (x : PreferredSale) :=
  let t := disposition306 x
  if Payout.affects306 t && !x.redeemed && x.underlyingRetainedForRestoration then
    t.basis - (t.realized-ordinary306 x) else 0

theorem zero_at_both_dates (x : PreferredSale) :
    fraction306 x = 0 ↔ hypothetical306 x (original306 x) = 0 ∧ hypothetical306 x (revised306 x) = 0 :=
  by unfold fraction306; omega
def saleOfPreferred : PreferredSale :=
  {event := .distribution305, someExcluded305a := true, atDistribution := ⟨5000,5000,0⟩,
   proceeds := 5100, remainingBasis := 500, underlyingRetainedForRestoration := true,
   sourceUSAAtDistribution := true, attributionCharacterAndAllocationsEstablished := true}
-- Reg. §1.306-1, example 2. Basis not recovered in the sale goes
-- back to the common shares on which the preferred shares were issued.
theorem preferred_regulation_example :
    let x := saleOfPreferred
    ordinary306 x = 5000 ∧ gain306 x = 0 ∧ basisRestored306 x = 400 ∧
    gain306 {x with proceeds := 5501} = 1 ∧
    ¬stock306 {x with laterExchangeSameIssuerForCommon := true} ∧
    stock306 {x with laterExchangeSameIssuerForCommon := true,commonConvertibleToOther := true} :=
  by decide +kernel

def preferredRows (x : PreferredSale) : List Finding :=
  let ok := valid306 x
  let t := disposition306 x
  let qualified := ok && stock306 x
  let hits := qualified && Payout.affects306 t
  let sale := hits && !x.redeemed
  let organization := ok && x.event == .incorporation351
  let reorg := ok && x.event == .reorganizationOrSplit
  let modif := ok && x.atSubstantialChange.isSome
  let ordinary := ordinary306 x
  let necessary := fun b => instructionIf (ok && b)
  [[clause qualified (¬hits) (.dollars t.realized),
    clause (¬ok) False (.review "Verify origin, attribution and allocations for the recognized tranche.")],
   amountIf sale t.realized, amountIf sale ordinary, amountIf sale t.realized,
   amountIf sale (fraction306 x), amountIf sale (gain306 x), amountIf sale ordinary,
   amountIf sale t.basis, amountIf sale (gain306 x),
   [clause sale False (.instruction "Recognize no loss."),
    clause (sale ∧ x.underlyingRetainedForRestoration) False (.dollars (basisRestored306 x))],
   instructionIf sale "For §1(h)(11), test ordinary proceeds as a dividend.",
   [clause (hits ∧ x.redeemed) False (.instruction "Apply §301."),
    clause (hits ∧ x.redeemed) False (.dollars t.realized)],
   necessary (qualified && !hits) "Apply the disposition exception.",
   necessary (!x.redeemed && t.saleEndsAllIncluding318ToIndependent) "Independent complete termination.",
   necessary (!x.redeemed) "Sale outside a redemption.",
   necessary x.buyerOwnershipNotAttributed "Transferee's stock is not attributed to the seller.",
   necessary x.absolutelyNoInterestLeft318 "No remaining direct or constructive ownership.",
   necessary (x.redeemed && x.meets302b3or4) "Qualifying complete or partial redemption.",
   necessary (x.redeemed && x.completeLiquidationPartII) "Complete liquidation under part II.",
   amountIf qualified x.nonrecognizedProceeds,
   necessary (noPriorPlan x) "Absence of avoidance established to the Secretary.",
   necessary x.secretaryFindsNoAvoidanceBoth "Finding covers both distribution and disposition.",
   necessary (x.underlyingDisposedBeforeOrWithThis && x.secretaryFindsNoAvoidanceOfDisposition)
     "Original holding also disposed of by this time.",
   necessary (noPriorPlan x) "No plan with a principal purpose of income-tax avoidance.",
   necessary qualified "§306 stock.",
   necessary (x.event == .distribution305 && origin306 x) "Distribution excluded under §305(a), other than common on common.",
   necessary (reorg && !common306 x) "Noncommon stock.",
   necessary reorg "Received under §368, §355 or the applicable part of §356.",
   necessary (reorg && origin306 x) "Part III nonrecognition and dividend equivalence or replacement.",
   necessary (reorg && origin306 x) "Treat this receipt as a distribution.",
   necessary (x.event == .traces306Basis) "Basis traces to §306 stock outside the preceding branch.",
   necessary (fraction306 x == 0) "A substitute cash distribution has no dividend portion.",
   necessary (organization && qualified) "Noncommon §351 stock with a dividend-equivalent alternative.",
   amountIf organization (hypothetical306 x (original306 x)), amountIf organization (fraction306 x),
   necessary (organization || reorg) "Apply §318 and, where applicable, §304(c)(3)(B).",
   necessary (x.conveyedAsRights || x.exerciseRightValueAtDistribution.isSome) "Include rights and stock received upon exercise.",
   necessary x.conveyedAsRights "Rights count as stock.",
   amountIf (ok && x.exerciseRightValueAtDistribution.isSome) (original306 x).value,
   necessary x.laterExchangeSameIssuerForCommon "Test common stock received in exchange.",
   necessary (exchangeEnds306 x) "Release successor common stock in the same corporation.",
   necessary x.commonConvertibleToOther "Treat convertible common as noncommon.",
   [clause sale False (.instruction "Use the source a money dividend would have had at distribution."),
    clause (sale ∧ x.sourceUSAAtDistribution) False (.instruction "U.S. source ordinary amount is FDAP for §§871(a), 881(a).")],
   necessary modif "Retest after substantial changes in stock terms.",
   amountIf modif (max (original306 x).value (revised306 x).value),
   amountIf modif (fraction306 x),
   necessary (modif && fraction306 x == 0) "Neither date yields a dividend."]
end TaxLaw.CorporateEarningsLaw
