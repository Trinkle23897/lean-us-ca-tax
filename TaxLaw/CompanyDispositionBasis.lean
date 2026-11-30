import TaxLaw.IncomeFromStateContracts
import TaxLaw.StateChangesOfBasis
import TaxLaw.StateGiftIncrease
import TaxLaw.PredecessorActs
import TaxLaw.AttributeAssets
import TaxLaw.FunctionalCurrency

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Disposition (Sale CAEvent)

inductive TermHere where
  | life | years | incomeOfTrust | other
  deriving Repr, DecidableEq, FromJson, ToJson

structure StateAssetSale where
  money : Nat
  property : Nat
  purchaserTaxReimbursed : Nat
  sellerTaxPaidByPurchaser : Nat
  gainBasis : Nat
  lossBasis : Nat
  interest : TermHere
  coveredGain : Nat
  coveredLoss : Nat
  transferredWhole : Bool
  specialRecognition : Bool
  installment : Option EntityIncomeLaw.FirstYear
  deriving Repr, FromJson, ToJson

def saleOfTerm (x : StateAssetSale) : Sale :=
  ⟨x.money,x.property,x.purchaserTaxReimbursed,x.sellerTaxPaidByPurchaser,
   ⟨x.gainBasis,x.lossBasis⟩,x.interest != .other,⟨x.coveredGain,x.coveredLoss⟩,
   x.transferredWhole,x.specialRecognition || x.installment.isSome⟩

def stateTermRows (q : StateAssetSale) : List Finding :=
  let x := saleOfTerm q
  let ok := Disposition.validSale x
  let interest := ok && x.lifeTermOrIncomeTrustInterest
  let limited := interest && !x.entireInterestTransferred
  let r := Disposition.recognized x
  let contract := q.installment.bind fun y =>
    if ok && !q.specialRecognition && y.sale.price == Disposition.realized x &&
        y.sale.adjustedCost == (Disposition.termBasis x).gain then EntityIncomeLaw.installmentYear y
    else none
  [balanceIf ok (Disposition.profitLoss x) ++ reviewIf (!ok) "Check dual basis, covered part and tax reimbursement.",
   amountIf ok (Disposition.realized x),
   amountIf ok x.reimbursementOfPurchaserTax,
   amountIf ok x.purchasersPaymentOfSellerTax,
   balanceIf (ok && r.isSome) (r.getD 0) ++
     instructionIf (ok && q.specialRecognition) "Determine recognition under §24902.",
   optionalAmount contract ++ reviewIf (q.installment.isSome && contract.isNone) "Check installment terms.",
   amountIf limited (Disposition.termBasis x).gain ++ amountIf limited (Disposition.termBasis x).loss,
   instructionIf interest "Covered term interest.",
   instructionIf (q.interest == .life) "Life interest.",
   instructionIf (q.interest == .years) "Interest for a term of years.",
   instructionIf (q.interest == .incomeOfTrust) "Trust income interest.",
   instructionIf (interest && x.entireInterestTransferred) "Retain covered basis when the transaction transfers the entire interest."]

def dispositionOfLife (whole : Bool) : StateAssetSale :=
  ⟨62500,20000,3000,500,70000,60000,.life,55000,45000,whole,false,none⟩

theorem whole_transfer_retains_term_basis :
    Disposition.recognized (saleOfTerm (dispositionOfLife true)) = some 10000 ∧
    Disposition.recognized (saleOfTerm (dispositionOfLife false)) = some 65000 := by decide +kernel

def fxHere (p : Overseas.CurrencyCase) : List Finding :=
  let r := Overseas.convert p
  let treatment := match r.kind with
    | .external => "TaxLaw.Overseas.FXKind.external"
    | .personalExclusion => "TaxLaw.Overseas.FXKind.personalExclusion"
    | .ordinary => "TaxLaw.Overseas.FXKind.ordinary"
    | .electedCapital => "TaxLaw.Overseas.FXKind.electedCapital"
  [instructionIf true treatment ++ centsIf true r.excludedCents ++
    ratableAdjustment (r.kind != .external) r.otherCents 100 ++
    reviewIf (r.kind == .external) "Determine treatment outside the ordinary or elected capital rules.",
   instructionIf true "Omit federal §988(a)(3) sourcing. Apply state sourcing rules."]

structure AdjustmentsForStateAsset where
  gainCost : Nat
  lossCost : Nat
  stateChanges : List CAEvent
  charity24357 : Bool
  realized : Nat
  fairValue : Nat
  deriving Repr, ToJson, FromJson

def stateAdjustedLot (q : AdjustmentsForStateAsset) : Option (Rat × Int) := do
  guard (q.lossCost ≤ q.gainCost && (!q.charity24357 || (q.fairValue > 0 && q.realized ≤ q.fairValue)))
  let parts := q.stateChanges.map ReplacementLaw.stateDelta
  let history ← ReplacementLaw.stepsFrom q.lossCost parts
  let base := history.getLast?.getD (q.lossCost : Int)
  return Disposition.adjustedValues ⟨q.gainCost,q.lossCost,base-q.lossCost,q.charity24357,q.realized,q.fairValue⟩

def adjustedLotRows (s : AdjustmentsForStateAsset) : List Finding :=
  let a := stateAdjustedLot s
  let r := a.getD (0,0)
  [shareIf a.isSome r.1.num.toNat r.1.den ++ balanceIf a.isSome r.2 ++
     reviewIf a.isNone "Check opening bases, all adjustments, negative balances and bargain-sale value.",
   ratioIf (a.isSome && s.charity24357) s.realized s.fairValue]

def bargainLot : AdjustmentsForStateAsset :=
  ⟨60000,60000,[.capital 24000 false,.wear true 2025 0 2000 4000 none],true,25000,100000⟩

theorem bargain_after_allowable_wear :
    stateAdjustedLot bargainLot = some (20000,80000) := by decide +kernel

/-- Evidence disambiguates the few legacy event constructors shared across
    multiple paragraphs. Each monetary adjustment is included just once. -/
structure StateCapitalEntry where
  event : CAEvent
  acquisitionCredit : Bool
  unamortizedEmergency : Bool
  deferredSection : Nat
  deriving Repr, ToJson, FromJson

def capitalParagraph (q : StateCapitalEntry) : Nat :=
  match q.event with
  | .capital _ false => 1
  | .capital _ true => if q.acquisitionCredit then 2 else 3
  | .wear true .. => if q.unamortizedEmergency then 7 else 5
  | .wear false .. => 6
  | .exemptDistribution .. => 8
  | .bond true .. => 9
  | .bond false .. => 10
  | .pledged .. => 11
  | .mine616or617OrResearch24366 .. =>
    if q.deferredSection == 616 then 12 else if q.deferredSection == 617 then 13
    else if q.deferredSection == 24366 then 14 else 0
  | .special (.specialDeducted ..) => 15
  | .special (.cleanFuel ..) => 16
  | .former1044 .. => 18
  | _ => 0

def stateCapitalRows (q : StateCapitalEntry) : List Finding :=
  let row := capitalParagraph q
  let n := ReplacementLaw.stateDelta q.event
  let needsCap := match q.event with
    | .wear true _ _ _ _ none => q.unamortizedEmergency
    | _ => false
  let ok := row > 0 && n.isSome && !needsCap
  let f := fun (i : Nat) => balanceIf (ok && row == i) (n.getD 0)
  let clean := match q.event with | .special (.cleanFuel d _) => decide (d > 19930630) | _ => false
  [balanceIf ok (n.getD 0) ++ reviewIf (!ok) "Check basis event, date, applicable wear ceiling and deduction category.",
   f 1,f 2,f 3,balanceIf (ok && 5 ≤ row && row ≤ 7) (n.getD 0),f 5,f 6,f 7,f 8,
   f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,instructionIf clean "In service after June 30, 1993.",f 18]

def stateGiftOrigin (q : California.Date × ReplacementLaw.Origin) : List Finding :=
  let p := ReplacementLaw.originalHolder q
  let trust := match q.2 with | .trustNotGiftBequestOrDevise .. => true | _ => false
  let amount := p.bind fun x =>
    match x with | .amounts g l => some (g,l) | _ => none
  let basis := fun (active : Bool) =>
    amountIf (active && amount.isSome) ((amount.map (·.1)).getD 0) ++
      amountIf (active && amount.isSome) ((amount.map (·.2)).getD 0)
  [basis (!trust) ++ instructionIf (p == some .boardMustSeekFacts) "FTB seeks the prior owner's facts." ++
    instructionIf (p == some .boardMustFindValueAtAcquisition) "Determine value when acquired by the prior owner.",
   basis trust ++ reviewIf p.isNone "Check acquisition dates and grantor basis plus recognized results."]

def increasedForGift (q : ReplacementLaw.GiftAdjustment) : List Finding :=
  let v := ReplacementLaw.giftTaxBasis q
  let r := v.join
  let onGift := r.any (·.onGiftOtherwiseEnactment)
  let both := ReplacementLaw.bothShares q
  let single := ReplacementLaw.shareOfTax q.giftTaxItem
  let increase := fun (a : Bool) => shareIf (r.isSome && a)
      ((r.map (·.adjustment24916Numerator)).getD 0) ((r.map (·.denominator)).getD 1)
  [reviewIf v.isNone "Verify enactment date, prior disposition, gift tax ratios and historical law.",
   increase onGift, increase (!onGift),shareIf r.isSome single.1 single.2,
   shareIf (r.isSome && q.spouseOnlyIfValid2513Split.isSome) both.1 both.2,
   instructionIf r.isSome "§24916 adjustment for §24917 purposes.",
   instructionIf (q.gift.year < 1955) "Use corresponding provisions in force at gift."]

def oldDispositionBasis (s : Disposition.CompanyOrigin) : List Finding :=
  let a := ExchangeGainLaw.earlyCorp s
  let i := match s with
    | .earlier q => if q.fromAct == .act1932 then 0 else 1
    | .corporate1954 .. => 2
    | .rightsBefore1955 .. => 3
  let item := fun (k : Nat) => optionalAmount (a.join.filter (fun _ => i == k))
  [item 0 ++ reviewIf a.isNone "Verify acquisition and tax year dates.", item 1,item 2,item 3]

structure CombinedDebtBasis where
  claim : ExclusionLaw.AssetClaim
  ownership : ExclusionLaw.Ownership
  firstDay : Nat
  discharge : Nat
  deriving Repr, ToJson, FromJson

def unitaryDebtRows (s : CombinedDebtBasis) : List Finding :=
  let operative := s.firstDay ≥ 19960101 && s.discharge ≥ s.firstDay
  let r := ExclusionLaw.recognizedBasis s.claim
  [amountIf operative (ExclusionLaw.depreciableInterest true s.ownership) ++
    optionalAmount ((r.filter (fun _ => operative)).map (·.closingBasis)) ++
    reviewIf (operative && r.isNone) "Check the property, priority and approved discharge allocation.",
   instructionIf operative "Apply the 1993 §1017 amendments after both date tests."]

def canceledInGroup : CombinedDebtBasis :=
  ⟨ExclusionLaw.protectedBasis false,.groupStock false true 6000,20250101,20250501⟩
end TaxLaw.CorporateEarningsLaw
