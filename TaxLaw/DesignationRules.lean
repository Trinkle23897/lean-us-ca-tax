import TaxLaw.ReturnContributions

namespace TaxLaw.IncomeDeductionsLaw
open Lean Checkoff CodeConstructionLaw

structure FormSpace where
  onForm : Bool
  anotherRemoved : Bool
  extraSpaceFound : Bool
  eligibleInChapterOrder : Bool
  deriving Repr, ToJson, FromJson

structure ChoiceFacts where
  filing : GiftAccount
  space : FormSpace
  receiptWithNoDesignee : Nat
  actualDirectCollectionCost : Nat
  allocationMatchesForm : Bool
  deriving Repr, ToJson, FromJson

def eligibleSpace (s : FormSpace) :=
  s.onForm || s.extraSpaceFound || (s.anotherRemoved && s.eligibleInChapterOrder)

def additionRequired (f : Fund) (s : FormSpace) :=
  match f with
  | .parkinson | .pediatric | .wildlife | .mental | .animals => eligibleSpace s
  | .supplies => s.onForm || (s.anotherRemoved && s.eligibleInChapterOrder)
  | _ => true

def noDesignee (receipt cost : Nat) :=
  taxLine (receipt > 0) "Reimburse the board's direct actual costs. Transfer the remainder to the General Fund." ++
  baseLine (receipt > 0 && cost ≤ receipt) (receipt-cost) ++
  missingEstimate (cost > receipt) "Verify available receipts for reimbursement."

def attributed (f : Fund) (s : Allocation) := s.totalPaid * aggregateFor f s.accepted

def giftAmount (f : Fund) (x : ChoiceFacts) (deduction : Bool) : EstimateLine :=
  let s := payGifts x.filing
  let num := (s.map (attributed f)).getD 0
  let den := (s.map Allocation.denominator).getD 1
  let pass := if f == .parks && deduction && x.filing.passReceived then passCost * den else 0
  [clause (x.space.onForm && num > 0) False (.fractionalDollars (num-pass) den)] ++
  missingEstimate (x.space.onForm && (s.isNone || num%den != 0))
    "Verify approval and actual amount posted before transferring dollars or claiming a deduction."

def giftRows (f : Fund) (x : ChoiceFacts) : List EstimateLine :=
  let form := x.filing
  let asked := aggregateFor f (allGifts form)
  let selected := x.space.onForm && asked > 0
  let pay := form.paymentsOverLiability.toNat
  let senior := f == .seniors
  let personal := personalCeiling form.primary + (form.secondary.map personalCeiling).getD 0
  let offer := taxUnless selected (pay == 0 || (senior && seniorDenied form))
       ("Taxpayer may direct an amount over tax liability to code " ++ toString f.code ++ ".") ++
     baseLine (selected && senior) personal
  let dollar := taxLine selected "Use whole dollars. Each signatory on a joint return may contribute." ++
    baseLine selected (aggregateFor f form.primary.choices) ++
    baseLine (selected && form.secondary.isSome) (aggregateFor f (form.secondary.map Signer.choices |>.getD []))
  let election := taxUnless selected (!form.individualOriginal || pay == 0)
      (if f == .dementia then "Individual return. Designation is irrevocable."
       else "Designation on the original return is irrevocable.") ++
    missingEstimate (f == .dementia && selected && !form.individualOriginal)
      "Check amendment rules separately. The text specifies an individual return."
  let undesignated := election ++ noDesignee x.receiptWithNoDesignee x.actualDirectCollectionCost
  let prorate := taxLine (selected && (combinedGifts form).length>1 && pay < total (combinedGifts form))
     "Allocate the available amount in proportion to the designated shares." ++ giftAmount f x false
  let label := taxLine (additionRequired f x.space)
      ("Provide the required name and designation on the return for " ++ f.program ++ ".") ++
    taxLine (f == .supplies && x.space.extraSpaceFound && !x.space.anotherRemoved)
      "FTB may nevertheless add the designation under §18871(e)."
  let space := taxUnless (!x.space.onForm) (!additionRequired f x.space) "Slot available for addition."
  let deduction := giftAmount f x true ++
    taxLine selected "Apply the Article 6 limits in the contribution year to the eligible amount."
  match f with
  | .seniors =>
    [offer,dollar, taxLine (selected && seniorDenied form) "Treat an insufficient designation as absent." ++
                    missingEstimate (competingSeniorClaims form) "Review effect on the other eligible signatory.",
     taxLine (invalidSenior form.primary || form.secondary.any invalidSenior)
       "Test each eligible signer's ceiling without §17054.1 and the credit actually reported.",
     taxLine (asked>pay) "Insufficient payments for both tax and contribution.",election,label,deduction]
  | .parkinson | .wildlife | .officers | .firefighters => [offer,dollar,undesignated,prorate,label,deduction]
  | .cancer | .pediatric => [offer,dollar,election,prorate,label,deduction]
  | .mental => [offer,dollar,election,label,deduction,space]
  | .supplies => [offer,dollar,election,prorate,label,space,deduction]
  | .parks =>
    let pass := selected && (payGifts form).any Allocation.parkEntitled
    [offer,dollar,undesignated,prorate,taxLine pass "One annual pass at a contribution of at least $195.",
     taxLine pass "Unlimited vehicle day use at listed parks for one year from issuance.",label,
     taxUnless pass (!x.allocationMatchesForm) "Transmit contact details necessary for DPR to issue the pass.",
     deduction]
  | _ => [offer,dollar,election,label,deduction]

def sampleElection (f : Fund) : ChoiceFacts :=
  let sg : Signer := ⟨[⟨f,if f == .parks then 240 else 153⟩],true,153⟩
  ⟨⟨sg,none,270,true,f == .parks⟩,⟨true,false,false,true⟩,0,0,true⟩

structure FederalBallot where
  chapter1 : Nat
  partIVCreditsExcludingC : Nat
  joint : Bool
  nonresidentAlien : Bool
  requested : Nat
  whenFiling : Bool
  laterTimeAuthorized : Bool
  prescribedMethod : Bool
  firstOrSignaturePage : Bool
  deriving Repr, ToJson, FromJson

def allowedBallot (x : FederalBallot) :=
  !x.nonresidentAlien && x.prescribedMethod && x.requested ≤ (if x.joint then 2 else 1) &&
  (if x.whenFiling then x.firstOrSignaturePage else x.laterTimeAuthorized)
def campaignRows (x : FederalBallot) : List EstimateLine :=
  let tax := x.chapter1 - x.partIVCreditsExcludingC
  [taxUnless (tax≥3) x.nonresidentAlien "Pay $3 per eligible designation under §9006(a)." ++
     baseLine (allowedBallot x) (campaign tax x.requested x.joint),
   baseLine true tax, taxLine (x.whenFiling || x.laterTimeAuthorized) "Designation window.",
   taxLine x.whenFiling "When filing the return.",
   taxLine (!x.whenFiling && x.laterTimeAuthorized) "Subsequent time approved by regulation.",
   taxUnless x.prescribedMethod (x.whenFiling && !x.firstOrSignaturePage) "Permitted place and manner."]
end TaxLaw.IncomeDeductionsLaw
