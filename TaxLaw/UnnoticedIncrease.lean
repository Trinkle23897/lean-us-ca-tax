import TaxLaw.CountyDisclosures
namespace TaxLaw.CountyMarket
open SourceReading Procedure Merchants Lean
inductive Kind where
 | realSecured | personalSecured | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure Roll where
 item : Kind
 onPriorSecuredRoll : Bool
 fullValueIncreased : Bool
 lawfulInflationOnly : Bool
 ratioOnly : Bool
 excludedPersonalEffectsRemovedValue : Nat
 statementRequired : Bool
 noticeSent619Or621 : Bool
 receivedPersonalNotice6192 : Bool
 taxPaidUnderProtestAndPetitionFiled : Bool
 priorReductionApplication : Bool
 computedTaxCents : Nat
 originalBillPaidInFull : Bool
 equalizedUsingOriginalRateCents : Option Nat
 deriving Repr,ToJson,FromJson
def requireIncrease (q : Roll) :=
 q.item == .realSecured && q.fullValueIncreased && !(q.lawfulInflationOnly || q.ratioOnly)
def personalNotice (q : Roll) :=
 q.item == .personalSecured && !q.statementRequired && q.excludedPersonalEffectsRemovedValue > 1000
def mayProtest (q : Roll) :=
 ((!q.onPriorSecuredRoll || (q.item == .realSecured && q.fullValueIncreased)) &&
   !q.noticeSent619Or621) || (personalNotice q && !q.receivedPersonalNotice6192)
structure Appeal where
 noticeIncrease : Bool
 optionalPersonalByJuly15 : Bool
 protestRoute : Bool
 mustEqualize : Bool
 reductionCents : Option Nat
 refundIfPaidCents : Option Nat
 deriving DecidableEq,Repr,ToJson
def appeal (q : Roll) :=
 let filed := mayProtest q && q.taxPaidUnderProtestAndPetitionFiled
 let relief := if filed then q.equalizedUsingOriginalRateCents.map (q.computedTaxCents-·) else none
 Appeal.mk (requireIncrease q) (personalNotice q) (mayProtest q) (filed && !q.priorReductionApplication)
  relief (if q.originalBillPaidInFull then relief else none)
theorem no_petition_no_cancellation (q : Roll) (h : q.taxPaidUnderProtestAndPetitionFiled=false) :
 (appeal q).reductionCents=none := by simp [appeal,h]
theorem reduction_bounded (q : Roll) (v : Nat) (h : (appeal q).reductionCents = some v) :
 v ≤ q.computedTaxCents := by
 simp only [appeal] at h
 split at h <;> cases e : q.equalizedUsingOriginalRateCents <;> simp [e] at h <;> omega
def silentBill (v : Nat) : Roll :=
 ⟨.personalSecured,true,false,false,false,v,false,true,false,true,false,24000,true,some 18000⟩
def lossOfPaper (sent : Bool) : Roll :=
 ⟨.realSecured,true,true,false,false,0,false,sent,false,true,false,1630000,true,some 1525000⟩
def noticeNeeded : Article "CA:619" :=
  ⟨onFacts requireIncrease⟩
def personalElection : Article "CA:619.2" :=
  ⟨onFacts (fun q : Roll => (personalNotice q,personalNotice q && !q.receivedPersonalNotice6192))⟩
def protestReductions : Article "CA:620" :=
  ⟨onFacts appeal⟩
def publicPosting : Article "CA:621" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (supervisorApproval,statutoryNewspaperOrWebsite,approvedPractice) := q
    supervisorApproval && statutoryNewspaperOrWebsite && approvedPractice)⟩
end TaxLaw.CountyMarket
