import TaxLaw.CharitableElections
import TaxLaw.AdviserFiles
namespace TaxLaw.Checkoff
open SourceReading Procedure Merchants Lean
structure ReturnChoices where
  taxpayer : Personal.Input
  designated : List Gift
  usSelectedBy : Nat
  usChapterOneNetExcludingSubpartCPayments : Nat
  federalWithholdingAndPayments : Nat
  furtherCAPaymentAtFiling : Nat
  reportedSeniorCredit : Nat
  original2025FiledAndContributed2026PersonalLimitsPassReceiptAndNoOtherOffsetsConfirmed : Bool
  deriving Repr,ToJson,FromJson
structure Share where
  code : Nat
  dollars : Nat
  deriving Repr,ToJson,DecidableEq
structure CashResult where
  federalNetTax : Int
  stateNetTax : Int
  usDesignation : Nat
  usRefundOrNegativeBalance : Int
  stateRequestedLine110 : Nat
  stateOriginalRefundOrNegativeIncludingRequest : Int
  stateAvailableAfterAdditionalPayment : Nat
  rejectedSeniorDesignation : Bool
  allocations : List Share
  stateRemainingAfterAllocations : Int
  parkPass : Bool
  stateCandidateItemizedGiftIn2026 : Nat
  deriving Repr,ToJson,DecidableEq
def campaign (eligibleLiability requested : Nat) (joint : Bool) :=
  3 * min requested (ReturnsData.campaign eligibleLiability 0 joint)
def federalLines (tax : Int) (paid eligibleLiability requested : Nat) (joint : Bool) :=
 (campaign eligibleLiability requested joint,(paid:Int)-tax)
theorem never_changes_refund (tax : Int) (paid eligible a b : Nat) (j : Bool) :
  (federalLines tax paid eligible a j).2 = (federalLines tax paid eligible b j).2 := rfl
def allocateChecked (gs : List Gift) (a : Nat) : Except String (List Share) := do
  let requested := total gs
  if 0<a && a<requested && gs.length==1 then
    throw "Single insufficient partial payment requires independent allocation review."
  gs.mapM (fun g => do
     let u := g.designated * min requested a
     if requested==0 || u%requested != 0 then throw "No rounding rule assumed for nonintegral allocation."
     return ⟨g.selected.code,u/requested⟩)
def donated (p : ReturnChoices) : Except String CashResult := do
  let t := p.taxpayer
  let h := t.base.household
  let gs := p.designated
  let joint := h.filing == .mfj
  let seniors := (if h.head.age≥65 then 1 else 0) +
     (if joint && h.spouse.any (fun s => s.age≥65) then 1 else 0)
  if !p.original2025FiledAndContributed2026PersonalLimitsPassReceiptAndNoOtherOffsetsConfirmed ||
    t.base.california.residence.source?.isSome || p.usSelectedBy > (if joint then 2 else 1) ||
    (p.usSelectedBy==2 && p.usChapterOneNetExcludingSubpartCPayments<6) ||
    p.reportedSeniorCredit > 153*seniors ||
    (gs.map Gift.selected).eraseDups.length != gs.length || gs.any (fun g => g.designated==0) then
      throw "Verify separate valid US checkboxes, senior ages, per-person constraints and unique positive 2025 choices."
  let some ledger := t.localTaxes? | throw "State withholding and estimated-payment ledger required."
  let taxes ← Personal.calculate t
  let caBefore := (ledger.caWithholding + ((SALT.estimates ledger).map (·.amount)).sum : Nat)
  let stateCash := (caBefore:Int)-taxes.california.netTax
  let available := stateCash+p.furtherCAPaymentAtFiling
  let a := available.toNat
  let rejected := gs.any (fun g => g.selected==.seniors &&
     !validSenior g.designated (153*seniors) p.reportedSeniorCredit a)
  if gs.length>1 && gs.any (fun g=>g.selected==.seniors) && (rejected || a<total gs) then
     throw "Review competing senior and proportional designations."
  let approved := if rejected then [] else gs
  let shares ← allocateChecked approved a
  let paid := (shares.map Share.dollars).sum
  let parks := ((shares.filter (fun s => s.code == Fund.parks.code)).map Share.dollars).sum
  let pass : Bool := parks ≥ passCost
  let (campaignUsed,usCash) := federalLines taxes.federal.line.netTax p.federalWithholdingAndPayments
                              p.usChapterOneNetExcludingSubpartCPayments p.usSelectedBy joint
  return ⟨taxes.federal.line.netTax,taxes.california.netTax,campaignUsed,usCash,total gs,
           stateCash-total gs,a,rejected,shares,available-paid,pass,applyPass pass paid⟩
def checkboxes (gs : List Gift) (caPaid usSelected addCA : Nat) : ReturnChoices :=
  let paid := SALT.Ledger.mk true caPaid [] 0 0 none .income 0 0 none 0
  ⟨{Cases.baseline with localTaxes? := some paid},gs,usSelected,13455,18000,addCA,0,true⟩
def dual (caPaid usSelected addCA : Nat) : ReturnChoices :=
  checkboxes [⟨.food,200⟩,⟨.parkinson,100⟩] caPaid usSelected addCA
def parks (amount : Nat) : ReturnChoices := checkboxes [⟨.parks,amount⟩] 6000 1 0
end TaxLaw.Checkoff
