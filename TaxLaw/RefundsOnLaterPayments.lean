import TaxLaw.MultiTaxRefundWindows

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure PartialClaimTerms where
  initial : PeriodTerms
  chapter : String
  articles : List (Nat × String)
def coveredPartial (t : PartialClaimTerms) (a : DeterminedBalance) :=
  a.chapter == t.chapter && t.articles.contains (a.article,a.articleStart)
def applicableFiling (q : RefundWindow) :=
  !q.credit && q.filed.any (fun d => d.valid && d.stamp ≥ 20170101)
def subsequentClaim (t : PartialClaimTerms) (q : RefundWindow) : Option Bool :=
  if !applicableFiling q || classDispute t.initial q ||
      !q.determination.any (fun a => coveredPartial t a && ExciseSecurity.full a.unpaidCentsAtClaim > 0)
  then some false
  else resolveWindow t.initial q (priorExciseClaim t.initial q)
def additionalPaymentRows (src : String) (t : PartialClaimTerms) (q : RefundWindow) : Plan Effect :=
  let claim := subsequentClaim t q
  let covered := q.determination.any (coveredPartial t)
  let outstanding := (q.determination.map (fun a => ExciseSecurity.full a.unpaidCentsAtClaim)).getD 0
  ⟨src,[
    [clause (claim == some true) False
       (.instruction "Timely claim for subsequent payments on the same determination. Total attributed below."),
     clause (claim == some true) False (.cents (amountAttributed q)),
     clause claim.isNone False (.review "Verify eligibility, timing and suspension of the original claim."),
     clause (src == "43452.3" && claim == some false && applicableFiling q && covered &&
             outstanding > 0 && !classDispute t.initial q && (filedForm t.initial q).isSome)
       False (.review "Check any special same-site approval under §43452(e) or (f) before determining original validity.")],
    [clause covered False (.instruction "Count assessment, interest and penalty for this determination. Unpaid at claim filing."),
     clause covered False (.cents outstanding)],
    directRow (applicableFiling q) "Claim made on or after the effective date of the adding act, January 1, 2017."]⟩
theorem protect_penalty_payment :
    let t : PartialClaimTerms := ⟨tobaccoWindow,"4",[(2,"30201"),(3,"30221"),(4,"30241")]⟩
    subsequentClaim t ordinaryWindow = some true ∧ amountAttributed ordinaryWindow = 270 ∧
    subsequentClaim t {ordinaryWindow with form := {completeForm with written := false}} = some false ∧
    subsequentClaim t {ordinaryWindow with determination := some ⟨71,"4",2,"30201",none,⟨0,0,0⟩⟩} = some false :=
  by decide +kernel

inductive HazardFee where
  | hsc25205x2 | hsc25205x25c | hsc25205x25b | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure PairedLiability where
  overpaidFee : HazardFee
  alternativeFee : HazardFee
  overpaid : ExciseSecurity.Amounts
  otherPaid : Bool
  otherBeingAssessed : Bool
  sameSite : Bool
  samePeriod : Bool
  agencyFinalOnOther : Option Date
  judgmentFinalOnOther : Option Date
  deriving Repr,ToJson,FromJson
def mostRecentAction (q : PairedLiability) : Option Date := do
  guard (q.agencyFinalOnOther.all Date.valid && q.judgmentFinalOnOther.all Date.valid)
  match q.agencyFinalOnOther with
  | none => q.judgmentFinalOnOther
  | some d => return Procedure.later d q.judgmentFinalOnOther
def sameSiteLiability (fromFee toFee : HazardFee) (q : PairedLiability) :=
  q.overpaidFee == fromFee && q.alternativeFee == toFee && q.sameSite && q.samePeriod &&
    (q.otherPaid || q.otherBeingAssessed) && ExciseSecurity.full q.overpaid > 0
def specialFeeDays (q : PairedLiability) (approval : Date) :=
  approval.valid && (mostRecentAction q).any (fun d => d.stamp ≤ approval.stamp &&
    approval.stamp ≤ (California.Statute.plusDays 90 d).stamp)
-- CDTFA's pre-SB 166 §43452(e),(f) also covered §25205.25(b).
-- https://cdtfa.ca.gov/lawguides/vol4/hstl/hstl-43452.html
def pairedFeeBeforeSB166 (q : PairedLiability) :=
  [HazardFee.hsc25205x25b,.hsc25205x25c].any (fun fee =>
    sameSiteLiability .hsc25205x2 fee q || sameSiteLiability fee .hsc25205x2 q)
def legacySameSiteAmount (q : PairedLiability) (day : Date) :=
  if 20250101 ≤ day.stamp && day.stamp < 20260706 && pairedFeeBeforeSB166 q && specialFeeDays q day
  then some (ExciseSecurity.full q.overpaid) else none
structure HazardRefund where
  ordinary : RefundWindow
  special : PairedLiability
  -- One submission of hazardous waste for disposal under §25205.25(b).
  customerFee : HazardFee
  customer : CustomerOverpayment
  deriving Repr,ToJson,FromJson
def hazardWindowRows (src : String) (t : PeriodTerms) (q : HazardRefund) : Plan Effect :=
  let w := q.ordinary
  let first := generalWindowRows src t w
  let dispute := classDispute t w
  let limit := (mostRecentAction q.special).map (California.Statute.plusDays 90)
  let both (a b : HazardFee) :=
    let eligible := sameSiteLiability a b q.special
    let now := w.approval.stamp ≥ 20260706 && eligible && specialFeeDays q.special w.approval
    [clause (eligible && limit.isSome) False (Effect.deadline (limit.getD w.approval)),
     clause (eligible && limit.isNone) False (.review "Verify final agency or judicial action on the alternative fee."),
     clause now dispute (.instruction "CDTFA may grant a §43451 refund or credit notwithstanding §43452(a)."),
     clause now dispute (.cents (ExciseSecurity.full q.special.overpaid)),
     clause (w.approval.stamp < 20260706 && pairedFeeBeforeSB166 q.special &&
       (q.special.overpaidFee == .hsc25205x2) == (a == .hsc25205x2)) False
       (.review "For this earlier action check pre-SB 166 §43452(e),(f), including HSC §25205.25(b), and legacySameSiteAmount.")]
  let overpayment := if q.customerFee == .hsc25205x25b then q.customer
                     else {q.customer with channel := .other}
  ⟨src,first.rows ++ [
    [clause dispute False (.instruction "CDTFA cannot accept, consider or approve this classification-based tax refund claim."),
     clause w.hazardousClassificationGrounds False (.instruction "Appeal the hazardous or extremely hazardous classification to the director.")],
    both .hsc25205x2 .hsc25205x25c, both .hsc25205x25c .hsc25205x2,
    (consumerRows src overpayment).flatten]⟩
def hazardExample : HazardRefund :=
  ⟨{ordinaryWindow with approval := ⟨2026,12,31⟩},
    ⟨.hsc25205x2,.hsc25205x25c,⟨360,100,40⟩,false,true,true,true,
     some ⟨2026,6,12⟩,some ⟨2026,10,2⟩⟩,.other,ledgerExample.customer⟩
theorem same_site_final_action :
    let q := hazardExample.special
    specialFeeDays q ⟨2026,12,31⟩ ∧ specialFeeDays q ⟨2027,1,1⟩ = false ∧
    sameSiteLiability .hsc25205x2 .hsc25205x25c {q with sameSite := false} = false :=
  by decide +kernel
theorem july_2026_hazard_fee_change :
    let q := {hazardExample.special with alternativeFee := .hsc25205x25b, judgmentFinalOnOther := none}
    legacySameSiteAmount q ⟨2026,7,5⟩ = some 500 ∧
    legacySameSiteAmount q ⟨2026,7,6⟩ = none ∧
    sameSiteLiability .hsc25205x2 .hsc25205x25c q = false := by decide +kernel
end TaxLaw.StateProcedureLaw
