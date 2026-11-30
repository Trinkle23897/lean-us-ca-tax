import TaxLaw.PreferredExciseDebts

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure ReturnForLien where
  filed : Date
  received : Date
  receivingAgency : Agency
  delinquentOn : Date
  paymentDueWithExtensions : Date
  ftbEstablishedOnRecord : Option Date
  deriving Repr,ToJson,FromJson
inductive LienBasis where
  | disclosed (record : ReturnForLien)
  | jeopardy (underSection : String) (mailedOrIssued : Date) (receivedUnder38431 : Bool)
  | other
  deriving Repr,ToJson,FromJson
structure LienDebt where
  part : String
  basis : LienBasis
  assessmentFinal : Option Date
  dueUnder50123 : Option Date
  unpaidAtAttachment : ExciseSecurity.Amounts
  additionalFTBCents : Nat
  costsCents : Nat
  stay362 : Bool
  debtOfDebtorNotDischarged : Bool
  transferredOutOfEstateToDebtor : Bool
  revestedInDebtor : Bool
  deriving Repr,ToJson,FromJson
inductive LienEvent where
  | timely | delinquent | jeopardy | final | ordinary
  deriving DecidableEq
def validEvent (event : LienEvent) (day : Option Date) : Option (LienEvent × Date) := do
  let d ← day
  guard d.valid
  return (event,d)
-- §45451 says "the year following" the §45151 fee due date.
-- When receipt is later than that whole year it controls under either
-- a calendar-year or anniversary reading. Otherwise request review.
def wasteLateReceipt (r : ReturnForLien) : Option Date := do
  guard (r.paymentDueWithExtensions.valid && r.received.year > r.paymentDueWithExtensions.year+1)
  return r.received
def disclosedLien (src : String) (r : ReturnForLien) : Option (LienEvent × Date) := do
  guard (r.filed.valid && r.received.valid && r.filed.stamp ≤ r.received.stamp)
  if src == "19221" then
    let recorded ← r.ftbEstablishedOnRecord
    guard (r.receivingAgency == .franchiseBoard && r.paymentDueWithExtensions.valid &&
      recorded.valid && r.filed.stamp ≤ recorded.stamp)
    if r.filed.stamp ≤ r.paymentDueWithExtensions.stamp then
      let afterDue := California.Statute.plusDays 1 r.paymentDueWithExtensions
      return (.timely,Procedure.later recorded (some afterDue))
    return (.delinquent,recorded)
  let recipient := if src == "41124.1" then Agency.department else .board
  guard (r.receivingAgency == recipient && r.delinquentOn.valid)
  if r.received.stamp < r.delinquentOn.stamp then
    let day := if src == "45451" || src == "46421" then r.paymentDueWithExtensions
               else Merchants.starts (.disclosed r.received r.delinquentOn)
    validEvent .timely (some day)
  else if r.delinquentOn.stamp ≤ r.filed.stamp then
    validEvent .delinquent (if src == "45451" then wasteLateReceipt r else some r.received)
  else none
def eventForLien (src : String) (refs : List String) (q : LienDebt) : Option (LienEvent × Date) :=
  if src == "50123" then validEvent .ordinary q.dueUnder50123
  else match q.basis with
  | .disclosed r => disclosedLien src r
  | .jeopardy provision notice received =>
      if refs.contains provision then
        if src == "38532" && !received then none else validEvent .jeopardy (some notice)
      else validEvent .final q.assessmentFinal
  | .other => validEvent .final q.assessmentFinal
def ftbStayException (q : LienDebt) :=
  q.debtOfDebtorNotDischarged && (q.transferredOutOfEstateToDebtor || q.revestedInDebtor)
def stateLienStay (src : String) (q : LienDebt) :=
  q.stay362 && (src == "6757" || (src == "19221" && !ftbStayException q))
def lienBalance (src : String) (q : LienDebt) :=
  ExciseSecurity.full q.unpaidAtAttachment + q.costsCents + (if src == "19221" then q.additionalFTBCents else 0)
def formationRows (src : String) (refs : List String) (q : LienDebt) : Plan Effect :=
  let covered := src != "19221" || ["10","11"].contains q.part
  let event := eventForLien src refs q
  let day := (event.map Prod.snd).getD ⟨0,0,0⟩
  let amount := lienBalance src q
  let arose := covered && event.isSome && amount > 0
  let blocked := stateLienStay src q
  let first := [
    clause arose blocked (Effect.instruction "Unpaid at the prescribed time. Perfected and enforceable state lien subject to Government Code §7150 ff."),
    clause arose blocked (.cents amount),
    clause (covered && amount > 0 && event.isNone) False
       (.review (if src == "45451" then "Verify receipt and the later date in the year following the §45151 fee due date."
                 else "Verify the filing, receipt, due date, record or assessment dates and authority.")),
    clause (arose && q.stay362 && src != "19221" && src != "6757") False
       (.review "Verify independent effect of the federal bankruptcy stay before enforcement.") ]
  let applies (m : LienEvent) := covered && event.any (fun e => e.1 == m)
  let dateRow (m : LienEvent) := [clause (applies m) False (Effect.deadline day)]
  let dated := [first,directRow (covered && event.isSome) "Use the following statutory due and payable date for lien purposes.",
     dateRow .timely,dateRow .delinquent] ++
     (if src == "40158" || src == "41124.1" then [] else [dateRow .jeopardy]) ++ [dateRow .final]
  let stay := [clause (arose && blocked) False (Effect.instruction "No effective attachment during the §362 stay."),
    clause (arose && q.stay362 && !blocked) False
      (.instruction "Nondischargeable debt and property or proceeds transferred to or revested in the debtor.")]
  ⟨src,if src == "50123" then [first ++ dateRow .ordinary]
       else if src == "19221" || src == "6757" then dated ++ [stay] else dated⟩
def ftbDueReturn : ReturnForLien :=
  ⟨⟨2025,4,15⟩,⟨2025,4,15⟩,.franchiseBoard,⟨2025,4,16⟩,⟨2025,4,15⟩,some ⟨2025,4,15⟩⟩
def stayedProperty : LienDebt :=
  ⟨"10",.disclosed ftbDueReturn,none,none,⟨300,40,11⟩,15,10,true,true,false,true⟩
theorem bankruptcy_and_timing :
    disclosedLien "19221" ftbDueReturn = some (.timely,⟨2025,4,16⟩) ∧
    stateLienStay "19221" stayedProperty = false ∧ stateLienStay "6757" stayedProperty ∧
    stateLienStay "19221" {stayedProperty with debtOfDebtorNotDischarged := false} ∧
    lienBalance "19221" stayedProperty = 376 := by decide +kernel

inductive DraftKind where
  | certified | treasurer | cashier | otherGuaranteed | moneyOrder | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure UnpaidDraft where
  liabilityPart : String
  receivedForLiability : Bool
  kind : DraftKind
  dulyPaid : Bool
  faceCents : Nat
  deriving Repr,ToJson,FromJson
def lienOnDrawee (x : UnpaidDraft) :=
  ["10","10.2","11"].contains x.liabilityPart && x.receivedForLiability &&
    x.kind != .other && !x.dulyPaid && x.faceCents > 0
def draftLienRows (src : String) (x : UnpaidDraft) : Plan Effect :=
  let name := if x.kind == .moneyOrder then "money order issuer" else "drawee financial institution"
  ⟨src,[[clause (lienOnDrawee x) False (.instruction ("Perfected, enforceable lien on all assets of the " ++ name ++
       " subject to Government Code §7150 ff. Preserve recovery from the original debtor.")),
     clause (lienOnDrawee x) False (.cents x.faceCents)]]⟩
theorem guaranteed_draft_limit :
    lienOnDrawee ⟨"10.2",true,.otherGuaranteed,false,5100⟩ ∧
    lienOnDrawee ⟨"10.2",true,.other,false,5100⟩ = false := by decide +kernel
end TaxLaw.StateProcedureLaw
