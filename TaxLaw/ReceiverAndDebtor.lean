import TaxLaw.RelatedAssessmentLimits
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive InsolvencyForum where
  | unitedStates | state | territory | districtOfColumbia | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive InsolvencyProceeding where
  | receivership (court : InsolvencyForum)
  | title11Debtor | title11Estate | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure InsolvencyFile where
  kind : InsolvencyProceeding
  today : Date
  instituted : Date
  receiverAppointed : Option Date
  terminated : Option Date
  taxResJudicataInTitle11 : Bool
  deficiencyDeterminedByFTB : Bool
  alreadyAssessedLawfully : Bool
  deficiencyCents : Nat
  interestAdditionsCents : Nat
  allowedInCourtCents : Nat
  paidOnAllowedCents : Nat
  ftbNoticeAndDemand : Option Date
  sameDayDemandAfterTermination : Bool
  pendingBoardAppeal : Bool
  closures : Option (List Date)
  deriving Repr, ToJson, FromJson
def validInsolvencyFile (q : InsolvencyFile) :=
  q.today.valid && q.instituted.valid && q.instituted.stamp ≤ q.today.stamp &&
    q.terminated.all (fun d => d.valid && q.instituted.stamp ≤ d.stamp) &&
    q.receiverAppointed.all (fun d => d.valid && q.instituted.stamp ≤ d.stamp &&
      q.terminated.all (fun t => d.stamp ≤ t.stamp))
def inBankruptcy (q : InsolvencyFile) := q.kind == .title11Estate || q.kind == .title11Debtor
def inReceivership (q : InsolvencyFile) :=
  match q.kind with | .receivership _ => true | _ => false
def qualifiedReceiver (q : InsolvencyFile) :=
  inReceivership q && q.kind != .receivership .other &&
    q.receiverAppointed.any (fun d => d.stamp ≤ q.today.stamp)
def proceedingEnded (q : InsolvencyFile) := q.terminated.any (fun d => d.stamp ≤ q.today.stamp)
def acceleratesDeficiency (q : InsolvencyFile) :=
  validInsolvencyFile q && q.deficiencyDeterminedByFTB &&
   ((qualifiedReceiver q && !proceedingEnded q) || q.kind == .title11Estate ||
     (q.kind == .title11Debtor && q.taxResJudicataInTitle11))
def collectionAfterReceivership (q : InsolvencyFile) : Option Date := do
  guard (validInsolvencyFile q && inReceivership q && proceedingEnded q)
  let t ← q.terminated
  withClosures (Procedure.months t 72) q.closures
def demandAfterReceivership (q : InsolvencyFile) :=
  q.ftbNoticeAndDemand.any (fun d => d.valid && d.stamp ≤ q.today.stamp &&
    q.terminated.any (fun t => t.stamp < d.stamp || (d == t && q.sameDayDemandAfterTermination)))
def insolvencyDeficiencyRows (src : String) (q : InsolvencyFile) : Plan Effect :=
  let ready := acceleratesDeficiency q
  let receivership := qualifiedReceiver q && ready
  let debtor := q.kind == .title11Debtor
  let pending := validInsolvencyFile q && !proceedingEnded q
  let total := q.deficiencyCents + q.interestAdditionsCents
  let subject := inReceivership q || inBankruptcy q
  let claim := pending && subject && q.deficiencyDeterminedByFTB
  let expire := collectionAfterReceivership q
  let due := expire.isSome && demandAfterReceivership q
  let unpaid := q.allowedInCourtCents-q.paidOnAllowedCents
  let check := clause (!validInsolvencyFile q) False (Effect.review "Check forum, institution, appointment, termination and observation dates.")
  if src == "19088" then
    ⟨src,[
      [clause receivership q.alreadyAssessedLawfully (.instruction "On receiver appointment in a covered court FTB may immediately assess the determined deficiency, interest and additions."),
       clause receivership q.alreadyAssessedLawfully (.cents total),check],
      directRow (ready && inBankruptcy q) "Include interest, additional amounts and statutory additions to this determined deficiency.",
      directRow (ready && q.kind == .title11Estate) "Tax on the Title 11 estate qualifies.",
      [clause (validInsolvencyFile q && debtor && q.deficiencyDeterminedByFTB)
        (!q.taxResJudicataInTitle11) (.instruction "Tax on the debtor qualifies on res judicata under a Title 11 determination.")],
      [clause (ready && inBankruptcy q) q.alreadyAssessedLawfully (.instruction "FTB may immediately assess this previously unassessed deficiency."),
       clause (ready && inBankruptcy q) q.alreadyAssessedLawfully (.cents total)]]⟩
  else if src == "19090" then
    ⟨src,[
      [clause claim False (.instruction "FTB may submit the complete deficiency claim to the court where this case is pending for adjudication."),
       clause claim False (.cents total),
       clause (claim && q.pendingBoardAppeal) False (.instruction "Pendency of the board appeal does not bar adjudication in this court."),check],
      directRow (validInsolvencyFile q && inReceivership q && q.receiverAppointed.any (fun a => a.stamp ≤ q.today.stamp))
        "In receivership, filing a new board appeal after the receiver's appointment is barred."]⟩
  else
    ⟨src,[[clause due False (.instruction "On the post-termination notice and demand, pay the unpaid allowed claim."),
      clause due False (.cents unpaid),
      clause expire.isSome False (.deadline (expire.getD q.today)),
      clause (due && unpaid > 0 && expire.any (fun d => q.today.stamp ≤ d.stamp)) False
        (.instruction "The six-year delinquent-tax collection period after receivership remains open."),check]]⟩
def insolventTaxpayer : InsolvencyFile :=
  ⟨.receivership .state,⟨2026,2,17⟩,⟨2025,7,1⟩,some ⟨2025,7,3⟩,none,false,true,false,
    33000,4700,0,0,none,false,true,none⟩
def dischargedReceiver : InsolvencyFile :=
  {insolventTaxpayer with
    terminated := some ⟨2026,1,12⟩
    ftbNoticeAndDemand := some ⟨2026,1,19⟩
    allowedInCourtCents := 26000
    paidOnAllowedCents := 17000}
theorem estate_debtor_and_collection :
    acceleratesDeficiency {insolventTaxpayer with kind := .title11Estate} ∧
    ¬acceleratesDeficiency {insolventTaxpayer with kind := .title11Debtor} ∧
    acceleratesDeficiency {insolventTaxpayer with kind := .title11Debtor,taxResJudicataInTitle11 := true} ∧
    collectionAfterReceivership dischargedReceiver = some ⟨2032,1,12⟩ ∧
    claimAt (decidePlan (insolvencyDeficiencyRows "19091" dischargedReceiver)) 0 1 = some (.enacted (.cents 9000)) :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
