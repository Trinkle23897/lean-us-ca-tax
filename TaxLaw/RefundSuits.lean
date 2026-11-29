import TaxLaw.AssessmentPeriod
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
inductive TaxCourt where
  | noTimelyPetition | sameSubject | finalOverpayment | aboveFinal | collectedAfterExpiry
  | partnershipItems | collectedDuringProhibition | pendingAppealAuthorized
  deriving Repr,ToJson,FromJson,DecidableEq
def taxCourtBar (k : TaxCourt) := k == .sameSubject
def noDuplicate : Article "US:6512" := ⟨onFacts taxCourtBar⟩
structure RefundSuit where
  taxPaidAndValidPriorClaimSameGrounds : Bool
  statutoryDue : Date
  taxPaid : Date
  claim : Date
  decision : Option Date
  caNotice : Option Date
  caAdministrativeAppealFinal : Option Date
  firstUSNoticeRegisteredCertifiedOrFiledWaiver : Option Date
  validWrittenExtensionUS : Option Date
  reconsideredUS : Option Date
  taxCourt : TaxCourt
  bankruptcy120Applicable : Bool
  brought : Date
  deriving Repr,ToJson,FromJson
def waitEnds (q : RefundSuit) :=
  if q.bankruptcy120Applicable then California.Statute.plusDays 120 q.claim else months q.claim 6
def federalSuitEnd (q : RefundSuit) :=
  q.firstUSNoticeRegisteredCertifiedOrFiledWaiver.map (fun d => withConsent (months d 24) q.validWrittenExtensionUS)
def caSuitEnd (q : RefundSuit) :=
  let base := laterDate (months q.statutoryDue 48) (months q.taxPaid 12)
  [q.caNotice,q.caAdministrativeAppealFinal].foldl (fun k d =>
       withConsent k (d.map (California.Statute.plusDays 90))) base
theorem no_restart (q : RefundSuit) (d : Date) :
    federalSuitEnd {q with reconsideredUS := some d} = federalSuitEnd q := rfl
structure SuitResult where
  mayStartOnFacts : Bool
  waitingThroughUnlessEarlyAgencyAction : Date
  latestNominal : Option Date
  party : String
  taxCourtSameTaxBar : Bool
  deriving Repr,ToJson,DecidableEq
def suit (us : Bool) (q : RefundSuit) : SuitResult :=
  let timed := (waitEnds q).stamp < q.brought.stamp
  let decision := (if us then q.decision else q.caNotice).any (fun d => d.stamp ≤ q.brought.stamp)
  let first := q.taxPaidAndValidPriorClaimSameGrounds && (timed || decision)
  let k := if us then federalSuitEnd q else
     if q.caNotice.isNone then none else some (caSuitEnd q)
  let bar := us && taxCourtBar q.taxCourt
  ⟨first && !bar && !k.any (fun d => q.brought.stamp > d.stamp),waitEnds q,k,
    if us then "United States" else "Franchise Tax Board",bar⟩
def civilClaims : Article "US:6532" := ⟨onFacts (suit true)⟩
def recovery : Article "US:7422" := ⟨onFacts (suit true)⟩
theorem prior_claim (us : Bool) (q : RefundSuit) (h : !q.taxPaidAndValidPriorClaimSameGrounds) :
    (suit us q).mayStartOnFacts = false := by simp at h; simp [suit,h]
structure BothSuits where
  federal : SuitResult
  california : SuitResult
  deriving Repr,ToJson,DecidableEq
def compareSuits (q : RefundSuit) : Except String BothSuits := do
  let notices := q.decision.toList ++ q.firstUSNoticeRegisteredCertifiedOrFiledWaiver.toList ++
      q.caNotice.toList ++ q.caAdministrativeAppealFinal.toList ++ q.reconsideredUS.toList
  if !(q.validWrittenExtensionUS.toList ++ [q.statutoryDue,q.taxPaid,q.claim,q.brought] ++ notices).all (·.valid) ||
      !notices.all (fun d => q.claim.stamp ≤ d.stamp && d.stamp ≤ q.brought.stamp) ||
      q.taxPaid.stamp > q.claim.stamp || q.claim.stamp > q.brought.stamp ||
      q.caAdministrativeAppealFinal.any (fun f => !q.caNotice.any (fun n => n.stamp ≤ f.stamp)) ||
      (q.validWrittenExtensionUS.isSome && q.firstUSNoticeRegisteredCertifiedOrFiledWaiver.isNone) ||
      q.brought == waitEnds q then
    throw "Check actual denial, payment, same claim grounds, notice method, waiver, anniversary and any petition or appeal."
  return ⟨suit true q,suit false q⟩
def sue (review extend : Bool) : RefundSuit :=
  let denial : Date := ⟨2027,2,23⟩
  ⟨true,date25,date25,⟨2026,12,8⟩,some denial,some denial,none,some denial,
    if extend then some ⟨2030,2,28⟩ else none,if review then some ⟨2028,12,19⟩ else none,
    .noTimelyPetition,false,⟨2029,3,15⟩⟩
end TaxLaw.Remedy
