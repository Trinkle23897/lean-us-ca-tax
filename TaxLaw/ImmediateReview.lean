import TaxLaw.ExceptionalNotices
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Rapid where
  actionOrStateNotice : Date
  writtenReasonsFurnished : Option Date
  administrativeRequest : Date
  administrativeNotice : Option Date
  extraDaysRequestedInWritingCA : Nat
  verifiedBasesApprovalRequestAndCompletionOrInaction : Bool
  deriving Repr,ToJson,FromJson
def earlyAction (longstop : Date) (actual : Option Date) := before longstop (actual.getD longstop)
structure Recourse where
  statementDue : Date
  byActualPlusThirty : Option Date
  byPrescribedPlusThirty : Date
  administrativeConservativeCutoff : Date
  judicialUSOrAppealCAOpens : Date
  nominalNextEnd : Date
  caAlsoProtests : Bool
  filingAloneStaysCollection : Bool
  deriving Repr,DecidableEq,ToJson
def urgentDates (us : Bool) (x : Rapid) : Recourse :=
  let first := days 5 x.actionOrStateNotice
  let r := x.writtenReasonsFurnished.map (days 30)
  let d := days 30 first
  let last := days (if us then 16 else 91+x.extraDaysRequestedInWritingCA) x.administrativeRequest
  let when := earlyAction last x.administrativeNotice
  ⟨first,r,d,earlyAction d r,when,days (if us then 90 else 60) when,!us,false⟩
theorem earlier_not_later (limit sent : Date) :
    (earlyAction limit (some sent)).stamp ≤ limit.stamp ∧
    (earlyAction limit (some sent)).stamp ≤ sent.stamp := by
  simp only [earlyAction,Option.getD_some,before]; split <;> omega
theorem no_stay (x : Rapid) : (urgentDates false x).filingAloneStaysCollection = false ∧
    (urgentDates false x).caAlsoProtests = true := ⟨rfl,rfl⟩
def expeditedUS : Article "US:7429" := ⟨direct Rapid.verifiedBasesApprovalRequestAndCompletionOrInaction (urgentDates true)⟩
def expeditedCA : Article "CA:19084" := ⟨direct Rapid.verifiedBasesApprovalRequestAndCompletionOrInaction (urgentDates false)⟩
def reviewed : Article "CA:19085" :=
  ⟨direct (fun allowedAction : Bool => allowedAction)
    (fun _ => "Appeal under §19046 procedure and Article 3, subject to successor authority.")⟩
structure Pair where
  federal : Rapid
  state : Rapid
  deriving Repr,ToJson,FromJson
structure AccessAfter where
  federal : Recourse
  state : Recourse
  deriving Repr,DecidableEq,ToJson
def quick (us : Bool) (x : Rapid) : Except String Recourse := do
  let d := x.actionOrStateNotice
  let filed := x.administrativeRequest
  let result := urgentDates us x
  if !x.verifiedBasesApprovalRequestAndCompletionOrInaction || !d.valid || d.year<2025 ||
    !filed.valid || filed.stamp<d.stamp || filed.stamp>result.administrativeConservativeCutoff.stamp ||
    (us && x.extraDaysRequestedInWritingCA != 0) ||
    x.writtenReasonsFurnished.any (fun t => !t.valid || t.stamp<d.stamp) ||
    x.administrativeNotice.any (fun t => !t.valid || t.stamp<filed.stamp) then
      throw "Untimely or unresolved, or inconsistent dates. Nominal dates only."
  return result
def immediate (x : Pair) : Except String AccessAfter := do
  return ⟨← quick true x.federal,← quick false x.state⟩
def rapid (act : Bool) : Pair :=
  let y : Rapid := ⟨⟨2026,5,8⟩,some ⟨2026,5,13⟩,⟨2026,6,10⟩,
                      if act then some ⟨2026,6,16⟩ else none,0,true⟩
  ⟨y,y⟩
end TaxLaw.Disputes
