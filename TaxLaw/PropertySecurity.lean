import TaxLaw.UnpaidCollateral
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
inductive Substitute where
  | deposit | acceptedBond | unacceptedBond
  deriving DecidableEq,Repr,ToJson,FromJson
structure OwnerRequest where
  lienAttachesAndOwnerRequests : Bool
  debtorIsOwner : Bool
  substitute : Substitute
  agencyValue : Nat
  furnished : Nat
  deriving DecidableEq,Repr,ToJson,FromJson
def mustDischarge (x : OwnerRequest) :=
  x.lienAttachesAndOwnerRequests && !x.debtorIsOwner &&
     x.substitute != .unacceptedBond && x.furnished == x.agencyValue
def ordinaryRelease (foundPaidOrUnenforceableOrAcceptedFullBond : Option Date) :=
  foundPaidOrUnenforceableOrAcceptedFullBond.map (days 30)
def reviewDays (us : Bool) := if us then 120 else 60
structure Discharged where
  issueDate : Date
  amountStillOwed : Nat
  attemptAfterDays : Option Nat
  newValuationOnTimelyReview : Option Nat
  deriving Repr,ToJson,FromJson
structure Resolution where
  venue : String
  nominalLastDay : Date
  filedHereInTime : Bool
  nominalActionDeadlineIfNone : Option Date
  applyOrCollect : Option Nat
  refundWithInterest : Option Nat
  excessBondOnReview : Option Nat
  deriving DecidableEq,Repr,ToJson
def pending (us : Bool) (x : Discharged) := x.attemptAfterDays.any (· ≤ reviewDays us)
def resolve (us : Bool) (q : OwnerRequest) (x : Discharged) : Resolution :=
  let appeal := pending us x
  let cash := q.substitute == .deposit
  let used := min q.furnished x.amountStillOwed
  let endDate := days (reviewDays us) x.issueDate
  let excess := x.newValuationOnTimelyReview.map (fun v => q.furnished-v)
  ⟨if us then "US district court" else "FTB independent departmental review",
    endDate,appeal,if appeal then none else some (days 60 endDate),
    if appeal then none else some used,if cash then (if appeal then excess else some (q.furnished-used)) else none,
    if !cash && appeal then excess else none⟩
def agencyReduction (initial amountRetainableAfterOtherSources revisedValue : Nat) :=
   initial - min amountRetainableAfterOtherSources revisedValue
def consequences (us : Bool) (q : OwnerRequest × Option Discharged) :=
  (mustDischarge q.1, if mustDischarge q.1 then q.2.map (resolve us q.1) else none)
def lienRelease : Article "US:6325" :=
  ⟨onFacts (fun q : Option Date × OwnerRequest × Option Discharged =>
    (ordinaryRelease q.1,consequences true q.2))⟩
def ownerAction : Article "US:7426" := ⟨onFacts (consequences true)⟩
def valuationReview : Article "CA:19226" := ⟨onFacts (consequences false)⟩
theorem debtor_excluded (q : OwnerRequest) (debtor : q.debtorIsOwner) :
    mustDischarge q = false := by simp [mustDischarge,debtor]
theorem divergent_period (x : Discharged) (n : Nat) (attempt : x.attemptAfterDays = some n)
    (lo : 60<n) (hi : n≤120) : pending true x = true ∧ pending false x = false := by
  simp [pending,attempt,reviewDays,hi,Nat.not_le.mpr lo]
theorem deposited_accounted (q : OwnerRequest) (cash : q.substitute = .deposit)
    (x : Discharged) (us : Bool) (after : pending us x = false) :
    ((resolve us q x).applyOrCollect.getD 0) + ((resolve us q x).refundWithInterest.getD 0) = q.furnished := by
  simp [resolve,cash,after]
  omega
structure ThirdParty where
  request : OwnerRequest
  issuedByBoth : Option Discharged
  noPriorAgencyReductionOrCalendarChangeAndFactsVerified : Bool
  deriving Repr,ToJson,FromJson
structure Remedies where
  dischargePropertyRequired : Bool
  us : Option Resolution
  ca : Option Resolution
  deriving DecidableEq,Repr,ToJson
def remedies (p : ThirdParty) : Except String Remedies := do
  if !p.noPriorAgencyReductionOrCalendarChangeAndFactsVerified then
    throw "Review other sources of satisfaction, holiday, venue and extension rules."
  let x := p.request
  if let some y := p.issuedByBoth then
    if !y.issueDate.valid2025 || !mustDischarge x ||
       (!pending true y && y.newValuationOnTimelyReview.isSome) then
      throw "Only a discharge issued here in 2025 and a valuation on timely review."
  return ⟨mustDischarge x, p.issuedByBoth.map (resolve true x), p.issuedByBoth.map (resolve false x)⟩
def attending (sub : Substitute) (debtor : Bool) (n : Nat) : ThirdParty :=
  let q : OwnerRequest := ⟨true,debtor,sub,26000,26000⟩
  let d : Discharged := ⟨⟨2025,1,2⟩,22500,some n,if n≤120 then some 20000 else none⟩
  ⟨q,if mustDischarge q then some d else none,true⟩
end TaxLaw.DueProcess
