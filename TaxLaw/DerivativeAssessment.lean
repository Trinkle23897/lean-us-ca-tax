import TaxLaw.ImputedDues
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
def before (a b : Date) := if a.stamp<b.stamp then a else b
inductive Successor where
  | initial
  | next (previousExpired : Date)
  | fiduciary (incurred collectionExpires : Date)
  deriving Repr,ToJson,FromJson
def originalPeriod (root : Date) : Successor → Date
  | .initial => months root 12
  | .next prior => before (months root 36) (months prior 12)
  | .fiduciary incurred expires => Remedy.laterDate (months incurred 12) expires
theorem unextended_bound (transferor predecessor : Date) :
   (originalPeriod transferor (.next predecessor)).stamp ≤ (months transferor 36).stamp := by
  simp only [originalPeriod,before]; split <;> omega
def executionApplies (us : Bool) : Successor → Bool
  | .initial => us
  | .next _ => true
  | .fiduciary _ _ => false
structure Successive where
  kind : Successor
  rootExpiration : Date
  qualifyingSuitBeganBeforeExpiration : Bool
  returnOfExecution : Option Date
  validWrittenAgreementEnd : Option Date
  effectiveNonoverlappingSuspensionDays : Nat
  deriving Repr,ToJson,FromJson
def latest (us : Bool) (s : Successive) : Option Date :=
  let original := originalPeriod s.rootExpiration s.kind
  let t := if s.qualifyingSuitBeganBeforeExpiration && executionApplies us s.kind
    then s.returnOfExecution.map (months · 12) else some original
  t.map (fun d => days s.effectiveNonoverlappingSuspensionDays (extend d s.validWrittenAgreementEnd))
def thirdPartyUS : Article "US:6901" := ⟨onFacts (latest true)⟩
def thirdPartyCA : Article "CA:19074" := ⟨onFacts (latest false)⟩
def subsequent : Article "CA:19071" :=
  ⟨direct (fun q : Bool × Date × Nat => q.1)
    (fun (_secondaryLiabilityOutsideTransferee,original,suspendedDaysAfterNotice) =>
      days suspendedDaysAfterNotice original)⟩
def enforcement : Article "CA:19072" :=
  ⟨direct (fun secondarilyLiable : Bool => secondarilyLiable)
     (fun _ => "Same collection extent as from taxpayer.")⟩
def transfereeInterest : Article "CA:19073" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_transfereeLawOrEquityLiable,_fiduciaryLiable) => "Shown tax or deficiency. Same regime subject to §19074.")⟩
def proofOnUS : Article "US:6902" :=
  ⟨direct (fun transferIssueTaxCourt : Bool => transferIssueTaxCourt)
     (fun _ => "Secretary bears burden on transferee liability, original tax excluded.")⟩
def assumes : Article "US:6903" :=
  ⟨onFacts (fun q : Bool × Bool => q.1 && !q.2)⟩
def restraining : Article "US:6904" :=
  ⟨direct (fun thirdPartySuit : Bool => thirdPartySuit) (fun _ => "See §7421(b).")⟩
structure Estate where
  qualifyingApplicationReceivedAfterFiling : Date
  liabilityNotice : Option Date
  noticedTaxPaid : Option Date
def executorRelease (s : Estate) :=
  let d := months s.qualifyingApplicationReceivedAfterFiling 9
  if s.liabilityNotice.any (fun k => k.stamp<d.stamp) then s.noticedTaxPaid else some d
def executor : Article "US:6905" := ⟨onFacts executorRelease⟩
theorem without_notice (s : Estate) (h : s.liabilityNotice = none) :
  executorRelease s = some (months s.qualifyingApplicationReceivedAfterFiling 9) := by
  simp [executorRelease,h]
def inversionTime : Article "CA:19061" :=
  ⟨direct (fun q : Bool × Date => q.1) (fun (_involuntaryConversionDeficiency,specifiedTime) => specifiedTime)⟩
def specialPartnership (taxDue filed : Date) (missingNameOrAddress : Bool) (furnished : Option Date) :=
  let d := months (Remedy.laterDate taxDue filed) 60
  if missingNameOrAddress then furnished.map (fun k => Remedy.laterDate d (months k 12)) else some d
def registeredPartners : Article "CA:19063" :=
  ⟨onFacts (fun q : Date × Date × Bool × Option Date =>
    specialPartnership q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
def subpoena : Article "CA:19064" :=
  ⟨onFacts (fun q : Date × Option Date × Date =>
     let start := q.2.1.getD (months q.1 6)
     let endDay := q.2.2
     if start.stamp≤endDay.stamp then some (start,endDay) else none)⟩
def extendedForeign : Article "CA:19066.5" :=
  ⟨onFacts (fun q : Date × Option Date => q.2.map (fun t => Remedy.laterDate q.1 (months t 48)))⟩
end TaxLaw.Disputes
