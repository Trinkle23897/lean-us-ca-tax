import TaxLaw.PreparerFiling
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
def records : Article "US:6001" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_liableOrCollection,_otherwiseSpecifiedByNoticeOrRegulation) =>
      "Keep records, provide returns and statements as prescribed.")⟩
structure MissingReturn where
  failsToFileWhenRequired : Bool
  falseOrFraudulent : Bool
  consentsAndDisclosesNecessaryInformation : Bool
  signsPreparedReturn : Bool
def substitution (q : MissingReturn) :=
  let may := q.failsToFileWhenRequired && q.consentsAndDisclosesNecessaryInformation
  (may,may && q.signsPreparedReturn,q.failsToFileWhenRequired || q.falseOrFraudulent)
def returnsByOfficer : Article "US:6020" := ⟨onFacts substitution⟩
def ownerUnknown : Article "US:6021" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1 && !q.2.2)
    (fun (_taxableArticle,_localOwnerPossessionCareOrControl,_requiredListTransmitted) =>
      "Secretary enters premises and makes required list.")⟩
def eSignature : Article "US:6061" :=
  ⟨direct (fun adoptedB1B : Bool => adoptedB1B) (fun _ => "Treat as signed or subscribed for all purposes.")⟩
def corpSigner : Article "US:6062" := ⟨onFacts (fun q : Bool × Bool × Bool =>
  let (return6012b3,signedByFiduciary,signedBySpecifiedOrAuthorizedOfficer) := q
  if return6012b3 then signedByFiduciary else signedBySpecifiedOrAuthorizedOfficer)⟩
def partnershipSigner : Article "US:6063" :=
  ⟨onFacts (fun partnersWhoSigned : Nat => partnersWhoSigned≥1)⟩
def nameSigned : Article "US:6064" :=
  ⟨direct (fun signedName : Bool => signedName) (fun _ => "Prima facie evidence of signing.")⟩
def declares : Article "US:6065" :=
  ⟨direct (fun excepted : Bool => !excepted) (fun _ => "Written declaration made under penalties of perjury.")⟩
def declaresCA : Article "CA:18621" := ⟨declares.rule⟩
def whereFiled : Article "US:6091" :=
 ⟨direct (fun individualWithoutException : Bool => individualWithoutException)
  (fun _ => "Legal residence or principal business district or its service center as designated.")⟩
def period : Article "US:6101" :=
  ⟨direct (fun otherwiseSet : Bool => !otherwiseSet) (fun _ => "Secretary may prescribe period or as-of date.")⟩
def deadline (year : Nat) (w2w3OrNonemployee electronicSubpartB : Bool) : Option Date :=
  if w2w3OrNonemployee then some ⟨year+1,1,31⟩
  else if electronicSubpartB then some ⟨year+1,3,31⟩ else none
def yearEndReports : Article "US:6071" :=
  ⟨onFacts (fun q : Nat × Bool × Bool => deadline q.1 q.2.1 q.2.2)⟩
theorem nec_first (year : Nat) (electronic : Bool) :
    deadline year true electronic = some ⟨year+1,1,31⟩ := rfl
def identifying : Article "US:6109" :=
  ⟨direct (fun r : Bool => r) (fun _required => "Include prescribed identifying number.")⟩
structure StateNumber where
  prescribedByFTB : Bool
  sellerFinancing6109h : Bool
  nra18624d : Bool
  eligibleAndIssued : Bool
def ssnOrITIN (q : StateNumber) :=
  q.prescribedByFTB && !q.sellerFinancing6109h && (!q.nra18624d || q.eligibleAndIssued)
def localNumber : Article "CA:18624" := ⟨onFacts ssnOrITIN⟩
inductive Parts where
  | asIs | dropCents | nearestDollar
def shown (how : Parts) (cents : List Nat) : Nat :=
  let n := cents.sum
  match how with
  | .asIs => n
  | .dropCents => 100*(n/100)
  | .nearestDollar => 100*((n+50)/100)
def fractions : Article "US:6102" := ⟨onFacts (fun q : Parts × List Nat => shown q.1 q.2)⟩
def fractionsCA : Article "CA:18623" := ⟨fractions.rule⟩
theorem rounding_once (a b : Nat) :
    shown .nearestDollar [a,b] = shown .nearestDollar [a+b] := by simp [shown]
end TaxLaw.ReturnsData
