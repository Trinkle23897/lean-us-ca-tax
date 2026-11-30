import TaxLaw.PeriodOfContractRelief
namespace TaxLaw.CompanyGroupLaw
open Lean
open CompanyLife (Cure ready secured reinstated effectiveRevival)
open California (Date)

inductive ApplicationBy where
    | taxpayer | stockholder | creditor | officer | survivingTrusteesOrDirectors (joined total : Nat)
    | interestedOther | stranger
    deriving Repr,ToJson,FromJson

def authorizedApplicant : ApplicationBy → Bool
    | .survivingTrusteesOrDirectors n k => n≤k && k<2*n
    | .stranger => false
    | _ => true

def nameTest (foreignTaxpayer llc : Bool) :=
  if foreignTaxpayer then (if llc then "17708.05" else "2106(b)")
  else if llc then "17701.08(b)" else "201(b)"

structure Restoration where
   petition : Cure
   who : ApplicationBy
   suspension23301or23301_5 : Bool
   fromDay : Date
   foreignQualified : Bool
   llc : Bool
   additionalPrepaymentIfRequiredMet : Bool
   deriving Repr,ToJson,FromJson

def initialPetition (x : Restoration) :=
    x.suspension23301or23301_5 && authorizedApplicant x.who && x.additionalPrepaymentIfRequiredMet

def endorsementFacts (x : Restoration) :=
  x.fromDay.valid && x.petition.certificate.all (fun d => d.valid && x.fromDay.stamp≤d.stamp)

structure RestorationEffect where
   corporationsCodeNameRule : String
   mayAmendToAssumedName : Bool
   qualifyingPetition : Bool
   mustIssueOnSecurity : Bool
   effective : Option Date
   reportIdentityDateAndRecordableProof : Bool
   restoredAsIfNeverSuspended : Bool
   preservesAccruedRightsSubjectToContractRelief : Bool
   deriving Repr,DecidableEq,ToJson

def actionOnCertificate (x : Restoration) : Option RestorationEffect :=
   if !endorsementFacts x then none else
   let granted := initialPetition x && ready x.petition
   let d := if initialPetition x then effectiveRevival x.fromDay x.petition else none
   let restore := d.isSome && x.petition.ftbRestoredAsError
   some ⟨nameTest x.foreignQualified x.llc,x.foreignQualified,granted,
        granted && x.petition.securityOrAssumptionAccepted,d,d.isSome,restore,d.isSome && !restore⟩

def nameAndPayment (x : Restoration) :=
   initialPetition x ∧ x.petition.writtenByAuthorizedInterestedPerson ∧ x.petition.sosNameEndorsed ∧
    (x.petition.securityOrAssumptionAccepted ∨ (x.petition.allReturnsFiled ∧ x.petition.allLiabilitiesPaid))

def retroactiveIfError (x : Restoration) : Option Date :=
    x.petition.certificate.map (fun d => if x.petition.ftbRestoredAsError then x.fromDay else d)

theorem retroactive_on_error (x : Restoration) :
    (if initialPetition x then effectiveRevival x.fromDay x.petition else none)=
     if initialPetition x && ready x.petition then retroactiveIfError x else none := by
    cases a : initialPetition x <;> cases r : ready x.petition <;>
      cases d : x.petition.certificate <;>
      simp [effectiveRevival,reinstated,r,d,retroactiveIfError] <;> grind

theorem issuance_reinstates (x : Restoration) (v : RestorationEffect) :
   actionOnCertificate x=some v ↔ endorsementFacts x ∧
    v.corporationsCodeNameRule=nameTest x.foreignQualified x.llc ∧
    v.mayAmendToAssumedName=x.foreignQualified ∧
    (v.qualifyingPetition ↔ nameAndPayment x) ∧
    (v.mustIssueOnSecurity ↔ v.qualifyingPetition ∧ x.petition.securityOrAssumptionAccepted) ∧
    v.effective=(if v.qualifyingPetition then retroactiveIfError x else none) ∧
    v.reportIdentityDateAndRecordableProof=v.effective.isSome ∧
    (v.restoredAsIfNeverSuspended ↔ v.effective.isSome ∧ x.petition.ftbRestoredAsError) ∧
    (v.preservesAccruedRightsSubjectToContractRelief ↔ v.effective.isSome ∧ ¬v.restoredAsIfNeverSuspended) := by
   have n : (initialPetition x && ready x.petition) ↔ nameAndPayment x := by
      simp [nameAndPayment,ready,secured];grind
   rcases v with ⟨s,f,g,a,d,h,r,p⟩
   simp only [actionOnCertificate,retroactive_on_error,←n]
   generalize (initialPetition x && ready x.petition) = approved
   cases approved <;> simp <;> grind

def priorForfeiture (errorByFTB : Bool) : Restoration :=
    ⟨⟨true,false,false,true,true,some ⟨2025,10,1⟩,errorByFTB⟩,.creditor,true,
        ⟨2025,9,18⟩,true,false,true⟩
end TaxLaw.CompanyGroupLaw
