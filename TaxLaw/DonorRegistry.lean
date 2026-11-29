import TaxLaw.PublicTaxData
namespace TaxLaw.DataSharing
open SourceReading Procedure Merchants Lean
/-- No personal data, only the statutory categories. -/
inductive DonorField where
  | name | address | dateOfBirth | lastFour | fullIdentifier
  deriving DecidableEq,Repr,ToJson
def permittedDonorFields : List DonorField := [.name,.address,.dateOfBirth,.lastFour]
def boxesDue (year : Nat) (resident : Bool) := year ≥ 2025 && resident
def annualTransfer (year sentYear : Nat) (resident bothConsents : Bool) :=
  boxesDue year resident && bothConsents && sentYear ≥ 2026
def permittedFor (consent : Bool) := if consent then permittedDonorFields else []
theorem protected_each (b : Bool) : DonorField.fullIdentifier ∉ permittedFor b := by
  cases b <;> simp [permittedFor,permittedDonorFields]
theorem no_transfer_in_first_year (r c : Bool) : annualTransfer 2025 2025 r c=false := by simp [annualTransfer]
structure Election where
  residentReturn2025 : Bool
  applicableExchangeDay : Date
  taxpayerConsentedInWritingToEnrollmentAndSharing : Bool
  jointFilerConsentedAlso : Option Bool
  recipientReceived : Option Date
  agreementAndProceduresAndSeparateConsentsVerified : Bool
  deriving Repr,ToJson,FromJson
structure Checkbox where
  mustOffer : Bool
  taxpayerTransferCategories : List DonorField
  otherPartyTransferCategories : Option (List DonorField)
  addConsentingPersonsBy : Option Date
  deriving Repr,DecidableEq,ToJson
def categories (x : Election) (consented : Bool) :=
 permittedFor (annualTransfer 2025 x.applicableExchangeDay.year x.residentReturn2025 consented)
def bothNames (x : Election) : Checkbox :=
 let a := categories x x.taxpayerConsentedInWritingToEnrollmentAndSharing
 let b := x.jointFilerConsentedAlso.map (categories x)
 ⟨boxesDue 2025 x.residentReturn2025,a,b,
   if a.isEmpty && (b.getD []).isEmpty then none else x.recipientReceived.map (Examination.add 30)⟩
theorem no_joint_presumption (x : Election) :
   (bothNames {x with jointFilerConsentedAlso := some false}).otherPartyTransferCategories = some [] := by
   simp [bothNames,categories,permittedFor,annualTransfer]
def annualList : Article "CA:19572.5" := ⟨onFacts bothNames⟩
def returns (x : Election) : Except String Checkbox := do
 let t := bothNames x
 if !x.agreementAndProceduresAndSeparateConsentsVerified || !x.applicableExchangeDay.valid ||
   x.applicableExchangeDay.year < 2025 ||
   x.recipientReceived.any (fun d => !d.valid || d.stamp < x.applicableExchangeDay.stamp || t.addConsentingPersonsBy.isNone) then
    throw "Use only consent flags for 2025 returns. Confirm annual transmission and receipt date without sending any records."
 return t
def joint (later spouse : Bool) : Election :=
 ⟨true,if later then ⟨2026,4,2⟩ else ⟨2025,12,31⟩,true,some spouse,
   if later then some ⟨2026,4,6⟩ else none,true⟩
end TaxLaw.DataSharing
