import TaxLaw.PublicDelinquencies
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive IdentificationItem where
  | name | ssn | taxNumber | lastAddress | address | businessCode | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive RestrictedUse where
  | licensing494 | contract10295 | publicDenial | publicRenewalRefusal
  | publicSuspension | publicTemporaryLicense | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure LicensingRelease where
  appearsOn19195 : Bool
  appearsOn7063 : Bool
  listedOnlyAsPrincipalOfficer : Bool
  recipientIsStateAgency : Bool
  recipientIsLicensingEntity494 : Bool
  requested : List IdentificationItem
  purpose : RestrictedUse
  obtainedUnderThisSection : Bool
  usedOrDisclosedByRecipientOrCurrentOrFormerPersonnel : Bool
  deriving Repr, ToJson, FromJson
def sameStatutoryUse (licensing : Bool) (u : RestrictedUse) :=
  if licensing then u == .licensing494 else u == .contract10295
def licensingReleaseAllowed (income licensing : Bool) (q : LicensingRelease) :=
  let eligible := if income then q.appearsOn19195 && !q.listedOnlyAsPrincipalOfficer else q.appearsOn7063
  let office := if licensing then q.recipientIsLicensingEntity494 else q.recipientIsStateAgency
  let identification := q.requested.all [IdentificationItem.name,.ssn,.taxNumber,.lastAddress].contains
  eligible && office && identification && sameStatutoryUse licensing q.purpose
def laterUseAllowed (licensing : Bool) (u : RestrictedUse) :=
  sameStatutoryUse licensing u ||
    (licensing && [RestrictedUse.publicDenial,.publicRenewalRefusal,.publicSuspension,.publicTemporaryLicense].contains u)
def licensingReleaseRows (src : String) (income licensing : Bool) (q : LicensingRelease) : Plan Effect :=
  let approved := licensingReleaseAllowed income licensing q
  let later := q.obtainedUnderThisSection && q.usedOrDisclosedByRecipientOrCurrentOrFormerPersonnel
  let use := laterUseAllowed licensing q.purpose
  let main := [
    directRow approved "The taxing agency may disclose identifying information for this statutory purpose." ++
      directRow (!approved && !q.obtainedUnderThisSection) "This section does not authorize the proposed initial transfer.",
    directRow (later && use) "This use by the recipient or current or former officer, employee or agent is permitted." ++
      directRow (later && !use) "This disclosure or use by the recipient or its current or former personnel is prohibited."]
  ⟨src,main ++ if licensing then
    [directRow true "Use the state governmental licensing entity definition and licensing actions of BPC 494.5."] else []⟩
def licensingReleaseExample (income licensing : Bool) : LicensingRelease :=
  ⟨income,!income,false,true,licensing,[.name,.taxNumber,.lastAddress],
    if licensing then .licensing494 else .contract10295,false,false⟩
theorem statutory_use_and_officer_exclusion :
    let q := licensingReleaseExample true true
    licensingReleaseAllowed true true q ∧ !licensingReleaseAllowed false true q ∧
    !licensingReleaseAllowed true true {q with listedOnlyAsPrincipalOfficer := true} ∧
    !licensingReleaseAllowed true true {q with purpose := .publicSuspension} ∧
    laterUseAllowed true .publicSuspension ∧ !laterUseAllowed false .publicSuspension ∧
    !licensingReleaseAllowed true true {q with requested := [.businessCode]} := by decide +kernel
end TaxLaw.StateProcedureLaw
