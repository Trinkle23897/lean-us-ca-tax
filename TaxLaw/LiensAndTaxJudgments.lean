import TaxLaw.SecurityInPlaceOfLien
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CreationOfLiensQuestion where
  | ca19221 (facts : LienDebt)
  | ca30322 (facts : LienDebt)
  | ca32363 (facts : LienDebt)
  | ca38532 (facts : LienDebt)
  | ca40158 (facts : LienDebt)
  | ca41124x1 (facts : LienDebt)
  | ca43413 (facts : LienDebt)
  | ca45451 (facts : LienDebt)
  | ca46421 (facts : LienDebt)
  | ca50123 (facts : LienDebt)
  | ca55141 (facts : LienDebt)
  | ca60445 (facts : LienDebt)
  | ca7872 (facts : LienDebt)
  | ca8996 (facts : LienDebt)
  | ca6757 (facts : LienDebt)
  deriving Repr, ToJson, FromJson

def creationOfLiensPlan : CreationOfLiensQuestion → Plan Effect
  | .ca19221 x => formationRows "19221" ["19081", "19082"] x
  | .ca30322 x => formationRows "30322" ["30241"] x
  | .ca32363 x => formationRows "32363" ["32311"] x
  | .ca38532 x => formationRows "38532" ["38431"] x
  | .ca40158 x => formationRows "40158" [] x
  | .ca41124x1 x => formationRows "41124.1" [] x
  | .ca43413 x => formationRows "43413" ["43350"] x
  | .ca45451 x => formationRows "45451" ["45351"] x
  | .ca46421 x => formationRows "46421" ["46301"] x
  | .ca50123 x => formationRows "50123" [] x
  | .ca55141 x => formationRows "55141" ["55101"] x
  | .ca60445 x => formationRows "60445" ["60330"] x
  | .ca7872 x => formationRows "7872" ["7698"] x
  | .ca8996 x => formationRows "8996" ["8826"] x
  | .ca6757 x => formationRows "6757" ["6536"] x

abbrev creationOfLiensRule := readPlan creationOfLiensPlan
theorem creationOfLiens_cases (key : String) (x : CreationOfLiensQuestion) (v : Judgments Effect) :
    resolve (creationOfLiensRule key) x = some v ↔ permits (creationOfLiensRule key) x v :=
  prescribed_effect _ _ _

inductive DishonoredTaxDraftQuestion where
  | ca19222 (facts : UnpaidDraft)
  deriving Repr, ToJson, FromJson

def dishonoredTaxDraftPlan : DishonoredTaxDraftQuestion → Plan Effect
  | .ca19222 x => draftLienRows "19222" x

abbrev dishonoredTaxDraftRule := readPlan dishonoredTaxDraftPlan
theorem dishonoredTaxDraft_cases (key : String) (x : DishonoredTaxDraftQuestion) (v : Judgments Effect) :
    resolve (dishonoredTaxDraftRule key) x = some v ↔ permits (dishonoredTaxDraftRule key) x v :=
  prescribed_effect _ _ _

inductive AlternateLienSecurityQuestion where
  | ca32364 (facts : LienSubordination)
  | ca38525 (facts : LienSubordination)
  | ca43414 (facts : LienSubordination)
  | ca45452 (facts : LienSubordination)
  | ca46422 (facts : LienSubordination)
  | ca50124 (facts : LienSubordination)
  | ca55142 (facts : LienSubordination)
  | ca6740 (facts : LienSubordination)
  deriving Repr, ToJson, FromJson

def alternateLienSecurityPlan : AlternateLienSecurityQuestion → Plan Effect
  | .ca32364 x => lienSubordinationRows "32364" x
  | .ca38525 x => lienSubordinationRows "38525" x
  | .ca43414 x => lienSubordinationRows "43414" x
  | .ca45452 x => lienSubordinationRows "45452" x
  | .ca46422 x => lienSubordinationRows "46422" x
  | .ca50124 x => lienSubordinationRows "50124" x
  | .ca55142 x => lienSubordinationRows "55142" x
  | .ca6740 x => lienSubordinationRows "6740" x

abbrev alternateLienSecurityRule := readPlan alternateLienSecurityPlan
theorem alternateLienSecurity_cases (key : String) (x : AlternateLienSecurityQuestion) (v : Judgments Effect) :
    resolve (alternateLienSecurityRule key) x = some v ↔ permits (alternateLienSecurityRule key) x v :=
  prescribed_effect _ _ _

inductive MistakenLienProcedureQuestion where
  | ca30459x5 (facts : MistakenFiling)
  | ca32475 (facts : MistakenFiling)
  | ca40215 (facts : MistakenFiling)
  | ca41175 (facts : MistakenFiling)
  | ca43526 (facts : MistakenFiling)
  | ca45871 (facts : MistakenFiling)
  | ca46626 (facts : MistakenFiling)
  | ca50156x15 (facts : MistakenFiling)
  | ca55336 (facts : MistakenFiling)
  | ca60633x2 (facts : MistakenFiling)
  | ca9275 (facts : MistakenFiling)
  | ca7097 (facts : MistakenFiling)
  deriving Repr, ToJson, FromJson

def mistakenLienProcedurePlan : MistakenLienProcedureQuestion → Plan Effect
  | .ca30459x5 x => correctiveRows "30459.5" (some "30241") x
  | .ca32475 x => correctiveRows "32475" (some "32311") x
  | .ca40215 x => correctiveRows "40215" none x
  | .ca41175 x => correctiveRows "41175" none x
  | .ca43526 x => correctiveRows "43526" (some "43350") x
  | .ca45871 x => correctiveRows "45871" (some "45351") x
  | .ca46626 x => correctiveRows "46626" (some "46301") x
  | .ca50156x15 x => correctiveRows "50156.15" (some "50120.1") x
  | .ca55336 x => correctiveRows "55336" (some "55101") x
  | .ca60633x2 x => correctiveRows "60633.2" (some "60330") x
  | .ca9275 x => correctiveRows "9275" (some "8826") x
  | .ca7097 x => correctiveRows "7097" (some "6536") x

abbrev mistakenLienProcedureRule := readPlan mistakenLienProcedurePlan
theorem mistakenLienProcedure_cases (key : String) (x : MistakenLienProcedureQuestion) (v : Judgments Effect) :
    resolve (mistakenLienProcedureRule key) x = some v ↔ permits (mistakenLienProcedureRule key) x v :=
  prescribed_effect _ _ _

inductive FuelLienPriorityQuestion where
  | ca60441 (facts : VehicleCollection)
  | ca60442 (facts : VehicleCollection)
  | ca60443 (facts : VehicleCollection)
  | ca60444 (facts : VehicleCollection)
  | ca8991 (facts : VehicleCollection)
  | ca8992 (facts : VehicleCollection)
  | ca8993 (facts : VehicleCollection)
  | ca8994 (facts : VehicleCollection)
  | ca8995 (facts : VehicleCollection)
  deriving Repr, ToJson, FromJson

def fuelLienPriorityPlan : FuelLienPriorityQuestion → Plan Effect
  | .ca60441 x => motorLienRows "60441" x
  | .ca60442 x => motorLienRows "60442" x
  | .ca60443 x => motorLienRows "60443" x
  | .ca60444 x => motorLienRows "60444" x
  | .ca8991 x => motorLienRows "8991" x
  | .ca8992 x => motorLienRows "8992" x
  | .ca8993 x => motorLienRows "8993" x
  | .ca8994 x => motorLienRows "8994" x
  | .ca8995 x => motorLienRows "8995" x

abbrev fuelLienPriorityRule := readPlan fuelLienPriorityPlan
theorem fuelLienPriority_cases (key : String) (x : FuelLienPriorityQuestion) (v : Judgments Effect) :
    resolve (fuelLienPriorityRule key) x = some v ↔ permits (fuelLienPriorityRule key) x v :=
  prescribed_effect _ _ _

inductive RailLienPriorityQuestion where
  | ca11491 (facts : RailProperty)
  | ca11492 (facts : RailProperty)
  | ca11493 (facts : RailProperty)
  | ca11494 (facts : RailProperty)
  deriving Repr, ToJson, FromJson

def railLienPriorityPlan : RailLienPriorityQuestion → Plan Effect
  | .ca11491 x => railroadPropertyRows "11491" x
  | .ca11492 x => railroadPropertyRows "11492" x
  | .ca11493 x => railroadPropertyRows "11493" x
  | .ca11494 x => railroadPropertyRows "11494" x

abbrev railLienPriorityRule := readPlan railLienPriorityPlan
theorem railLienPriority_cases (key : String) (x : RailLienPriorityQuestion) (v : Judgments Effect) :
    resolve (railLienPriorityRule key) x = some v ↔ permits (railLienPriorityRule key) x v :=
  prescribed_effect _ _ _

inductive GrantorTrustTaxLienQuestion where
  | ca19223 (facts : GrantorLien)
  | ca19224 (facts : GrantorLien)
  deriving Repr, ToJson, FromJson

def grantorTrustTaxLienPlan : GrantorTrustTaxLienQuestion → Plan Effect
  | .ca19223 x => grantorLienRows "19223" x
  | .ca19224 x => grantorLienRows "19224" x

abbrev grantorTrustTaxLienRule := readPlan grantorTrustTaxLienPlan
theorem grantorTrustTaxLien_cases (key : String) (x : GrantorTrustTaxLienQuestion) (v : Judgments Effect) :
    resolve (grantorTrustTaxLienRule key) x = some v ↔ permits (grantorTrustTaxLienRule key) x v :=
  prescribed_effect _ _ _

inductive CourtTaxCertificateQuestion where
  | ca19201 (facts : DebtCertificate)
  | ca19202 (facts : DebtCertificate)
  | ca32361 (facts : DebtCertificate)
  | ca38521 (facts : DebtCertificate)
  | ca38522 (facts : DebtCertificate)
  | ca6736 (facts : DebtCertificate)
  | ca6737 (facts : DebtCertificate)
  deriving Repr, ToJson, FromJson

def courtTaxCertificatePlan : CourtTaxCertificateQuestion → Plan Effect
  | .ca19201 x => taxJudgmentRows "19201" x
  | .ca19202 x => taxJudgmentRows "19202" x
  | .ca32361 x => taxJudgmentRows "32361" x
  | .ca38521 x => taxJudgmentRows "38521" x
  | .ca38522 x => taxJudgmentRows "38522" x
  | .ca6736 x => taxJudgmentRows "6736" x
  | .ca6737 x => taxJudgmentRows "6737" x

abbrev courtTaxCertificateRule := readPlan courtTaxCertificatePlan
theorem courtTaxCertificate_cases (key : String) (x : CourtTaxCertificateQuestion) (v : Judgments Effect) :
    resolve (courtTaxCertificateRule key) x = some v ↔ permits (courtTaxCertificateRule key) x v :=
  prescribed_effect _ _ _

inductive CountyTaxJudgmentQuestion where
  | ca11495 (facts : CountyJudgment)
  | ca19203 (facts : CountyJudgment)
  | ca19204 (facts : CountyJudgment)
  | ca19205 (facts : CountyJudgment)
  | ca32362 (facts : CountyJudgment)
  | ca38523 (facts : CountyJudgment)
  | ca38524 (facts : CountyJudgment)
  | ca6738 (facts : CountyJudgment)
  | ca6739 (facts : CountyJudgment)
  deriving Repr, ToJson, FromJson

def countyTaxJudgmentPlan : CountyTaxJudgmentQuestion → Plan Effect
  | .ca11495 x => realPropertyRows "11495" x
  | .ca19203 x => realPropertyRows "19203" x
  | .ca19204 x => realPropertyRows "19204" x
  | .ca19205 x => realPropertyRows "19205" x
  | .ca32362 x => realPropertyRows "32362" x
  | .ca38523 x => realPropertyRows "38523" x
  | .ca38524 x => realPropertyRows "38524" x
  | .ca6738 x => realPropertyRows "6738" x
  | .ca6739 x => realPropertyRows "6739" x

abbrev countyTaxJudgmentRule := readPlan countyTaxJudgmentPlan
theorem countyTaxJudgment_cases (key : String) (x : CountyTaxJudgmentQuestion) (v : Judgments Effect) :
    resolve (countyTaxJudgmentRule key) x = some v ↔ permits (countyTaxJudgmentRule key) x v :=
  prescribed_effect _ _ _

inductive PropertyReleasePowersQuestion where
  | ca11496 (facts : FranchiseDischarge)
  | ca19206 (facts : FranchiseDischarge)
  | ca19207 (facts : FranchiseDischarge)
  | ca19208 (facts : FranchiseDischarge)
  | ca19209 (facts : FranchiseDischarge)
  deriving Repr, ToJson, FromJson

def propertyReleasePowersPlan : PropertyReleasePowersQuestion → Plan Effect
  | .ca11496 x => agencySecurityRows "11496" x
  | .ca19206 x => agencySecurityRows "19206" x
  | .ca19207 x => agencySecurityRows "19207" x
  | .ca19208 x => agencySecurityRows "19208" x
  | .ca19209 x => agencySecurityRows "19209" x

abbrev propertyReleasePowersRule := readPlan propertyReleasePowersPlan
theorem propertyReleasePowers_cases (key : String) (x : PropertyReleasePowersQuestion) (v : Judgments Effect) :
    resolve (propertyReleasePowersRule key) x = some v ↔ permits (propertyReleasePowersRule key) x v :=
  prescribed_effect _ _ _

inductive CollateralReviewQuestion where
  | ca19226 (facts : OwnerSecurityReview)
  deriving Repr, ToJson, FromJson

def collateralReviewPlan : CollateralReviewQuestion → Plan Effect
  | .ca19226 x => compulsoryDischargeRows "19226" x

abbrev collateralReviewRule := readPlan collateralReviewPlan
theorem collateralReview_cases (key : String) (x : CollateralReviewQuestion) (v : Judgments Effect) :
    resolve (collateralReviewRule key) x = some v ↔ permits (collateralReviewRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
