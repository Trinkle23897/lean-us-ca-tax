import TaxLaw.RegulatedTradeLicenses
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive BeveragePermit where
  | manufacturer | winegrower | wineBlender | distilledSpiritsManufacturersAgent
  | rectifier | wholesaler | importer | customsBroker | wineDirectShipper | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive InterstateCarrier where
  | railCompany | steamshipCompany | otherCommonCarrier | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive BeverageType where
  | beer | wine | distilledSpirits | otherAlcohol
  deriving Repr, DecidableEq, ToJson, FromJson
structure AlcoholRegistration where
  issuedUnderBusinessProfessionsDivision9 : Bool
  credential : BeveragePermit
  alcoholicBeveragesIntoState : Bool
  carrier : InterstateCarrier
  manufacturerOfShipment : Bool
  producerOfShipment : Bool
  beverage : BeverageType
  businessAndProfessionsAuthority : String
  permitIssuedUnder : Option String
  boardRevokedPermit : Bool
  deriving Repr, ToJson, FromJson
def taxpayerByIssue (q : AlcoholRegistration) :=
  q.issuedUnderBusinessProfessionsDivision9 && q.credential != .other
def registerShipment (src : String) (q : AlcoholRegistration) :=
  q.alcoholicBeveragesIntoState &&
    (match src with
     | "32109" => q.carrier == .otherCommonCarrier
     | "32110" => (q.manufacturerOfShipment || q.producerOfShipment) &&
         (q.beverage == .beer || q.beverage == .wine) && q.businessAndProfessionsAuthority == "23661.5"
     | "32111" => q.manufacturerOfShipment && q.beverage == .distilledSpirits &&
         q.businessAndProfessionsAuthority == "23661"
     | _ => false)
def transportPermitValid (src : String) (q : AlcoholRegistration) :=
  q.permitIssuedUnder == some src && !q.boardRevokedPermit
def alcoholRegistrationRows (src : String) (q : AlcoholRegistration) : Plan Effect :=
  let registered := taxpayerByIssue q
  let permit := if src == "32109" then "interstate alcoholic beverage transporter's permit"
     else "manufacturer's interstate alcoholic beverage transporter's permit"
  ⟨src,[if src == "32101" then
    [clause registered False (.instruction "Issuance registers the holder as a taxpayer under this part."),
     clause (registered && q.credential != .wineDirectShipper) False
       (.instruction "The Department of Alcoholic Beverage Control must give the board a copy of the license."),
     clause (registered && q.credential == .wineDirectShipper) False
       (.review "Confirm any duty to send the board a copy of the wine direct shipper permit. The copy provision refers to licenses.")]
    else [clause (registerShipment src q) False
          (.instruction ("Before commencing transport, register with the board and apply to it for the " ++ permit ++ ".")),
          clause (transportPermitValid src q) False (.instruction "Permit remains valid until revoked by the board.")]]⟩
def alcoholRegistrationExample (src : String) : AlcoholRegistration :=
  ⟨src == "32101",.wineBlender,true,if src == "32109" then .otherCommonCarrier else .none,
    src == "32111",src == "32110",if src == "32111" then .distilledSpirits else .wine,
    if src == "32111" then "23661" else "23661.5",if src == "32101" then none else some src,false⟩
theorem alcoholic_beverage_permit_limits :
    let q := alcoholRegistrationExample "32110"
    registerShipment "32110" q ∧ !registerShipment "32111" q ∧
    !registerShipment "32109" {q with carrier := .railCompany} ∧
    !transportPermitValid "32110" {q with boardRevokedPermit := true} ∧
    taxpayerByIssue {alcoholRegistrationExample "32101" with credential := .wineDirectShipper} := by decide +kernel
end TaxLaw.StateProcedureLaw
