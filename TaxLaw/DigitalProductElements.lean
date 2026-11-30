import TaxLaw.ManufacturedHomeValues
import TaxLaw.BuyerLocation

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

/-- One work, channel and separately priced modification. Split bundles. -/
inductive ElectronicWork where
  | ordinary
  | representsValue (securedDistributedLedgerOrTreasuryEquivalent : Bool)
  | fixedSequenceOfSounds | sequentialMovingImages | ordinaryBook
  | cloud (hostsUserSoftware noUserInfrastructureManagement : Bool)
  | game (interactiveForEntertainment inputProducesScreenFeedback : Bool)
  | digitalArtworkFromHardwareAndSoftware
  deriving Repr, ToJson, FromJson
inductive SoftwareRoute where
  | storageDevice | electronicUsable | vendorOrThirdPartyServer (paidAccess : Bool)
  | writtenProcedures | requiredManual | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure SoftwareFacts where
  on : Date
  work : ElectronicWork
  route : SoftwareRoute
  programmableElectronicProcessorWithMemory : Bool
  automaticDataEquipment : Bool
  codedTaskInstructions : Bool
  completeProgramOrSubdivision : Bool
  tapeControlledManufacturingMachine : Bool
  generalOrRepeatedOrCombinedPrewritten : Bool
  individualSpecialOrder : Bool
  basicOperational995_2 : Bool
  workLeaseOrTransferForPrice : Bool
  total : Nat
  separatelyStatedSpecialModification : Nat
  deriving Repr, ToJson, FromJson
def classifiedWork (p : SoftwareFacts) : Shops.Content :=
  let remote := p.route == .vendorOrThirdPartyServer true
  let online := remote || p.route == .electronicUsable
  match p.work with
  | .representsValue true => .digitalAsset
  | .cloud true true => if remote then .ownSoftwareCloudInfrastructure else .software
  | .fixedSequenceOfSounds => if online then .electronicAudio else .software
  | .sequentialMovingImages => if online then .electronicAudiovisual else .software
  | .ordinaryBook => if online then .electronicBook else .software
  | .game true true => if online then .electronicVideoGame else .software
  | .digitalArtworkFromHardwareAndSoftware => if online then .electronicArt else .software
  | _ => .software
def softwareInstructions (p : SoftwareFacts) :=
  p.codedTaskInstructions && (p.programmableElectronicProcessorWithMemory || p.automaticDataEquipment)
def softwareProduct (p : SoftwareFacts) : Shops.Product :=
  ⟨classifiedWork p,softwareInstructions p && p.generalOrRepeatedOrCombinedPrewritten,
   p.individualSpecialOrder,p.basicOperational995_2,
   ⟨p.route == .storageDevice,p.route == .electronicUsable,p.route == .vendorOrThirdPartyServer true⟩,
   p.workLeaseOrTransferForPrice,p.total,p.separatelyStatedSpecialModification⟩
def customProgramAmount (newer : Bool) (p : SoftwareFacts) : Option Nat := do
  guard (p.on.valid && 19820922 ≤ p.on.stamp && newer == decide (p.on.year ≥ 2027) &&
    p.separatelyStatedSpecialModification ≤ p.total)
  let form := p.route == .storageDevice || p.route == .writtenProcedures || p.route == .requiredManual
  let program := if newer then softwareInstructions p else
    p.completeProgramOrSubdivision && !p.tapeControlledManufacturingMachine
  let item := {softwareProduct p with
    content := .software,prewrittenForGeneralOrRepeatedSaleIncludingCombination := p.generalOrRepeatedOrCombinedPrewritten}
  return if form && program && p.workLeaseOrTransferForPrice then Shops.custom item else 0
def customProgramRows (src : String) (later : Bool) (p : SoftwareFacts) : Plan RegionalEffect :=
  let amount := customProgramAmount later p
  let row := fun b => regionalRow (amount.isSome && b)
  let custom := p.individualSpecialOrder && !p.generalOrRepeatedOrCombinedPrewritten
  let excluded := regionalRow amount.isSome "Amount outside sale and purchase for special-order work, transfer, lease or required manuals." ++
    regionalAmount amount.isSome (amount.getD 0) ++ seek amount.isNone "Verify edition, transfer and separately stated charges."
  let definitions := row true "Definitions for this section."
  let single := row custom "Prepared to customer's special order." ++
    row (p.separatelyStatedSpecialModification > 0) "Separately charged special-order modification."
  let prewritten := row p.generalOrRepeatedOrCombinedPrewritten
    "General or repeated sale or lease. Limit exclusion to special modifications even for an originally custom or in-house program."
  if later then ⟨src,[excluded,definitions,
    row p.basicOperational995_2 "Basic operational program excluded from relief.",
    row p.programmableElectronicProcessorWithMemory "Computer.",
    row (softwareInstructions p) "Computer software.",single,prewritten,startsOn true ⟨2027,1,1⟩]⟩
  else ⟨src,[excluded,definitions,row (p.route == .storageDevice) "Program embodied in storage media.",
    row p.tapeControlledManufacturingMachine "Excluded manufacturing equipment.",
    row p.completeProgramOrSubdivision "Computer program or subdivision.",single ++ prewritten]⟩
def softwareContentRows (src : String) (p : SoftwareFacts) : Plan RegionalEffect :=
  let item := softwareProduct p
  let active := GoodsLaw.inEdition true p.on
  let row := fun b => regionalRow (active && b)
  let named := fun k => row (item.content == k)
  let excluded := fun k => named k "Outside the digital product definition."
  let commencement := startsOn true ⟨2027,1,1⟩ ++ seek (!active) "Use applicable edition."
  if src == "6016.2" then ⟨src,[
    row (item.access.vendorOrThirdPartyServerPaidAccess && item.prewrittenForGeneralOrRepeatedSaleIncludingCombination)
      "Paid access on vendor or third-party server.",
    row item.access.carriedOnPhysicalStorage "Tangible material or device capable of storing digital product.",
    row (GoodsLaw.electronic item) "Obtained without tangible media with ability to use.",commencement]⟩
  else ⟨src,[
    row (Shops.digital item) "Digital product.",
    row (item.content != .software) "Statutory exclusion.",
    excluded .digitalAsset,excluded .electronicAudio,excluded .electronicAudiovisual,excluded .electronicBook,
    excluded .ownSoftwareCloudInfrastructure,excluded .electronicVideoGame,excluded .electronicArt,
    row true "Definitions for this section.",
    row p.programmableElectronicProcessorWithMemory "Section 6010.9 computer.",
    row (softwareInstructions p) "Section 6010.9 computer software.",
    row (softwareInstructions p && ((p.individualSpecialOrder && !p.generalOrRepeatedOrCombinedPrewritten) ||
      p.separatelyStatedSpecialModification > 0)) "Custom software component under §6010.9.",
    named .digitalAsset "Recorded representation of value.", named .electronicAudio "Fixed series of sounds.",
    named .electronicAudiovisual "Related images giving impression of motion with optional sound.",
    named .electronicBook "Ordinary book.",named .ownSoftwareCloudInfrastructure "Cloud service to run user's software without managing infrastructure.",
    named .electronicVideoGame "Interactive entertainment game with screen feedback.",named .electronicArt "Digital artwork.",
    row item.prewrittenForGeneralOrRepeatedSaleIncludingCombination "Prewritten, including combined programs or repeated offerings after custom or in-house development.",
    commencement]⟩
def softwareContract (later : Bool) : SoftwareFacts :=
  ⟨⟨if later then 2027 else 2026,1,15⟩,.ordinary,.storageDevice,true,false,true,true,false,true,true,false,true,300000,100000⟩
def serviceContract : SoftwareFacts :=
  {softwareContract true with route := .vendorOrThirdPartyServer true}
def accessContract (p : SoftwareFacts) : GoodsLaw.Access :=
  ⟨p.on,softwareProduct p,true,⟨⟨false,[]⟩,true,[]⟩,
   p.route == .storageDevice,true,false,true,false,false⟩
def licensedCode : GoodsLaw.Access := accessContract serviceContract
def deviceOrSoftwareRows (src : String) (useTest : Bool) (p : GoodsLaw.Access) : Plan RegionalEffect :=
  let applicable := GoodsLaw.inEdition true p.date
  let row := fun b => regionalRow (applicable && b)
  let day := startsOn true ⟨2027,1,1⟩ ++ seek (!applicable) "Verify 2027 operative date."
  if useTest then ⟨src,[
    row (GoodsLaw.afterExpansion .exercise p == some true) "Owner exercise, lessee possession or lessee exercise is use under this section." ++
      row p.actualSaleInRegularBusiness "Regular business sale excepted.",
    row (GoodsLaw.digitalExercise p) "Exercise over electronic or remotely accessed product.",day]⟩
  else ⟨src,[row (GoodsLaw.digitalSenses p) "Tangible personal property.",
    row (GoodsLaw.tangible p.physical.property) "Personal property perceptible to senses.",
    row (Shops.digital p.program && p.concernsProductOrItsAssociatedCopyrightOrPatent) "Digital product or associated patent or copyright.",day]⟩
theorem cloud_and_modified_software :
    customProgramAmount true (softwareContract true) = some 100000 ∧
    customProgramAmount true {softwareContract true with generalOrRepeatedOrCombinedPrewritten := false} = some 300000 ∧
    GoodsLaw.afterExpansion .product licensedCode = some true ∧
    GoodsLaw.afterExpansion .product (accessContract {serviceContract with work := .cloud true true}) = some false ∧
    GoodsLaw.afterExpansion .exercise {licensedCode with actualSaleInRegularBusiness := true} = some false := by decide +kernel
end TaxLaw.StateProcedureLaw
