import TaxLaw.FuelEnforcement
import TaxLaw.FuelSupplierLicensing
import TaxLaw.DatedCaliforniaFuelRates

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

structure FuelCertificate where
  certificateUnder : String
  givenForPurchase : Bool
  knewIntendedUseAtPurchase : Bool
  intendedQualifyingUse : Bool
  farmFarming : Bool
  exemptBusUse : Bool
  personalGain : Bool
  purposeEvadingTaxToRequiredPayee : Bool
  willfullyEvadesOrAttempts : Bool
  greatestConsecutive12MonthLiabilityCents : Nat
  otherwiseDueCents : Nat
  deriving Repr, ToJson, FromJson
def certificateAuthority : String → String
  | "7405" => "Part 2 Chapter 3" | "60106.3" => "60106" | _ => "60503"
def knowinglyWrongFuelUse (src : String) (x : FuelCertificate) :=
  x.certificateUnder == certificateAuthority src && x.givenForPurchase && x.knewIntendedUseAtPurchase &&
    !(if src == "60503.2" then x.farmFarming || x.exemptBusUse else x.intendedQualifyingUse)
def fuelCardResult (src : String) (x : FuelCertificate) :=
  ExciseReimbursement.misconduct (knowinglyWrongFuelUse src x)
    x.personalGain x.purposeEvadingTaxToRequiredPayee x.otherwiseDueCents
def cardFelony (src : String) (x : FuelCertificate) :=
  src != "7405" && (fuelCardResult src x).1 &&
    FuelSale.felony x.willfullyEvadesOrAttempts (x.greatestConsecutive12MonthLiabilityCents/100)
def falseFuelRows (src : String) (x : FuelCertificate) : Plan FuelEffect :=
  let card := fuelCardResult src x
  let crime := if src == "7405" then "Misdemeanor subject to section 8405."
    else if cardFelony src x then "Felony under section 60707." else "Misdemeanor under section 60706."
  ⟨src,[fuelTerm card.1 crime,
    fuelTerm (knowinglyWrongFuelUse src x) "The giver owes otherwise applicable tax, including an officer or employee acting for a corporation." ++
    [clause (knowinglyWrongFuelUse src x) False (.microDollars (card.2.1*10000)),
     clause (card.2.2 > 0) False (.instruction "Per certificate issued for personal gain or evasion, the penalty is at least $1,000 and at least 25% of the tax."),
     clause (card.2.2 > 0) False (.microDollars (card.2.2*2500))]]⟩
def falseFuelExample (src : String) : FuelCertificate :=
  ⟨certificateAuthority src,true,true,false,false,false,false,true,true,2500000,400001⟩
theorem fuel_card_cutoffs :
    let q := falseFuelExample "60503.2"
    cardFelony "60503.2" q ∧ !cardFelony "60503.2" {q with greatestConsecutive12MonthLiabilityCents := 2499999} ∧
    fuelCardResult "60503.2" {q with exemptBusUse := true} = (false,0,0) ∧
    fuelCardResult "60503.2" {q with purposeEvadingTaxToRequiredPayee := false} = (false,400001,0) ∧
    fuelCardResult "60503.2" {q with otherwiseDueCents := 10} = (true,10,400000) := by decide +kernel

structure DyedHighwayUse where
  requiredToDye : Bool
  epaDyeConformity : Bool
  irsDyeConformity : Bool
  irsMarkingConformity : Bool
  operatedOrMaintainedOnCAPublicHighway : Bool
  dyedDieselInSupplyTank : Bool
  federalUseLawful : Bool
  registeredAs : List FuelAuthority
  deriving Repr, ToJson, FromJson
def permittedDyedUse (x : DyedHighwayUse) :=
  x.federalUseLawful && [FuelAuthority.qualifiedHighway,.exemptBus,.government].any x.registeredAs.contains
def dyedUseRows (src : String) (x : DyedHighwayUse) : Plan Effect :=
  let tank := x.operatedOrMaintainedOnCAPublicHighway && x.dyedDieselInSupplyTank
  ⟨src,[directRow x.requiredToDye "Meet EPA and IRS dye type, dosage, timing and other requirements." ++
      directRow (x.requiredToDye && x.epaDyeConformity && x.irsDyeConformity) "The dyeing requirement is satisfied.",
    directRow (!x.irsMarkingConformity) "Marking must meet IRS requirements.",
    directRow (tank && !permittedDyedUse x) "Operating or maintaining this vehicle on a California public highway is prohibited." ++
      directRow (tank && permittedDyedUse x) "Federal legality and qualifying state registration except this use from the prohibition."]⟩
def dyeHighwayExample : DyedHighwayUse := ⟨true,true,true,true,true,true,true,[.government]⟩
theorem interstate_registration_alone :
    permittedDyedUse dyeHighwayExample ∧ !permittedDyedUse {dyeHighwayExample with registeredAs := [.interstate]} ∧
    !permittedDyedUse {dyeHighwayExample with federalUseLawful := false} := by decide +kernel

def dyeNoticeRows (src : String) (x : FuelSale.NoticeFacts) : Plan Effect :=
  ⟨src,[directRow true "DYED DIESEL FUEL, NONTAXABLE USE ONLY, PENALTY FOR TAXABLE USE" ++
    directRow (FuelSale.missingNotice x) "A required notice is missing or incomplete under sections 60102 and 60103.",
    directRow x.terminalAtItsRack "Give the notice to the rack recipient.",
    directRow (x.sellerOutsideBulk && !(x.retailPumpToUser && x.pumpPosted)) "Give the notice to the buyer on the accompanying papers by sale.",
    directRow x.retailPumpToUser "Post the notice on each retail pump selling for buyer use."]⟩
def dyeGround : FuelSale.FuelAct → Nat
  | .saleOrHold .. | .knowingSaleOrHoldAfterAlteration .. => 1
  | .useOrHold .. => 2 | .alterationOrAttempt .. => 3 | .notice .. => 4
def dyeViolationRows (src : String) (q : FuelSale.Marked) : Plan Effect :=
  let result := FuelSale.perAct q
  let penalty := result.ca > 0
  let ground := fun (n : Nat) => directRow (penalty && dyeGround q.act == n)
  let amount := fun (dollars : Nat) (label : String) =>
    directRow penalty label ++ [clause penalty False (.cents (100*dollars))]
  ⟨src,[
    directRow penalty "Assess a dyed diesel penalty for this violation.",
    ground 1 "Sale or holding for sale with actual or constructive knowledge of taxable use.",
    ground 2 "Use or holding for use with actual or constructive knowledge of dye for other than nontaxable use.",
    ground 3 "Knowing alteration or attempt.",
    ground 4 "Failure to provide or post notice presumptively establishes knowledge of taxable use.",
    amount result.ca "Penalty before applying the multiple-penalty rule.",
    amount (10*q.gallons) "Volume-based amount.",
    amount (1000*(1+q.earlierCAIncludingRelated)) "Include the present, related-person and predecessor penalties.",
    directRow result.jointlyCA "Participating officer, employee or agent is jointly and severally liable with the penalized entity."]⟩
def noticeViolationExample : FuelSale.NoticeFacts := ⟨false,true,true,false,true,true,true⟩
theorem pump_violation_and_penalty :
    FuelSale.missingNotice noticeViolationExample ∧
    (FuelSale.perAct FuelSale.unposted).presumesKnowledgeCA ∧
    (FuelSale.perAct FuelSale.unposted).ca = 1600 ∧
    (FuelSale.perAct (FuelSale.employee false)).ca = 2000 := by decide +kernel
end TaxLaw.StateProcedureLaw
