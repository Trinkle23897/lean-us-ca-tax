import TaxLaw.MedicalRetailRelief
import TaxLaw.MilkCollectionAndKits

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
inductive PumpAccessory where
  | shield | tubing | valve | protector | specificBottle | storageBag | usefulUsuallyInKit
  | generalBottle | travelAccessory | cleaning | nursingBraOrShell | cream | otherCollectionSupply
  deriving Repr, ToJson, FromJson, DecidableEq
def accessoryRestricted : PumpAccessory → Bool
  | .generalBottle | .travelAccessory | .cleaning | .nursingBraOrShell | .cream => true
  | _ => false
structure NursingKit where
  hasElectricOrManualPumpDesignedAndMarketedForExpression : Bool
  collectionOrStorageSupplyCount : Nat
  usefulOtherItemCount : Nat
  otherPrice : Nat
  total : Nat
  prepackagedByPumpManufacturerOrDistributor : Bool
  deriving Repr, ToJson, FromJson
def kitContents (p : NursingKit) : Products.Nursing :=
  .kit p.hasElectricOrManualPumpDesignedAndMarketedForExpression
      (p.collectionOrStorageSupplyCount+p.usefulOtherItemCount > 0) p.otherPrice p.total
def kitEligible (k : NursingKit) :=
  consistentPrice (kitContents k) && (k.usefulOtherItemCount > 0 || k.otherPrice == 0) &&
    !(nursingLimit (kitContents k))
inductive FeedingItem where
  | breastPad
  | pump (electricOrManual designedForExpression marketedForExpression : Bool)
  | powerSupply (packagedAndSoldWithQualifyingPumpToPowerIt : Bool)
  | supply (kind : PumpAccessory) (designedOrMarketedToCollectAndStore : Bool) (soldIn : Option NursingKit)
  | kit (facts : NursingKit)
  deriving Repr, ToJson, FromJson
def itemKit : FeedingItem → Option NursingKit
  | .supply _ _ k => k | .kit k => some k | _ => none
def prepackagedPumpKit (item : FeedingItem) :=
  (itemKit item).any fun k => k.prepackagedByPumpManufacturerOrDistributor && kitEligible k
def nursingCategory (item : FeedingItem) : Option Products.Nursing :=
  match item with
  | .breastPad => some .breastPad
  | .pump true true true | .powerSupply true => some .statutoryPump
  | .supply kind suitable _ =>
    if accessoryRestricted kind then some (.accessoryOrNursingBra (suitable && prepackagedPumpKit item))
    else if suitable then some .designatedCollectionStorage else none
  | .kit k => if kitEligible k then some (kitContents k) else none
  | _ => none
def nursingRelief (day : Date) (item : FeedingItem) :=
  (nursingCategory item).bind (fun g => lactationAward ⟨day,g⟩) == some true
structure LactationProgram where
  purchased : Date
  item : FeedingItem
  report : Option ProgramReport
  deriving Repr, ToJson, FromJson
def nursingKitRows (src : String) (p : LactationProgram) : Plan RegionalEffect :=
  let item := p.item
  let accessory := match item with | .supply k _ _ => some k | _ => none
  let relaxed := prepackagedPumpKit item
  let kit := itemKit item
  let admitted := nursingRelief p.purchased item
  let covered := fun b => retailCriterion (admitted && b)
  let supply := fun k => covered (accessory == some k)
  let barred := fun k => regionalRow (!relaxed && accessory == some k) "Excluded as a collection or storage supply."
  let say := regionalRow true
  let r := p.report
  ⟨src,[retailExempt admitted ++ startsOn true ⟨2024,4,1⟩,
    covered ((item matches .pump ..) || (item matches .powerSupply _)),covered accessory.isSome,
    covered (item matches .kit _),covered (item matches .breastPad),
    say "Apply definitions below.",retailCriterion (item matches .pump true true true),retailCriterion (item matches .powerSupply true),
    covered accessory.isSome,supply .shield,supply .tubing,supply .valve,supply .protector,supply .specificBottle,
    supply .storageBag,supply .usefulUsuallyInKit,retailCriterion relaxed,
    barred .generalBottle,barred .travelAccessory,barred .cleaning,barred .nursingBraOrShell,barred .cream,
    retailCriterion (kit.any kitEligible) ++ seek (kit.isSome && !kit.any kitEligible)
      "Check kit components and price allocation. Assess individually exempt items separately.",
    retailCriterion (kit.any (·.collectionOrStorageSupplyCount > 0)),
    retailCriterion (kit.any fun k => k.usefulOtherItemCount > 0 && 10*k.otherPrice < k.total),
    say "Section 41 findings.",say "Legislative objectives.",say "Improve affordability and access.",
    say "Reduce family expense.",say "Tax parity with formula.",say "Support breastfeeding for the recommended duration.",
    say "LAO shall review effectiveness and may request data from CDTFA and other relevant state entities.",
    say "File Government Code §9795 report with Assembly Revenue and Taxation and Senate Governance and Finance." ++
      dueOn true ⟨2027,7,1⟩ ++ retailCriterion (r.bind lactationReport == some true),
    say "Recommend modification, extension or termination." ++ retailCriterion (r.any (·.recommendsModifyExtendOrExpire)),
    say "Assess targeted access for families in need." ++ retailCriterion (r.any (·.assessesMoreTargetedFamilyAccess)),
    say "Repeal date." ++ startsOn true ⟨2029,4,1⟩]⟩
def lactationCase (other : Nat) : NursingKit := ⟨true,1,1,other,10000,true⟩
theorem kit_and_accessory_limits :
    nursingRelief ⟨2024,4,1⟩ (.kit (lactationCase 999)) = true ∧
    nursingRelief ⟨2024,4,1⟩ (.kit (lactationCase 1000)) = false ∧
    nursingRelief ⟨2029,3,31⟩ (.supply .generalBottle true (some (lactationCase 999))) = true ∧
    nursingRelief ⟨2029,3,31⟩ (.supply .generalBottle true none) = false ∧
    nursingRelief ⟨2029,4,1⟩ .breastPad = false := by decide +kernel
end TaxLaw.StateProcedureLaw
