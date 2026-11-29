import TaxLaw.SoftwareCoverage
namespace TaxLaw.GoodsLaw
open Lean
structure Access where
  date : California.Date
  program : Shops.Product
  concernsProductOrItsAssociatedCopyrightOrPatent : Bool
  physical : EventList
  titlePossessionExchangeOrBarterOfMedia : Bool
  permanentOrTemporaryTransferOfRightToUse : Bool
  ordinaryOwnerOrLesseeRightOrLesseePossession : Bool
  exerciseWithRespectToDownloadOrRemoteAccess : Bool
  actualSaleInRegularBusiness : Bool
  onlyInstallOrDeployForUseSolelyOutside6052Or6201_55 : Bool
  deriving Repr,ToJson,FromJson
def electronic (p : Shops.Product) := p.access.obtainedElectronicallyUsable && !p.access.carriedOnPhysicalStorage
def accessed (p : Shops.Product) := p.access.vendorOrThirdPartyServerPaidAccess && Shops.ready p
def digitalMove (x : Access) := Shops.digital x.program && x.program.qualifyingTransferOrRightForConsideration &&
   ((x.program.access.carriedOnPhysicalStorage && x.titlePossessionExchangeOrBarterOfMedia) ||
   ((electronic x.program || accessed x.program) && x.permanentOrTemporaryTransferOfRightToUse))
def digitalSenses (x : Access) := tangible x.physical.property ||
   (Shops.digital x.program && x.concernsProductOrItsAssociatedCopyrightOrPatent)
def digitalExercise (x : Access) := Shops.digital x.program && (electronic x.program || accessed x.program) &&
      x.exerciseWithRespectToDownloadOrRemoteAccess
def Electronic (x : Shops.Product) := ¬x.access.carriedOnPhysicalStorage ∧ x.access.obtainedElectronicallyUsable
def Accessed (x : Shops.Product) :=
    x.content = .software ∧ x.prewrittenForGeneralOrRepeatedSaleIncludingCombination ∧
       x.access.vendorOrThirdPartyServerPaidAccess
def PartOfTPP (x : Access) := tangible x.physical.property ∨
   (x.concernsProductOrItsAssociatedCopyrightOrPatent ∧ SpecifiedDigital x.program)
def Moved (x : Access) :=
   SpecifiedDigital x.program ∧ x.program.qualifyingTransferOrRightForConsideration ∧
    ((x.program.access.carriedOnPhysicalStorage ∧ x.titlePossessionExchangeOrBarterOfMedia) ∨
     ((Electronic x.program ∨ Accessed x.program) ∧ x.permanentOrTemporaryTransferOfRightToUse))
inductive Expansion where
    | transfer (buy : Bool) | product | tangible | exercise | onlyInstall
def afterExpansion (k : Expansion) (x : Access) :=
   if !inEdition true x.date then none else
   some (match k with
     | .transfer p => digitalMove x || (digitalSenses x && x.physical.consideration &&
            x.physical.statutoryGrounds.any fun v => Leases.includesBy p ⟨true,v⟩)
     | .product => Shops.digital x.program
     | .tangible => digitalSenses x
     | .exercise => !x.actualSaleInRegularBusiness &&
          (digitalExercise x || (digitalSenses x && x.ordinaryOwnerOrLesseeRightOrLesseePossession))
     | .onlyInstall => Shops.digital x.program && x.onlyInstallOrDeployForUseSolelyOutside6052Or6201_55)
def DigitalLaw (x : Access) : Expansion → Prop
  | .transfer p => Moved x ∨ (x.physical.consideration ∧ PartOfTPP x ∧
            ∃ g ∈ x.physical.statutoryGrounds, Ground p g)
  | .product => SpecifiedDigital x.program
  | .tangible => PartOfTPP x
  | .exercise => ¬x.actualSaleInRegularBusiness ∧
     ((PartOfTPP x ∧ x.ordinaryOwnerOrLesseeRightOrLesseePossession) ∨
     (SpecifiedDigital x.program ∧ (Electronic x.program ∨ Accessed x.program) ∧
        x.exerciseWithRespectToDownloadOrRemoteAccess))
  | .onlyInstall => SpecifiedDigital x.program ∧ x.onlyInstallOrDeployForUseSolelyOutside6052Or6201_55
theorem remote_channels (p : Shops.Product) :
   (electronic p ↔ Electronic p) ∧ (accessed p ↔ Accessed p) := by
   simp [electronic,Electronic,accessed,Accessed,Shops.ready];grind
theorem new_software_rules (k : Expansion) (x : Access) (v : Bool) :
   afterExpansion k x = some v ↔ inEdition true x.date ∧ Identifies (DigitalLaw x k) v := by
   obtain ⟨e,a⟩ := remote_channels x.program
   unfold afterExpansion;split
   · grind
   · rw [Option.some.injEq,Bool.eq_iff_iff]
     cases k <;> simp only [DigitalLaw,Identifies,digitalMove,digitalExercise,digitalSenses,PartOfTPP,Moved]
     all_goals simp [each_ground,e,a,electronic_catalog];grind
def channel (x : Access) := if inEdition true x.date then
     some (x.program.access.carriedOnPhysicalStorage,electronic x.program,accessed x.program) else none
theorem usable_access (x : Access) (v : Bool × Bool × Bool) :
    channel x = some v ↔ inEdition true x.date ∧ v.1=x.program.access.carriedOnPhysicalStorage ∧
       Identifies (Electronic x.program) v.2.1 ∧ Identifies (Accessed x.program) v.2.2 := by
    obtain ⟨e,a⟩ := remote_channels x.program
    obtain ⟨u,w,t⟩ := v
    simp [channel,Identifies,←e,←a];grind
end TaxLaw.GoodsLaw
