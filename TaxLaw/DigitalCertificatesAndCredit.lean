import TaxLaw.PrintedAndDigitalRights
import TaxLaw.DigitalCredit
import TaxLaw.ExampleRecords
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California
/-! §6372, operative in 2027. Analyze one exported product and
optionally a distinct product bought at the same time for use here.
All reported quantities are bases. Situs and the authorized method
are separately determined. -/
structure ExportedRight where
 soldOn : Date
 item : Shops.Product
 solelyOutsideOrInterstateForeign : Bool
 certifiedExemptInWriting : Bool
 departmentFormAndManner : Bool
 acceptedInGoodFaith : Bool
 purchaserCost : Nat
 firstInStateUse : Option Date
 distinctConcurrentProductUsedHere : Option Nat
 deriving Repr,ToJson,FromJson

def applicableExport (x : ExportedRight) :=
 GoodsLaw.inEdition true x.soldOn && Shops.digital x.item &&
 x.firstInStateUse.all (fun d => d.valid && d.stamp≥x.soldOn.stamp)

def paperOnFile (x : ExportedRight) := x.certifiedExemptInWriting && x.departmentFormAndManner

inductive ExportResult where
 | storageMediumExcluded
 | intangible (applies sellerBearsProof sellerRelieved : Bool)
      (deemedSaleDateAndBasis : Option (Nat × Nat)) (mixedUseBasisToReport : Option Nat)
 deriving DecidableEq, Repr, ToJson

def firstSale (x : ExportedRight) :=
 if x.certifiedExemptInWriting then x.firstInStateUse.map (fun d=>(d.stamp,x.purchaserCost)) else none

def otherUse (x : ExportedRight) :=
 if paperOnFile x && x.solelyOutsideOrInterstateForeign then x.distinctConcurrentProductUsedHere else none

def electronicExport (x : ExportedRight) :=
 ExportResult.intangible x.solelyOutsideOrInterstateForeign (!(paperOnFile x))
     (paperOnFile x && x.acceptedInGoodFaith) (firstSale x) (otherUse x)

def digitalExport (x : ExportedRight) : Option ExportResult :=
 if !applicableExport x then none
 else if x.item.access.carriedOnPhysicalStorage then some .storageMediumExcluded
 else some (electronicExport x)

def Exported (x : ExportedRight) : ExportResult → Prop
 | .storageMediumExcluded => x.item.access.carriedOnPhysicalStorage
 | .intangible exempt burden relief sales use =>
    ¬x.item.access.carriedOnPhysicalStorage ∧ exempt=x.solelyOutsideOrInterstateForeign ∧
    (burden ↔ ¬paperOnFile x) ∧ (relief ↔ paperOnFile x ∧ x.acceptedInGoodFaith) ∧
    sales=firstSale x ∧ use=otherUse x

theorem certificates_and_purchases (x : ExportedRight) (v : ExportResult) :
 digitalExport x=some v ↔ applicableExport x ∧ Exported x v := by
 cases v <;> simp [digitalExport,Exported,electronicExport] <;> grind

theorem subsequent_local_sale (x : ExportedRight) (d price : Nat) :
 firstSale x=some (d,price) ↔
 x.certifiedExemptInWriting ∧ x.firstInStateUse.map Date.stamp=some d ∧ price=x.purchaserCost := by
 cases u : x.firstInStateUse <;> simp [firstSale,u] <;> grind

structure MethodElection where
 credit : GoodsLaw.NewCredit
 agencyAuthorizedMethodActuallyUsed : Bool
 deriving Repr,ToJson,FromJson

def methodTaxCredit (x : MethodElection) : Option (Option GoodsLaw.Relief) :=
 if !GoodsLaw.inEdition true x.credit.claim.firstInState then none
 else if x.agencyAuthorizedMethodActuallyUsed then some none
 else (GoodsLaw.digitalAllowance x.credit).map some

theorem alternative_disables_offset (x : MethodElection) (r : Option GoodsLaw.Relief) :
 methodTaxCredit x=some r ↔ GoodsLaw.inEdition true x.credit.claim.firstInState ∧
  ((x.agencyAuthorizedMethodActuallyUsed ∧ r=none) ∨
   (¬x.agencyAuthorizedMethodActuallyUsed ∧ ∃ v, r=some v ∧
     GoodsLaw.reviewedLevy x.credit ∧ GoodsLaw.NewTaxOffset x.credit v)) := by
 cases v : GoodsLaw.digitalAllowance x.credit <;>
   simp [methodTaxCredit,←GoodsLaw.three_levies_only,v] <;> grind

def mixedLicense (disk : Bool) : ExportedRight :=
 ⟨⟨2027,1,1⟩,(Shops.software disk).product,true,true,true,true,120000,some ⟨2027,3,1⟩,some 90000⟩

def licenseOffset (used : Bool) : MethodElection :=
 ⟨⟨{GoodsLaw.leviesExample with firstInState:=⟨2027,1,1⟩},true,true,5000,0⟩,used⟩
end TaxLaw.SaleExemptionsLaw
