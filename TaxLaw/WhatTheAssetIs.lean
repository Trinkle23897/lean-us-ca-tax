import TaxLaw.StateGains
import TaxLaw.ReadingGroup
namespace TaxLaw.AssetCharacterLaw
open Lean
open Assets (Asset Work)
deriving instance Repr, FromJson, ToJson for Work, Asset

/-- One asset. A music election also removes paragraph (1), never
    the other independent exclusions. The hedge mismatch is reserved
    for resolution under regulations, including related-party rules. -/
def grounds (ca : Bool) (a : Asset) : List Bool :=
 [a.inventoryOrOrdinaryCustomerSale && !Assets.music a,
  a.depreciableOrRealUsedInTrade, Assets.selfCreated ca a && !Assets.music a,
  a.ordinaryTradeReceivable, a.governmentPublicationReceivedOtherThanAtPublicPriceOrReferenceBasis,
  Assets.derivative a, a.ordinaryBusinessPrimarilyManagingSpecifiedRisks && a.timelyHedgeRecord,
  a.ordinaryBusinessSupplies]

def general (ca : Bool) (a : Asset) :=
 if a.heldByTaxpayer then Assets.assetStatus ca a else some false
theorem exclusions (ca : Bool) (a : Asset) (v : Bool) :
 general ca a = some v ↔
  (a.heldByTaxpayer → a.ordinaryBusinessPrimarilyManagingSpecifiedRisks=a.timelyHedgeRecord) ∧
  (v=true ↔ a.heldByTaxpayer ∧ true ∉ grounds ca a) := by
 have c : true ∈ grounds ca a ↔ Assets.excluded ca a = true := by
   simp [grounds,Assets.excluded] <;> grind
 rw [c]
 cases h:a.heldByTaxpayer <;>cases v <;>simp [general,Assets.assetStatus,h] <;>grind

def fromBusiness (ca : Bool) (a : Asset) :=
 a.heldByTaxpayer && a.depreciableOrRealUsedInTrade && !a.inventoryOrOrdinaryCustomerSale &&
 !Assets.selfCreated ca a && !a.governmentPublicationReceivedOtherThanAtPublicPriceOrReferenceBasis
/-- For ordinary property only. Timber, minerals, animals, crops,
    and disregarded holding periods have separate tests. -/
def tradeAsset (ca : Bool) (p : Asset × Bool) :=
 p.2 && fromBusiness ca p.1
theorem eligible_business (ca : Bool) (p : Asset × Bool) (v : Bool) :
 some (tradeAsset ca p)=some v ↔
 (v=true ↔ p.2 ∧ p.1.heldByTaxpayer ∧ p.1.depreciableOrRealUsedInTrade ∧
    ¬p.1.inventoryOrOrdinaryCustomerSale ∧ ¬Assets.selfCreated ca p.1 ∧
    ¬p.1.governmentPublicationReceivedOtherThanAtPublicPriceOrReferenceBasis) := by
 cases v <;>simp [tradeAsset,fromBusiness,and_assoc]

def work (k : Work) (heldByCreator : Bool) : Asset :=
 ⟨true,false,false,k,heldByCreator,false,false,false,false,false,false,false,false,false,false,false,false⟩
def design := work .newPatentDesignFormula true

theorem named_amendment_only (a : Asset)
 (h : a.work≠.newPatentDesignFormula ∨ ¬a.creatorOrBasisThroughCreator) :
    general false a=general true a ∧ fromBusiness false a=fromBusiness true a := by
 have e: Assets.selfCreated false a=Assets.selfCreated true a:=by
    by_cases w:a.work=.newPatentDesignFormula
    · have q:a.creatorOrBasisThroughCreator=false:=by simp_all
      have u:(Work.newPatentDesignFormula == .letter)=false:=by decide
      simp [Assets.selfCreated,w,q,u]
    · have q:(a.work == .newPatentDesignFormula)=false:=by simp [w]
      simp [Assets.selfCreated,q]
 simp [general,Assets.assetStatus,Assets.excluded,fromBusiness,e]
theorem separate_grounds :
 general false design = some false ∧ general true design = some true ∧
 general true {design with inventoryOrOrdinaryCustomerSale:=true}=some false ∧
 fromBusiness true {design with depreciableOrRealUsedInTrade:=true}=true := by decide +kernel
end TaxLaw.AssetCharacterLaw
