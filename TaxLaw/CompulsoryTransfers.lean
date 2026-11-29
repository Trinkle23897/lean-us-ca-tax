import TaxLaw.NatureOfConversion
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Kin Conversion Bought MoneyEvent)
deriving instance Repr,ToJson,FromJson for Conversion,Bought,MoneyEvent
abbrev ValidKin (p : Kin) := p.cPartnershipMaximumCapitalOrProfitPPM≤1000000
def blocked (p : Kin) :=
 (p.cCorporation ∨ p.cPartnershipMaximumCapitalOrProfitPPM>500000 ∨ p.totalPositiveRealizedInTaxYear>100000) ∧
    p.related267or707 ∧ ¬p.portionBoughtFromUnrelatedDuringPeriod
theorem relation_bar (x : Kin) : Disposition.forbidden x ↔ blocked x := by
 simp [Disposition.forbidden,Disposition.restricted,blocked,and_assoc,or_assoc]
/-- All applicable §1033(i)(2)(C) tests for both entity and
    partners or S shareholders. Inputs for *one portion*, split
    acquisitions when only some were purchased from a third party. -/
def entityAndOwners (q : Kin × List Kin) :=
 if ValidKin q.1 && q.2.all (fun k=>ValidKin k) then
   some (Rebuilding.ownerRestriction q.1 q.2) else none
theorem separate_taxpayers (q : Kin × List Kin) (v : Bool × List Bool) :
 entityAndOwners q=some v ↔ ValidKin q.1 ∧ (∀ k∈q.2,ValidKin k) ∧
   (v.1=true ↔ blocked q.1) ∧ v.2=q.2.map Disposition.forbidden ∧
   (v.2.contains true ↔ ∃ k∈q.2,blocked k) := by
 rcases v with ⟨a,b⟩
 simp only [←relation_bar]
 have e:=Rebuilding.partner_tests q.1 q.2
 simp [entityAndOwners,Rebuilding.ownerRestriction] at *
 grind
def covered (ca : Bool) (e : Conversion) :=
 e.disposed.valid && (!ca || !Disposition.needsHistory e.reason)
def ready (q : Bought) :=
 q.date.valid && q.votePPM≤1000000 && q.nonvotingCountPPM≤1000000 && ValidKin q.parties
def equivalentAsset (ca : Bool) (x : Conversion) (a : Bought) :=
 a.similarServiceOrUse ∨
 (ca ∧ a.personalTransmissionOrStorageByNonprofitWaterUtility) ∨
 (Disposition.condemned ca x ∧ ¬a.stock ∧ a.likeKindOrAdRealInterestHeldForBusinessOrInvestment) ∨
 (x.disasterInvestmentOrBusiness ∧ a.tangibleBusinessType) ∨
 ∃ l,a.substituteLivestock=some l ∧ changeLivestock l
theorem permitted_uses (ca : Bool) (x : Conversion) (a : Bought) :
 Disposition.similarUse ca x a ↔ equivalentAsset ca x a := by
 cases t:a.substituteLivestock <;>simp [equivalentAsset,Disposition.similarUse,t,changeLivestock] <;>grind
def inKind (ca : Bool) (q : Conversion × Bought) :=
 if covered ca q.1 && ready q.2 && !q.2.stock then
   some (Disposition.involuntary q.1.reason && !Disposition.forbidden q.2.parties && Disposition.similarUse ca q.1 q.2)
 else none
theorem automatic_exchange (ca : Bool) (q : Conversion × Bought) (v : Bool) :
 inKind ca q=some v ↔ covered ca q.1 ∧ ready q.2 ∧ ¬q.2.stock ∧
 (v=true ↔ Disposition.involuntary q.1.reason ∧ ¬blocked q.2.parties ∧ equivalentAsset ca q.1 q.2) := by
 simp only [←permitted_uses,←relation_bar];simp [inKind];grind

def unequal (n : Nat) : Kin × List Kin :=
 (⟨false,500000,100000,true,false⟩,[⟨false,0,n,true,false⟩,⟨false,0,330000,true,true⟩])
def waterCompany : Conversion × Bought :=
 let l:=Rebuilding.ranch false false
 (Rebuilding.takingLand true l,
    {Rebuilding.vehicle l with
        similarServiceOrUse:=false,
        likeKindOrAdRealInterestHeldForBusinessOrInvestment:=false,
        personalTransmissionOrStorageByNonprofitWaterUtility:=true})
end TaxLaw.ReplacementLaw
