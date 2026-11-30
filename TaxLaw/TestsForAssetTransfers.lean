import TaxLaw.ControlAtReorganization
namespace TaxLaw.CompanyGroupLaw
open Lean
open Reorg (Kind Plan kinds classC classD)

/-- The inquiry concerns the affected corporation. The constructive
    control, permitted distribution, continuity and overlapping-F
    analysis under Treas. Reg. §1.368-2(m)(3) precede classification. -/
structure AskedForm where
   route : Kind
   facts : Plan
   forControlledDropDown : Bool
   for357c1 : Bool
   deriving Repr,ToJson,FromJson

def classifyForm (x : AskedForm) : Option Bool :=
  let k := x.facts
  if k.valueForVotingStockCountingAssumptionsAsMoney>k.allPropertyValue then none else
  let awayG := x.for357c1 && x.route != .courtG
  let awayD := x.forControlledDropDown && x.route==.assetsC
  let p := {k with
     disqualifyingInvestmentCompanies:=k.disqualifyingInvestmentCompanies && x.route != .recapE
     courtPlanTransferWithDistribution:=k.courtPlanTransferWithDistribution && !awayG
     assetTransferAndQualifyingDistribution:=k.assetTransferAndQualifyingDistribution && !awayD}
  some ((kinds p).contains x.route)

def defD (p : Plan) : Prop :=
  p.assetTransferAndQualifyingDistribution ∧
   (if p.substantiallyAllAssetsAcquired ∧ p.distributesAll then p.retainedControl304 else p.retainedControl368)

def formalTest (x : AskedForm) : Prop :=
  let p := x.facts
  match x.route with
  | .courtG => p.courtPlanTransferWithDistribution
  | .changeF => p.mereChangeOfOneCorporation
  | .mergerA => p.statutoryMergerQualifies
  | .stockB => p.stockForSoleQualifyingVotingStockAndControl
  | .recapE => p.recapitalization
  | .controlledD => defD p
  | .assetsC => p.substantiallyAllAssetsAcquired ∧ (p.distributesAll ∨ p.waiverForC) ∧
      (p.entirePriceVotingStockIgnoringAssumedDebts ∨
       (0<p.allPropertyValue ∧ 4*p.allPropertyValue≤5*p.valueForVotingStockCountingAssumptionsAsMoney)) ∧
       (x.forControlledDropDown ∨ ¬defD p)

def federalForm (x : AskedForm) : Prop :=
   x.facts.applicableRegulatoryRequirementsIncludingContinuityAndBusinessPurpose ∧
   (x.route=.recapE ∨ ¬x.facts.disqualifyingInvestmentCompanies) ∧
   (x.route=.courtG ∨ x.for357c1 ∨ ¬x.facts.courtPlanTransferWithDistribution) ∧
   (x.route=.courtG ∨ x.route=.changeF ∨ ¬x.facts.mereChangeOfOneCorporation) ∧ formalTest x

theorem form_order (p : Plan) (s : Kind) :
    s∈kinds p ↔ p.applicableRegulatoryRequirementsIncludingContinuityAndBusinessPurpose ∧
     ¬p.disqualifyingInvestmentCompanies ∧
     ((p.courtPlanTransferWithDistribution ∧ s=.courtG) ∨
       (¬p.courtPlanTransferWithDistribution ∧
       ((p.mereChangeOfOneCorporation ∧ s=.changeF) ∨
         (¬p.mereChangeOfOneCorporation ∧
          ((s=.mergerA ∧ p.statutoryMergerQualifies) ∨
           (s=.stockB ∧ p.stockForSoleQualifyingVotingStockAndControl) ∨
           (s=.assetsC ∧ classC p ∧ ¬classD p) ∨
           (s=.controlledD ∧ classD p) ∨ (s=.recapE ∧ p.recapitalization)))))) := by
   unfold kinds
   split
   · simp_all;grind
   · split
     · simp_all
     · split
       · simp_all
       · simp [List.mem_map,List.mem_filter] at *;grind

theorem borrowed_definition (x : AskedForm) (v : Bool) :
   classifyForm x=some v ↔ x.facts.valueForVotingStockCountingAssumptionsAsMoney≤x.facts.allPropertyValue ∧
    (v ↔ federalForm x) := by
   simp [classifyForm]
   rw [Bool.eq_iff_iff (b:=v)]
   simp only [form_order]
   cases k : x.route <;> simp [federalForm,formalTest,k,defD,classC,classD,and_assoc] <;> grind

def controlledAssets : Plan :=
    ⟨true,false,false,false,true,false,800,1000,true,false,true,false,true,false,false,false⟩

def overlapAssets (testC : Bool) : AskedForm :=
    ⟨.assetsC,controlledAssets,testC,false⟩
end TaxLaw.CompanyGroupLaw
