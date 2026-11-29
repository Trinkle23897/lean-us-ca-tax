import TaxLaw.CountyHealth
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
structure NewPart where
  value : Nat
  similarGovernmentalRestrictions : Bool
  sameUseOrIntendedSameUse : Bool
 deriving ToJson,FromJson,Repr
def wasUse (p : NewPart) := p.similarGovernmentalRestrictions && p.sameUseOrIntendedSameUse
structure Repair where
  evidence : Environmental
  received69_4 : Bool
  completedAfterRemediation : Date
  writtenNoticeOfIntent : Date
  proofFiled : Date
  specifiedAddressAndBothDates : Bool
  apnKnown : Bool
  suppliedAPN : Bool
  damageFromRemediation : Nat
  previousFullCash : Nat
  fullCashWithoutContamination : Nat
  portions : List NewPart
 deriving ToJson,FromJson,Repr
def invoices (q : Repair) (similar : Bool) :=
  ((q.portions.filter fun a=>wasUse a==similar).map (·.value)).sum
def enough (q : Repair) :=
 [q.completedAfterRemediation,q.writtenNoticeOfIntent,q.proofFiled,ISO.afterMonths q.completedAfterRemediation 6].all Date.valid &&
 q.previousFullCash>0 && q.damageFromRemediation≤q.previousFullCash
def petition (q : Repair) : Build.Remediation :=
 let e:=q.completedAfterRemediation
 let d:=q.proofFiled.stamp≤(ISO.afterMonths e 6).stamp &&
    q.specifiedAddressAndBothDates && (!q.apnKnown || q.suppliedAPN)
 ⟨e,qualifiedLand q.evidence && !q.received69_4,q.evidence.owner,hasRights q.evidence,
  ⟨(civilDay q.writtenNoticeOfIntent:Int)-civilDay e,d,true⟩,
  q.damageFromRemediation,q.previousFullCash,q.fullCashWithoutContamination,invoices q true,invoices q false⟩
def ConstructionExclusion (q : Repair) :=
 Requirements q.evidence ∧ ¬q.received69_4 ∧ q.completedAfterRemediation.valid ∧
 19950101≤q.completedAfterRemediation.stamp ∧
 civilDay q.writtenNoticeOfIntent≤civilDay q.completedAfterRemediation+30 ∧
 q.proofFiled.stamp≤(ISO.afterMonths q.completedAfterRemediation 6).stamp ∧
 q.specifiedAddressAndBothDates ∧ (q.apnKnown → q.suppliedAPN) ∧
 q.previousFullCash<2*q.damageFromRemediation
theorem renovation_conditions (q : Repair) :
 Build.cleaned (petition q) ↔ ConstructionExclusion q := by
 have h:hasRights q.evidence ↔ Requirements q.evidence:=(constitutional_criteria ..).mp rfl
 simp [Build.cleaned,ConstructionExclusion,petition,←h,hasRights]
 grind
def valueExposed (q : Repair) :=
 100*invoices q false+(100*invoices q true-120*q.fullCashWithoutContamination)
def renovated (q : Repair) : Option (Option Nat) :=
 if enough q then some (if Build.cleaned (petition q) then some (valueExposed q) else none) else none
theorem repairs_taxable_part (q : Repair) (v : Option Nat) :
 renovated q=some v ↔ enough q ∧ (v.isSome ↔ ConstructionExclusion q) ∧
  (∀ cents,v=some cents →
    cents+min (100*invoices q true) (120*q.fullCashWithoutContamination)
     =100*(invoices q true+invoices q false)) := by
 cases v <;>simp [renovated,←renovation_conditions,valueExposed] <;>grind
def restoration (daysAfterNominalCutoff : Nat) : Repair :=
 ⟨sibling true,false,⟨2025,9,2⟩,⟨2025,10,2⟩,⟨2026,3,2+daysAfterNominalCutoff⟩,true,false,false,50001,100000,120000,
   [⟨144001,true,true⟩,⟨66000,true,false⟩]⟩
set_option maxRecDepth 8000 in
theorem alternative_remedies :
 movedClaim (relocated true)=some (some (⟨2025,9,1⟩,70000,80000)) ∧ movedClaim (relocated false)=some none ∧
 movedClaim {relocated true with received74_7:=true}=some none ∧
 renovated (restoration 0)=some (some 6600100) ∧ renovated (restoration 1)=some none ∧
 renovated {restoration 0 with received69_4:=true}=some none ∧
 renovated {restoration 0 with damageFromRemediation:=50000}=some none := by decide +kernel
end TaxLaw.ReplacementLaw
