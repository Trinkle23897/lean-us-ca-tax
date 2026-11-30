import TaxLaw.ReadingEveryParagraph
import TaxLaw.ScopeOfAnAudit
import TaxLaw.RelatedLoss
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive TaxChannel where
  | entity | partnerReports | ptpDirectShares
  deriving Repr,DecidableEq,ToJson

structure FederalAndStateElection where
  subsectionCApplies : Bool
  adjustmentOrCorrectionFromAudit : Bool
  adjustment6225 : Bool
  elected6226 : Bool
  federalEntityTaxPaid : Bool
  partnership7704 : Bool
  -- Percentage of profits or capital directly or indirectly held by a
  -- qualifying publicly traded partnership. Supply parts and whole.
  largerOwnershipShare : Nat × Nat
  otherwiseCompliant : Bool
  properlyRequestedDifferent : Bool
  properlyComputedEntityTax : Bool
  collectionUnimpededShown : Bool
  properlyReportsPartners : Bool
  deriving Repr,ToJson,FromJson

def subjectTo18622_5 (f : FederalAndStateElection) :=
   f.subsectionCApplies && f.adjustmentOrCorrectionFromAudit && (f.adjustment6225 || f.elected6226)

def ownedByPTP (p : Nat × Nat) := p.2>0 && p.1≤p.2 && 10*p.1>p.2
def isPublic (f : FederalAndStateElection) := f.partnership7704 || ownedByPTP f.largerOwnershipShare
def wouldPass (f : FederalAndStateElection) := f.elected6226 || isPublic f

def mustAllowChange (f : FederalAndStateElection) :=
  f.properlyRequestedDifferent &&
   if wouldPass f then f.properlyComputedEntityTax
   else f.federalEntityTaxPaid && f.collectionUnimpededShown && f.properlyReportsPartners

def stateChannel (f : FederalAndStateElection) : TaxChannel :=
  if wouldPass f == mustAllowChange f then .entity
  else if isPublic f && f.otherwiseCompliant then .ptpDirectShares else .partnerReports

inductive PartnerClass where
  | corporation | exempt | tiered | nonresidentIndividualOrFiduciary | residentOrOther
  deriving Repr,DecidableEq,ToJson,FromJson

-- Use disjoint shares. Separate UBTI from exempt income, and each
-- sign of each reallocation before combining adjustments.
structure StateShare where
  kind : PartnerClass
  indirect : Bool
  nonresidentDirectOnGroup : Bool
  unitaryIncludedOriginal : Bool
  amended18622AndPaid : Bool
  unrelatedBusiness23731 : Bool
  reallocation : Bool
  federalChangeUnderStateLawCents : Int
  properlySourcedOrApportionedCents : Int
  taxableUnder17041aOrCCents : Int
  deriving Repr,ToJson,FromJson

def exemptWithoutUBTI (x : StateShare) := x.kind == .exempt && !x.unrelatedBusiness23731
def countForEntity (x : StateShare) :=
  !x.unitaryIncludedOriginal && !x.amended18622AndPaid && !exemptWithoutUBTI x &&
   (!x.reallocation || x.federalChangeUnderStateLawCents>0)

inductive RateGroup where
 | corporate | individualSource | fullResident
 deriving DecidableEq,Repr,ToJson

def rateGroup : PartnerClass → RateGroup
 | .corporation | .exempt => .corporate
 | .tiered | .nonresidentIndividualOrFiduciary => .individualSource
 | .residentOrOther => .fullResident

-- Rates are the reviewed year's applicable highest rates under
-- 23151/23501 and for individuals. State net bases need not equal
-- the federal changes, especially for nonresident or unitary owners.
structure StateRates where
  corporateBps : Nat
  personalBps : Nat
  deriving Repr,ToJson,FromJson

def caTaxComponent (r : StateRates) (x : StateShare) : Int :=
  if !countForEntity x then 0 else
    match rateGroup x.kind with
    | .corporate => Int.ofNat r.corporateBps * x.properlySourcedOrApportionedCents
    | .individualSource => Int.ofNat r.personalBps * x.properlySourcedOrApportionedCents
    | .fullResident => Int.ofNat r.personalBps * x.taxableUnder17041aOrCCents

def taxAtGroup (c : RateGroup) (r : StateRates) (xs : List StateShare) :=
  ((xs.filter (fun x => rateGroup x.kind == c)).map (caTaxComponent r)).sum

def partnershipTax (r : StateRates) (xs : List StateShare) :=
   ((xs.map (caTaxComponent r)).sum).toNat

theorem totals_equal_three_classes (r : StateRates) (xs : List StateShare) :
   (xs.map (caTaxComponent r)).sum =
       taxAtGroup .corporate r xs + taxAtGroup .individualSource r xs + taxAtGroup .fullResident r xs := by
  unfold taxAtGroup
  induction xs with
  | nil => rfl
  | cons h t ih => cases g : rateGroup h.kind <;> simp [g,ih] <;> omega

theorem unitary_or_paid (r : StateRates) (x : StateShare)
    (h : x.unitaryIncludedOriginal ∨ x.amended18622AndPaid) :
   caTaxComponent r x=0 := by rcases h with a|a <;> simp [caTaxComponent,countForEntity,a]

def corporationReceives (unitary : Bool) : StateShare :=
  ⟨.corporation,false,false,unitary,false,false,true,1000000,500000,0⟩
def residenceGives : StateShare :=
  ⟨.residentOrOther,false,false,false,false,false,true,-1000000,-1000000,-1000000⟩

def validEntityElection : FederalAndStateElection :=
  ⟨true,true,true,false,true,false,(1,10),true,false,true,true,true⟩

theorem public_boundary :
  stateChannel validEntityElection = .entity ∧
  stateChannel {validEntityElection with largerOwnershipShare:=(1001,10000)} = .ptpDirectShares ∧
  stateChannel {validEntityElection with properlyRequestedDifferent:=true} = .partnerReports :=
     by decide +kernel
end TaxLaw.HouseholdCreditsLaw
