import TaxLaw.CheckCorporatePartDefinitions
import TaxLaw.CheckCorporateSeparateDuties
import TaxLaw.InCaseOfConflict
import TaxLaw.OwnAccountInCalifornia

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

def headingsRule := scopedRule ConstructionLaw.unaltered (.article,"Resident owners","Owners")
def severability := scopedRule ConstructionLaw.applies_elsewhere ⟨true,true,true,true,false⟩
def firstClassNotice := scopedRule ConstructionLaw.permitted_notice (false,true,true)
def banksIncluded := scopedRule ConstructionLaw.also_banks .bankAssignedForCreditors
def sourceHere := scopedRule ConstructionLaw.all_commerce ⟨false,true,false,.foreign⟩

def associatedAuthorities : List (String × String) :=
  [("BPC 9891 ff.","Tax preparers"),
   ("Corp. 1502, 2204-2206, 6210, 6810, 8210, 8810","Officer statement penalty"),
   ("Corp. 2104, 191(d)","Protect a foreign lending institution limited here to §191(d) activities"),
   ("Gov. 15700-15702.1","Franchise Tax Board"),
   ("RTC Part 10","Personal Income Tax Law"),
   ("RTC Part 10.2","Administration of Franchise and Income Taxes"),
   ("RTC Part 10.7","Taxpayers’ Bill of Rights"),
   ("RTC Part 18","Multistate Tax Compact")]

theorem authorities_agree : associatedAuthorities.map Prod.fst |>.Perm (Conform.relatedLaws true) :=
  by decide +kernel

def authoritiesByTopic (topic : Option String) :=
  associatedAuthorities.filter (fun p => topic.all (fun key => p.1 == key))

def RelatedTexts (topic : Option String) (entries : List (String × String)) :=
  (topic = none ∧ entries = associatedAuthorities) ∨
  ∃ clause, topic = some clause ∧ entries =
    associatedAuthorities.filter (fun p => p.1 == clause)

theorem related_authorities (t : Option String) (y : Outcome (List (String × String))) :
    assess true false (authoritiesByTopic t) = y ↔ Determination True False (RelatedTexts t) y := by
  apply determines (by simp) (by simp)
  intro e
  cases t <;> simp [RelatedTexts,authoritiesByTopic,eq_comm]
  simp [associatedAuthorities]

def relatedProvisions :=
  rule (fun t => Determination True False (RelatedTexts t))
    (fun t => assess true false (authoritiesByTopic t))
    related_authorities (some "Corp. 2104, 191(d)")

inductive CompanyDefinition where
  | listed (facts : ConstructionLaw.Classified)
  | eligible (classification : ConstructionLaw.PriorAssociation)
  deriving Repr,ToJson,FromJson

inductive CorporateStatus where
  | corporation (includedUnder23038 expressExemptionPreserved : Bool)
  | classified (form : Conform.Status) (changesCivilLiability : Bool)
  deriving Repr,ToJson,DecidableEq

def listedCorporation := scopedRule ConstructionLaw.no_tax_by_inclusion
    ⟨.ch3,.modernBusinessTrustOrEntityClassifiedAssociation,2025,false⟩
def qualifiedOrganization := scopedRule ConstructionLaw.federal_and_separate ⟨2025,.ignored,[1994],true,false,"17942"⟩

/-- §23038(e) expressly includes the qualifying trust notwithstanding (a).
    A separate express exemption from the tax itself still prevails. -/
def listedForm (c : ConstructionLaw.Classified) (b : Bool) :=
  CorporateStatus.corporation (b || c.organization == .trust23701d) c.expresslyExemptUnderPartOrConstitution

def californiaForm : CompanyDefinition → Outcome CorporateStatus
  | .listed c => identified (listedForm c) (listedCorporation.run c)
  | .eligible k => identified (fun ⟨s,c⟩ => .classified s c) (qualifiedOrganization.run k)

def CorporationMeans : CompanyDefinition → Outcome CorporateStatus → Prop
  | .listed c => Assigned (listedForm c) (listedCorporation.law c)
  | .eligible k => Assigned (fun (a : Conform.Status × Bool) => .classified a.1 a.2) (qualifiedOrganization.law k)

theorem form_and_eligibility (q : CompanyDefinition) (y : Outcome CorporateStatus) :
    californiaForm q = y ↔ CorporationMeans q y := by
  cases q with
  | listed c => exact assigned (listedCorporation.agrees c) (listedForm c) y
  | eligible e => exact assigned (qualifiedOrganization.agrees e) (fun a => CorporateStatus.classified a.1 a.2) y

def californiaEntity := rule CorporationMeans californiaForm form_and_eligibility
   (.eligible ⟨2025,.ignored,[1991,1997],true,false,"17942"⟩)

theorem exempt_trust_included :
    californiaForm (.listed ⟨.ch4,.trust23701d,2025,true⟩) =
       .ordinary (.corporation true true) := by decide +kernel

theorem effective_years_and_separate_fee :
    let p : ConstructionLaw.PriorAssociation := ⟨2025,.ignored,[1992],true,false,"17942"⟩
    californiaForm (.eligible p) = .ordinary (.classified ⟨.corporate,true,true,"17942"⟩ false) ∧
    californiaForm (.eligible {p with validElectionOfSameClassification := true}) =
      .ordinary (.classified ⟨.ignored,false,true,"17942"⟩ false) := by decide +kernel
end TaxLaw.CheckCorporate
