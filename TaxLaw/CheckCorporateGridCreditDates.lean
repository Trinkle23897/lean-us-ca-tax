import TaxLaw.CheckCorporateLaterTaxYears

namespace TaxLaw.CheckCorporate.GridFinance
open Lean StatutoryCheck
open California (Date)

structure Agency where
  actionDate : Date
  iBankApprovedAssistanceUnder63049_73i : Bool
  projectListedInOriginalDetermination : Option Bool
  ftbRequiresOtherAdministrativeInformation : Bool
  deriving Repr, ToJson, FromJson

inductive Request where
  | credit (taxYearBegan : Date)
  | administration (event : Agency)
  deriving Repr, ToJson, FromJson

structure Duties where
  iBankMustNotifyFTBOfApproval : Bool
  iBankMustProvideOtherRequiredInformation : Bool
  ftbMayRegulateForSection : Bool
  section41Applies : Bool
  deriving Repr, DecidableEq, ToJson

def enacted (x : Agency) := decide (20250919 ≤ x.actionDate.stamp)
def notice (x : Agency) :=
  x.iBankApprovedAssistanceUnder63049_73i && x.projectListedInOriginalDetermination == some true

def complete (x : Agency) :=
  !enacted x || !x.iBankApprovedAssistanceUnder63049_73i || x.projectListedInOriginalDetermination.isSome

def pending := "核 IBank 据原政府法 §63049.73(i) 作出的项目认定，SB 254 的定义引文有后继更正"
def eventDate := "提供 2025 年机关事项发生日"
def run : Request → Outcome Duties
  | .credit d => requireFacts (salesYear d) LaterYears.gap .outside
  | .administration x => requireFacts (salesYear x.actionDate) eventDate <|
    requireFacts (complete x) pending <|
      assess (enacted x) false ⟨notice x,x.ftbRequiresOtherAdministrativeInformation,true,false⟩

def Report (x : Agency) (v : Duties) :=
  (v.iBankMustNotifyFTBOfApproval ↔ x.projectListedInOriginalDetermination = some true ∧
    x.iBankApprovedAssistanceUnder63049_73i) ∧
  (v.iBankMustProvideOtherRequiredInformation ↔ x.ftbRequiresOtherAdministrativeInformation) ∧
  v.ftbMayRegulateForSection ∧ ¬v.section41Applies

def Terms : Request → Outcome Duties → Prop
  | .credit d, y => Supported (salesYear d) LaterYears.gap
      (¬LaterYears.Allows .transmission d ∧ y = .outside) y
  | .administration x, y => Supported (salesYear x.actionDate) eventDate
    (Supported (x.actionDate.stamp ≥ 20250919 → x.iBankApprovedAssistanceUnder63049_73i →
      x.projectListedInOriginalDetermination ≠ none) pending
      (Determination (x.actionDate.stamp ≥ 20250919) False (Report x) y) y) y

theorem authorization_precedes_credit (q : Request) (y : Outcome Duties) :
    run q = y ↔ Terms q y := by
  cases q with
  | credit d =>
    have := LaterYears.tax_year_begins .transmission d
    unfold run Terms Supported requireFacts
    grind
  | administration x =>
    apply supported Iff.rfl
    apply supported
    · cases h : x.projectListedInOriginalDetermination <;> simp [complete,enacted,h] <;> grind
    apply determines (by simp [enacted]) (by simp)
    rintro ⟨n,other,r,s⟩
    simp [Report,notice]
    grind

def event : Agency := ⟨⟨2025,9,19⟩,true,some true,false⟩
def transmission := rule Terms run authorization_precedes_credit (.administration event)

theorem assistance_during_first_fall :
    run (.administration event) = .ordinary ⟨true,false,true,false⟩ ∧
    run (.administration {event with actionDate := ⟨2025,9,18⟩}) = .outside ∧
    run (.credit ⟨2025,12,31⟩) = .outside := by decide +kernel

end TaxLaw.CheckCorporate.GridFinance
