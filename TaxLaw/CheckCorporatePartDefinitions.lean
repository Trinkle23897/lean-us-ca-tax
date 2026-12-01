import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.TiesToEarlierLaw

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- A complete negative test for a limited rule locates the question
    outside its scope. Absent evidence uses Finding instead. -/
def withinScope {E : Type} : Option E → Outcome E
  | none => .outside
  | some e => .ordinary e

def ScopeOf {E : Type} (criterion : E → Prop) : Outcome E → Prop
  | .ordinary v => criterion v
  | .outside => ¬ ∃ v, criterion v
  | _ => False

theorem within_scope {X E : Type} {op : X → Option E} {criterion : X → E → Prop}
    (proof : ∀ x v, op x = some v ↔ criterion x v)
    (x : X) (y : Outcome E) :
    withinScope (op x) = y ↔ ScopeOf (criterion x) y := by
  cases y <;> simp only [ScopeOf, ←proof]
  all_goals cases op x <;> simp [withinScope]

def scopedRule {X E : Type} [Repr X] [ToJson X] [FromJson X]
    [Repr E] [ToJson E] [DecidableEq E]
    {op : X → Option E} {criterion : X → E → Prop}
    (proof : ∀ x v, op x = some v ↔ criterion x v) (sample : X) : Rule :=
  rule (fun x => ScopeOf (criterion x)) (fun x => withinScope (op x))
    (within_scope proof) sample

def appliesToTaxes := scopedRule ConstructionLaw.general_application (.incomePredecessor,false)
def numberedProvision := scopedRule ConstructionLaw.bare_number (.article,"2",false)
def regulatoryAuthority := scopedRule ConstructionLaw.authorize_on_subject (true,"Payment of estimated tax")
def definitionInPart := scopedRule (ConstructionLaw.definition_overridden true)
   ⟨11,"Board of Equalization",none⟩
def twoBoards := scopedRule ConstructionLaw.agency_distinct "Franchise Tax Board"
def paymentRecognition := established "核实对计算净所得所用会计方法有意义的支付、发生或其他日期"
    ConstructionLaw.method_controls ⟨.accrual,some ⟨2026,1,31⟩,some ⟨2025,12,1⟩,none⟩
def includesStates := scopedRule (ConstructionLaw.possessions_as_states .namedStates) .possession
def taxCounsel := scopedRule (ConstructionLaw.two_names true) ⟨false,true,true,true,false⟩
def applicableChapter := scopedRule ConstructionLaw.chapter_specific (false,"Chapter 17")
def priorStatutes := established "核实对公司税法的修法日期"
    (ConstructionLaw.different_last_days true) ⟨1954,12,31⟩
def restoration1987 := scopedRule (ConstructionLaw.before_reform true) (.basis 1986 2025)
def continuesOldStatute := scopedRule ConstructionLaw.restatement (true,true)
def substitutePeriod (oldLaw : Bool) :=
  scopedRule (ConstructionLaw.law_of_period oldLaw) ⟨false,true,true,true,"Predecessor article"⟩

def onIncomeYear (incomeYear : Bool) :=
  established "核实课税章节和计算期长度"
    (ConstructionLaw.four_company_periods incomeYear) ⟨.ch2_5,true,2025,false,false,true,12⟩

theorem fractional_at_transition :
    let y : Conform.CompanyPeriod := ⟨.ch2_5,true,2000,true,true,false,6⟩
    ConstructionLaw.periodByYear true y = some .shortReturn ∧
    ConstructionLaw.periodByYear false y = some .payable ∧
    ConstructionLaw.periodByYear true {y with startYear := 2025, firstYearBeginningAfter1999 := false} =
       some .payable := by decide +kernel

theorem appointed_without_supervision :
    withinScope (ConstructionLaw.lawyer true ⟨false,true,true,true,false⟩) = .ordinary false ∧
    withinScope (ConstructionLaw.lawyer true ⟨true,true,true,true,true⟩) = .outside := by decide +kernel
end TaxLaw.CheckCorporate
