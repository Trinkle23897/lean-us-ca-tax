import TaxLaw.ListedEffect
namespace TaxLaw.Lists
open Lean
inductive Stem where
  | sumOf | lowerOf | lessOf | moreOf | positive | difference | productOf | earlierOf | laterOf | adds
  | shallAdd | doesAdd | excepts | shallExcept | barred | disapplied | noneApply | conditional
  | capitalIf | specialCompany | businessKind | salesTable | trailingUnless
  deriving DecidableEq, ToJson, FromJson, Repr

def Stem.text : Stem → String
  | .salesTable => "At the election of the taxpayer for the taxable year, the amount of the deduction allowed under this paragraph for such year shall be"
  | .sumOf => "sum of"
  | .lowerOf => "lower of"
  | .lessOf => "lesser of"
  | .moreOf => "greater of"
  | .positive => "excess (if any) of"
  | .difference => "excess of"
  | .productOf => "product of"
  | .earlierOf => "earlier of"
  | .laterOf => "later of"
  | .adds => "includes"
  | .shallAdd => "shall include"
  | .doesAdd => "does include"
  | .excepts => "does not include"
  | .shallExcept => "shall not include"
  | .barred => "shall not apply to"
  | .disapplied => "does not apply to"
  | .noneApply => "None of the exemptions in this section apply to"
  | .conditional => "if"
  | .capitalIf => "If"
  | .trailingUnless => "unless"
  | .specialCompany => "shall not apply to a corporation subject to a tax imposed by"
  | .businessKind => "if such trade or business is"

inductive Bridge where
  | andItem | orItem | plus | over | byItem | multiplied | independent | semiAnd | semiOr
  deriving DecidableEq, ToJson, FromJson, Repr

def Bridge.text : Bridge → String
  | .independent => "."
  | .andItem => ", and"
  | .orItem => ", or"
  | .semiAnd => "; and"
  | .semiOr => "; or"
  | .plus => ", plus"
  | .over => ", over"
  | .byItem => ", by"
  | .multiplied => ", multiplied by"

inductive StateEnd where
  | direct | pair | listed | both | allOf | all | either | anyOf | components | amounts
  | bothAmounts | dates | eitherDate | eitherAmount
  deriving DecidableEq, ToJson, FromJson, Repr

def StateEnd.text : StateEnd → String
  | .direct => ":"
  | .pair => " either:"
  | .listed => " the following:"
  | .both => " both of the following:"
  | .allOf => " all of the following:"
  | .all => " all the following:"
  | .either => " either of the following:"
  | .anyOf => " any of the following:"
  | .components => " the following components:"
  | .amounts => " the following amounts:"
  | .bothAmounts => " the following two amounts:"
  | .dates => " the following dates:"
  | .eitherDate => " either of the following dates:"
  | .eitherAmount => " either of the following amounts:"

inductive Quantifier where
  | all | both | either | any
  deriving DecidableEq, ToJson, FromJson, Repr

def Quantifier.text : Quantifier → String
  | .all => "all"
  | .both => "both"
  | .either => "either"
  | .any => "any"

inductive TestEnd where
  | apply | applies | occur | occurs | satisfied | met | fulfilled | need | criteriaMet
  | criteria | requirements | conditions | areMet | isTrue | past | bare | taxYear | mathError
  deriving DecidableEq, ToJson, FromJson, Repr

def TestEnd.text : TestEnd → String
  | .apply => " apply:"
  | .applies => " applies:"
  | .occur => " occur:"
  | .occurs => " occurs:"
  | .satisfied => " conditions are satisfied:"
  | .met => " conditions are met:"
  | .fulfilled => " conditions have been satisfied:"
  | .need => " requirements are met:"
  | .criteriaMet => " criteria are met:"
  | .criteria => " criteria:"
  | .requirements => " requirements:"
  | .conditions => " conditions:"
  | .areMet => " are met:"
  | .isTrue => " is true:"
  | .past => " has occurred:"
  | .bare => ":"
  | .taxYear => " requirements for the taxable year:"
  | .mathError => " conditions shall be treated as a mathematical error appearing on the return:"

-- Whole-list cues that state a nonexhaustive inclusion, a deduction
-- total or a closed test. Conjunction is limited to qualifying
-- attributes of the same subject. It does not identify legal effect.
inductive Categories where
  | inc | deduction | illegal | related | noMisc | who | which | whom | isOne | areOne | definition | increment
  deriving DecidableEq, ToJson, FromJson, Repr
def Categories.preamble : Categories → String
  | .inc => "including (but not limited to) the following items:"
  | .deduction => "gross income minus the following deductions:"
  | .illegal => "means an act that is unlawful under any of the following:"
  | .related => "if the individual is any of the following with respect to the taxpayer:"
  | .noMisc => "means the itemized deductions other than—"
  | .who => "who—"
  | .which => "which—"
  | .whom => "an individual—"
  | .isOne => "is—"
  | .areOne => "are—"
  | .definition => "means—"
  | .increment => "increased by an amount equal to—"

def Categories.select : Categories → Bridge → Option Operator
  | .inc, .semiAnd => some (.logic .includeAny)
  | .deduction, .independent => some (.quantity .sum)
  | .illegal, .independent | .related, .independent => some (.logic .anyOf)
  | .noMisc, .andItem => some (.logic .excludeAny)
  | .increment, .multiplied => some (.quantity .product)
  | h, b =>
    if h ∈ [Categories.who, .which, .whom, .isOne, .areOne, .definition] &&
       b ∈ [Bridge.orItem, .semiOr] then some (.logic .anyOf)
    else if h ∈ [Categories.who, .which, .whom] && b ∈ [Bridge.andItem,.semiAnd]
         then some (.logic .allOf)
    else none

inductive Cue where
  | category (intro : Categories) (bridge : Bridge)
  | federal (intro : Stem) (bridge : Bridge)
  | state (intro : Stem) (ending : StateEnd)
  | stateTest (q : Quantifier) (ofThe : Bool) (ending : TestEnd)
  deriving DecidableEq, ToJson, FromJson, Repr

def Cue.heading : Cue → String
  | .category h _ => h.preamble
  | .federal h _ => h.text ++ "—"
  | .state h k => h.text ++ k.text
  | .stateTest q ofThe k =>
    q.text ++ (if ofThe then " of the following" else " the following") ++ k.text

def Cue.connector : Cue → Option String
  | .category _ b | .federal _ b => some b.text
  | _ => none

def Stem.operation : Stem → Option Operator
  | .sumOf => some (.quantity .sum)
  | .lowerOf | .lessOf => some (.quantity .lesser)
  | .moreOf => some (.quantity .greater)
  | .positive => some (.quantity .excessIfAny)
  | .difference => some (.quantity .excess)
  | .productOf => some (.quantity .product)
  | .earlierOf => some .earlier
  | .laterOf => some .later
  | .adds | .shallAdd | .doesAdd => some (.logic .includeAny)
  | .excepts | .shallExcept => some (.logic .excludeAny)
  | .barred | .disapplied | .noneApply | .specialCompany => some (.logic .barsAny)
  | _ => none

def federal : Stem → Bridge → Option Operator
  | .conditional, .andItem | .capitalIf, .andItem | .trailingUnless, .andItem
  | .conditional, .semiAnd | .capitalIf, .semiAnd | .trailingUnless, .semiAnd => some (.logic .allOf)
  | .conditional, .orItem | .capitalIf, .orItem | .trailingUnless, .orItem
  | .conditional, .semiOr | .capitalIf, .semiOr | .trailingUnless, .semiOr
  | .businessKind, .orItem => some (.logic .anyOf)
  | .barred, .independent => some (.logic .barsAny)
  | .salesTable, .andItem | .sumOf, .plus | .sumOf, .andItem => some (.quantity .sum)
  | .difference, .over => some (.quantity .excess)
  | .positive, .over => some (.quantity .excessIfAny)
  | .productOf, .andItem | .productOf, .byItem | .productOf, .multiplied => some (.quantity .product)
  | .sumOf, _ | .difference, _ | .positive, _ | .productOf, _ => none
  | h, .andItem | h, .orItem => h.operation
  | _, _ => none

def Cue.operation : Cue → Option Operator
  | .category h b => h.select b
  | .federal h b => Lists.federal h b
  | .state .positive _ | .state .difference _ => none
  | .state h _ => h.operation
  | .stateTest .all _ _ | .stateTest .both _ _ => some (.logic .allOf)
  | .stateTest .either _ _ | .stateTest .any _ _ => some (.logic .anyOf)

def Cue.pairOnly : Cue → Bool
  | .federal .salesTable _ => true
  | .state _ .pair | .state _ .both | .state _ .bothAmounts
  | .state _ .either | .state _ .eitherDate | .state _ .eitherAmount
  | .stateTest .both .. | .stateTest .either .. => true
  | _ => false

theorem excess_order (h : federal a c = some (.quantity .excessIfAny)) :
    c = .over ∧ a = .positive := by
  cases c <;> cases a <;> simp_all [federal,Stem.operation]
end TaxLaw.Lists
