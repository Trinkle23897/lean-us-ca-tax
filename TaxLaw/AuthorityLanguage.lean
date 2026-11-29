import TaxLaw.LocalAuthorization
namespace TaxLaw.Norms
open Lean
-- Distinguish a command to act from a prescribed tax treatment.
-- Bare shall/must can be ambiguous. The proposal fixes one
-- interpretation, and every use requires confirmation of it.
inductive Cue where
  | shall | must | shallNot | mustNot | may | mayNot
  | shallElection | mustElection
  | needNot | shallBeRequired | shallNotBeRequired | isRequired | isNotRequired | areRequired
  | areNotRequired | isAuthorized | areAuthorized | isPermitted | isNotPermitted | isProhibited
  | shallLaw | shallNotLaw | mustLaw | mustNotLaw | imposes | imposesPlural
  | allows | isSubject | isNotSubject | deemed | notDeemed | doesNotApply
  | applies | isExempt | isExcluded | isNotExempt | isLiable | notLiable
  deriving Repr,DecidableEq,FromJson,ToJson
def Cue.text : Cue → String
  | .shall | .shallElection | .shallLaw => "shall"
  | .must | .mustElection | .mustLaw => "must"
  | .shallNot | .shallNotLaw => "shall not"
  | .mustNot | .mustNotLaw => "must not"
  | .may => "may"
  | .mayNot => "may not"
  | .needNot => "need not"
  | .shallBeRequired => "shall be required to"
  | .shallNotBeRequired => "shall not be required to"
  | .isRequired => "is required to"
  | .isNotRequired => "is not required to"
  | .areRequired => "are required to"
  | .areNotRequired => "are not required to"
  | .isAuthorized => "is authorized to"
  | .areAuthorized => "are authorized to"
  | .isPermitted => "is permitted to"
  | .isNotPermitted => "is not permitted to"
  | .isProhibited => "is prohibited from"
  | .imposes => "is hereby imposed"
  | .imposesPlural => "are hereby imposed"
  | .allows => "is hereby allowed"
  | .isSubject => "is subject to"
  | .isNotSubject => "is not subject to"
  | .deemed => "is deemed"
  | .notDeemed => "is not deemed"
  | .doesNotApply => "does not"
  | .applies => "applies to"
  | .isExempt => "is exempt from"
  | .isExcluded => "is excluded from"
  | .isNotExempt => "is not exempt from"
  | .isLiable => "is liable for"
  | .notLiable => "is not liable for"
def Cue.force : Cue → Force
  | .shallElection | .mustElection | .shall | .must | .shallBeRequired | .isRequired | .areRequired => .require
  | .shallNot | .mustNot | .mayNot | .isNotPermitted | .isProhibited => .forbid
  | .may | .isAuthorized | .areAuthorized | .isPermitted => .permit
  | .needNot | .shallNotBeRequired | .isNotRequired | .areNotRequired => .excuse
  | .shallLaw | .mustLaw | .imposes | .imposesPlural | .allows | .isSubject | .deemed | .applies | .isExempt | .isExcluded | .isLiable => .affirm
  | .shallNotLaw | .mustNotLaw | .isNotSubject | .notDeemed | .doesNotApply | .isNotExempt | .notLiable => .deny
-- Do not negate an already negative verb. A subject starting
-- with No (e.g., no deduction shall be allowed) is never
-- converted into an affirmative duty for a positive subject.
inductive SubjectLead where | plain | noCapital | noLower
  deriving Repr,DecidableEq,FromJson,ToJson
def SubjectLead.text : SubjectLead → String
  | .plain => "" | .noCapital => "No " | .noLower => "no "
def force (s : SubjectLead) (m : Cue) : Option Force :=
  if s = .plain then some m.force else
  match m with
  | .shall | .may | .isAuthorized | .isPermitted => some .forbid
  | .shallBeRequired | .isRequired | .areRequired => some .excuse
  | .shallLaw | .isSubject | .isLiable | .isExempt | .isExcluded | .deemed => some .deny
  | _ => none

inductive Place where | none | lead | tail
  deriving Repr,DecidableEq,FromJson,ToJson
inductive Guard where
  | plain | ifLead | unlessLead | inCase | whenLead | wheneverLead
  | whereLead | purposes | thePurposes | subjectTo | exceptLead | ifTail
  | onlyIf | exactly | unlessTail | exceptTail
  deriving Repr,DecidableEq,FromJson,ToJson
def Guard.text : Guard → String
  | .plain => ""
  | .ifLead => "If "
  | .unlessLead => "Unless "
  | .inCase => "In the case of "
  | .whenLead => "When "
  | .wheneverLead => "Whenever "
  | .whereLead => "Where "
  | .purposes => "For purposes of "
  | .thePurposes => "For the purposes of "
  | .subjectTo => "Subject to "
  | .exceptLead => "Except "
  | .ifTail => " if "
  | .onlyIf => " only if "
  | .exactly => " if and only if "
  | .unlessTail => " unless "
  | .exceptTail => ", except "
def Guard.link : Guard → Conditional.Link
  | .plain | .ifLead | .inCase | .whenLead | .wheneverLead | .whereLead | .purposes | .thePurposes | .subjectTo | .ifTail => .sufficient
  | .unlessLead | .exceptLead | .unlessTail | .exceptTail => .unlessCondition
  | .onlyIf => .necessary
  | .exactly => .equivalent
def Guard.place : Guard → Place
  | .plain => .none
  | .ifLead | .unlessLead | .inCase | .whenLead | .wheneverLead | .whereLead | .purposes | .thePurposes | .subjectTo | .exceptLead => .lead
  | .ifTail | .onlyIf | .exactly | .unlessTail | .exceptTail => .tail
end TaxLaw.Norms
