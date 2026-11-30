import TaxLaw.SingleArticleOutcomes

namespace TaxLaw.SingleDecisionsLaw
open Lean Incorporation
open CodeConstructionLaw (Plan Judgments)

deriving instance FromJson for Incorporation.Regime
deriving instance Repr, ToJson, FromJson for StateLiability.Transaction,
  StateLiability.EvidenceOfSale, LocalReading.Use
deriving instance Repr, ToJson for StateLiability.Burden

/-- Submit the location within the IRC, the edition actually checked and
    whether a more specific rule governs this transaction. -/
structure ReferenceFacts where
  system : Regime
  sectionNumber : String
  labels : List String
  path : List String
  confirmedEdition : Option Nat
  anotherRuleControls : Option Bool
  deriving Repr, ToJson, FromJson

def ReferenceFacts.address (x : ReferenceFacts) : Address :=
  ⟨x.sectionNumber,x.labels,x.path⟩

-- When an entire provision is disallowed, a request about a subdivision
-- must also check the disallowance at its parent. Sibling addresses stay
-- distinct. This catalog contains only unconditional direct exclusions.
def governingAddress (target : Exclusion.Place) (q : Address) : Address :=
  let parts := target.parts.map (·.label)
  if target.sectionNo == q.number && q.labels.take parts.length == parts then
    {q with labels := parts}
  else q

theorem descendants (target : Exclusion.Place) (q : Address)
    (number : target.sectionNo = q.number)
    (ancestor : q.labels.take target.parts.length = target.parts.map (·.label)) :
    (governingAddress target q).key = target.key := by
  simp [governingAddress,number,ancestor,Address.key,Exclusion.Place.key,List.map_map,Function.comp_def]

def ReferenceFacts.context (x : ReferenceFacts) (s : Directive) : Context :=
  let a := match s with
    | .adopt _ => x.address
    | .deny _ n => governingAddress n.rule.destination x.address
  ⟨x.system,a,x.confirmedEdition,fun _ => true,fun _ _ => false,fun _ => x.anotherRuleControls⟩

def directiveReading (s : Directive) : LocalReading.Reading :=
  ⟨⟨Context,Incorporation.Effect,(fun x => applies s x),(fun x => exception s x),
    (fun _ => .outside),ordinary s,(fun _ => .yields)⟩,evaluate s,branches s⟩

theorem priority_review (s : Directive) (x : ReferenceFacts)
    (active : applies s (x.context s)) (u : x.anotherRuleControls = none) :
    evaluate s (x.context s) = .reviewPriority := by
  rw [evaluate,if_pos active]
  cases s <;> simp [exception,ordinary,ReferenceFacts.context,u]

inductive LocalResult where
  | baseMillionthsOfCent (value : Nat)
  | burden (v : StateLiability.Burden)
  | qualifies (v : Bool)
  | reference (v : Incorporation.Effect)
  deriving Repr, ToJson, DecidableEq

end TaxLaw.SingleDecisionsLaw
