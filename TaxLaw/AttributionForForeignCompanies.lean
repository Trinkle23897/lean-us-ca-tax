import TaxLaw.ForeignCompanyClosingMonth
import TaxLaw.ForeignOwner

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open Markets (Fraction)
open Overseas (Equity)
inductive SpecialJurisdiction where
  | puertoRico | guamSamoaMarianas | elsewhere
  deriving DecidableEq, Repr, ToJson, FromJson
structure OwnershipStatus where
  companyJurisdiction : SpecialJurisdiction := .elsewhere
  individualBonaFideResidentForException : Bool := false
  dividendFromPuertoRico : Bool := false
  islandSourceOrConnectedThreeYears : Fraction := ⟨0,1⟩
  activeBusinessInIslands : Fraction := ⟨0,1⟩
  generallyUSPerson : Bool := true
  -- Aggregates are unions of holdings of qualifying shareholders
  -- after the possession rules, ignoring duplicate attribution.
  dailyUnion : List Equity
  uncoveredPremiumShare : Fraction := ⟨0,1⟩
  completeDisjointDailyHoldingsAndRiskClasses : Bool
  deriving Repr, ToJson, FromJson
def islandIncome (q : OwnershipStatus) :=
  let f := q.islandSourceOrConnectedThreeYears
  let g := q.activeBusinessInIslands
  5*f.owned ≥ 4*f.total && 2*g.owned ≥ g.total
def personForCFC (q : OwnershipStatus) :=
  let excluded := match q.companyJurisdiction with
  | .puertoRico => q.dividendFromPuertoRico
  | .guamSamoaMarianas => islandIncome q
  | .elsewhere => false
  q.generallyUSPerson && !(q.individualBonaFideResidentForException && excluded)
def controlledStatusReady (q : OwnershipStatus) :=
  q.completeDisjointDailyHoldingsAndRiskClasses && q.uncoveredPremiumShare.valid &&
    q.islandSourceOrConnectedThreeYears.valid && q.activeBusinessInIslands.valid &&
    !q.dailyUnion.isEmpty && q.dailyUnion.all Overseas.shareOK
def classification957 (q : OwnershipStatus) : Option (Bool × Bool × Bool) := do
  guard (controlledStatusReady q)
  let standard := q.dailyUnion.any Overseas.controlled
  let insurance := standard || q.dailyUnion.any (Overseas.specialPremiums · q.uncoveredPremiumShare)
  return (personForCFC q,standard,insurance)
def controlled957Rows (q : OwnershipStatus) : List Finding :=
  let ok := controlledStatusReady q
  let c := (classification957 q).getD (false,false,false)
  let islands := ok && q.companyJurisdiction == .guamSamoaMarianas
  let ratio := fun (u : Fraction) => ratioIf islands u.owned u.total
  [instructionIf (ok && c.2.1) "Controlled foreign corporation." ++
    reviewIf (!ok) "Verify the daily union of qualifying shareholders and special insurance tests.",
   countIf ok (q.dailyUnion.filter (fun x => 2*x.vote.owned > x.vote.total)).length,
   countIf ok (q.dailyUnion.filter (fun x => 2*x.value.owned > x.value.total)).length,
   countIf ok (q.dailyUnion.filter Overseas.controlled).length,
   instructionIf (ok && c.2.2) "Include §953(a) insurance income." ++
     ratioIf ok q.uncoveredPremiumShare.owned q.uncoveredPremiumShare.total,
   instructionIf (ok && c.1) "United States person for this corporation.",
   instructionIf (ok && !c.1 && q.companyJurisdiction == .puertoRico && q.generallyUSPerson) "Puerto Rico exception.",
   instructionIf islands "Apply possession-source and business tests.",
   ratio q.islandSourceOrConnectedThreeYears,ratio q.activeBusinessInIslands,
   instructionIf (islands && !c.1 && q.generallyUSPerson) "Possession resident excluded.",
   instructionIf islands "Include predecessor history and verify active business under the regulations."]

-- A single voting class. Each indirect block passes through one
-- foreign corporation. Family and downward blocks are incremental.
structure AttributionBlocks where
  begins : Date
  direct : Fraction
  throughCompany : Fraction
  companyOwns : Fraction
  additionalFromNonresidentFamily : Fraction
  additionalDownFromNonUS : Fraction
  exceptionForDomesticStock956c2 : Bool := false
  mutualVotingCertificate : Bool := false
  usSubject : Bool := true
  ordinaryGroupControlWithOtherShareholders : Bool := false
  noDuplicateBlocksOrOtherAttribution : Bool
  deriving Repr, ToJson, FromJson
def unionFraction (a b : Fraction) : Fraction :=
  ⟨a.owned*b.total+b.owned*a.total,a.total*b.total⟩
def asEquity (q : Fraction) : Equity := ⟨q,q⟩
def directIndirect (x : AttributionBlocks) :=
  unionFraction x.direct (Overseas.chain [x.throughCompany,x.companyOwns])
def attributedShare (x : AttributionBlocks) (down : Bool) :=
  let parent := x.throughCompany
  let issued := x.companyOwns
  let allVotes := 10*parent.owned ≥ parent.total && 2*issued.owned > issued.total
  let subsidiary := if allVotes then parent else Overseas.chain [parent,issued]
  let first := unionFraction x.direct subsidiary
  let upward := if x.exceptionForDomesticStock956c2 then unionFraction first x.additionalFromNonresidentFamily else first
  if down then unionFraction upward x.additionalDownFromNonUS else upward
def normalShare (x : AttributionBlocks) :=
  attributedShare x (Overseas.ordinaryDownward x.begins x.exceptionForDomesticStock956c2)
def attributionComplete (x : AttributionBlocks) :=
  x.noDuplicateBlocksOrOtherAttribution && x.begins.valid && (x.begins.year == 2025 || x.begins.year == 2026) &&
   [x.direct,x.throughCompany,x.companyOwns,x.additionalFromNonresidentFamily,x.additionalDownFromNonUS,
     directIndirect x,normalShare x,attributedShare x true].all Fraction.valid
def special951B (x : AttributionBlocks) :=
  let normal := x.ordinaryGroupControlWithOtherShareholders || (x.usSubject && Overseas.controlled (asEquity (normalShare x)))
  attributionComplete x && !x.exceptionForDomesticStock956c2 &&
    Overseas.foreignControlled x.begins x.usSubject normal (asEquity (attributedShare x true))
def fractionFinding (ok : Bool) (x : Fraction) := ratioIf ok x.owned x.total
def ownership958Rows (x : AttributionBlocks) : List Finding :=
  let ok := attributionComplete x
  let f := fractionFinding ok
  let domestic := x.exceptionForDomesticStock956c2
  [f (directIndirect x) ++ reviewIf (!ok) "Verify nonoverlapping shares after indirect and constructive attribution.",
   f x.direct,f (Overseas.chain [x.throughCompany,x.companyOwns]),
   f x.throughCompany ++ f x.companyOwns,
   instructionIf x.mutualVotingCertificate "Count the voting certificate as stock.",
   f (normalShare x),
   fractionFinding (ok && !domestic) x.additionalFromNonresidentFamily ++
     instructionIf (!domestic) "Exclude the qualifying nonresident family block.",
   instructionIf (ok && Overseas.controlled (asEquity x.companyOwns)) "Entity deemed to own all voting stock for §318(a)(2).",
   instructionIf (ok && Overseas.ownsTenth (asEquity x.throughCompany)) "Corporate attribution threshold met.",
   instructionIf (ok && !Overseas.ordinaryDownward x.begins domestic) "Disallow downward attribution from non-U.S. owners." ++
     instructionIf (ok && x.begins.year == 2025) "§958(b)(4) restoration begins in later years.",
   instructionIf (ok && domestic) "Disregard the nonresident exclusions for domestic stock under §956(c)(2)."]
end TaxLaw.CorporateEarningsLaw
