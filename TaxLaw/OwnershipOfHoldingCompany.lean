import TaxLaw.CorporateYearWithConsent
import TaxLaw.DividendDeductionScreens
import TaxLaw.HoldingGroupIncome

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive OwnerKind542 where
  | person | plan401 | fund501c17 | organization509a | trustPortion642c | other
  deriving Repr, FromJson, ToJson, DecidableEq
inductive Test544 where
  | concentrated | namedPerformer | shareholderUse | copyrightAny | copyrightOverTen
  deriving Repr, FromJson, ToJson, DecidableEq
structure OwnershipLink where
  sourceID : Nat
  claimantID : Nat
  kin : Related.Kin
  partner : Bool
  deriving Repr, FromJson, ToJson

-- Partition the register into disjoint pieces, splitting at option
-- boundaries and beneficial interests. Units may be made arbitrarily
-- small but must be common to every entry in a snapshot. The terminal
-- owner and option holders incorporate indirect and chained holdings.
structure BeneficialPiece where
  valueBeforePassThrough : Nat
  entityFractions : List (Nat × Nat) := []
  holderID : Option Nat
  optionOwners : List Nat := []
  convertibleOn : Option Date := none
  deriving Repr, FromJson, ToJson
def tracedValue (p : BeneficialPiece) :=
  let amount := p.entityFractions.foldl (fun (s : Nat × Nat) (f : Nat × Nat) =>
    (s.1*f.1,s.2*f.2)) (p.valueBeforePassThrough,1)
  amount
def pieceValue (p : BeneficialPiece) := (tracedValue p).1/(tracedValue p).2
def validPiece (p : BeneficialPiece) :=
  p.entityFractions.all (fun t => t.2 > 0 && t.1 ≤ t.2) &&
    (tracedValue p).1 % (tracedValue p).2 == 0 && p.convertibleOn.all (·.valid)
def atCutoff (d : Option Date) (p : BeneficialPiece) :=
  p.convertibleOn.all (fun day => d.any (fun cutoff => day.stamp ≤ cutoff.stamp))
structure HoldingSnapshot where
  asOf : Date
  persons : List (Nat × OwnerKind542)
  blocks : List BeneficialPiece
  links : List OwnershipLink
  outstandingValueIncludingConvertibles : Nat
  deriving Repr, FromJson, ToJson
def snapshotValid (s : HoldingSnapshot) :=
  let ids := s.persons.map Prod.fst
  s.asOf.valid && !ids.isEmpty && ids.eraseDups.length == ids.length && s.blocks.all validPiece &&
    ((s.blocks.filter (atCutoff none)).map pieceValue).sum > 0 &&
    (s.blocks.map pieceValue).sum == s.outstandingValueIncludingConvertibles
def originFor (s : HoldingSnapshot) (b : BeneficialPiece) (id : Nat) (adverse : Bool) : Option HeldCompany.Origin :=
  if b.holderID == some id then some (if b.entityFractions.isEmpty then .actual else .throughEntity)
  else
    let relative := s.links.any (fun a =>
      (b.holderID == some a.sourceID || b.optionOwners.contains a.sourceID) &&
      a.claimantID == id && (Related.family a.kin || a.partner))
    HeldCompany.acquiredAs adverse relative (b.optionOwners.contains id)
def captured (s : HoldingSnapshot) (adverse : Bool) (b : BeneficialPiece) :=
  s.persons.any (fun i => (originFor s b i.1 adverse).isSome)
def sufficientHoldings (why : Test544) (s : HoldingSnapshot) (held total : Nat) :=
  total > 0 && match why with
    | .concentrated => s.persons.length ≤ 5 && s.persons.all (fun p => p.2 != .other) && 2*held > total
    | .namedPerformer | .shareholderUse => s.persons.length == 1 && 4*held ≥ total
    | .copyrightOverTen => s.persons.length == 1 && 10*held > total
    | .copyrightAny => s.persons.length == 1 && held > 0
structure CompanyWitness where
  asOf : Date
  constructive : Bool
  throughConversion : Option Date
  held : Nat
  total : Nat
  deriving Repr, ToJson, DecidableEq
def groupEvidence (s : HoldingSnapshot) (adverse : Bool) (throughDate : Option Date) :=
  let blocks := s.blocks.filter (atCutoff throughDate)
  let yes := ((blocks.filter (captured s adverse)).map pieceValue).sum
  let no := ((blocks.filter (fun b => !captured s adverse b)).map pieceValue).sum
  CompanyWitness.mk s.asOf adverse throughDate yes (yes+no)
theorem overlapping_block_once (s : HoldingSnapshot) (a : Bool) (d : Option Date) :
    (groupEvidence s a d).held ≤ (groupEvidence s a d).total := by
  simp only [groupEvidence]; omega

def qualifyingEvidence (t : Test544) (s : HoldingSnapshot) (adverse : Bool) (day : Option Date) :=
  let w := groupEvidence s adverse day
  if sufficientHoldings t s w.held w.total then some w else none
def witness544 (t : Test544) (s : HoldingSnapshot) (adverse : Bool) : Option CompanyWitness :=
  qualifyingEvidence t s false none <|> do
    guard adverse
    qualifyingEvidence t s true none <|>
      (s.blocks.filterMap (·.convertibleOn)).findSome? (fun d => qualifyingEvidence t s true (some d))

-- Positive evidence uses a contemporaneous coalition. A negative
-- conclusion requires completeness over dates and coalitions.
structure OwnershipReview where
  purpose : Test544
  opens : Date
  closes : Date
  lastHalfBegins : Date
  snapshots : List HoldingSnapshot
  adverseIncomeEffect : Bool
  valuationsDisjointGroupsAndDateRulesEstablished : Bool
  negativeSearchComplete : Bool
  deriving Repr, FromJson, ToJson
def applicableSnapshot (x : OwnershipReview) (s : HoldingSnapshot) :=
  x.purpose != .concentrated || x.lastHalfBegins.stamp ≤ s.asOf.stamp
def registerReady (x : OwnershipReview) :=
  x.valuationsDisjointGroupsAndDateRulesEstablished && x.opens.valid && x.closes.valid && x.lastHalfBegins.valid &&
    x.opens.stamp ≤ x.lastHalfBegins.stamp && x.lastHalfBegins.stamp ≤ x.closes.stamp &&
    (x.opens.stamp != 20250101 || x.closes.stamp != 20251231 || x.lastHalfBegins.stamp == 20250701) &&
    x.snapshots.all (fun s => snapshotValid s && x.opens.stamp ≤ s.asOf.stamp && s.asOf.stamp ≤ x.closes.stamp)
def firstWitness (x : OwnershipReview) :=
  let relevant := x.snapshots.filter (applicableSnapshot x)
  relevant.findSome? (fun s => witness544 x.purpose s false) <|>
    relevant.findSome? (fun s => witness544 x.purpose s x.adverseIncomeEffect)
def conclusion544 (x : OwnershipReview) : Option Bool :=
  if !registerReady x then none
  else if (firstWitness x).isSome then some true
  else if x.negativeSearchComplete then some false else none
theorem date_prefix_closed (last : Date) (a b : BeneficialPiece) (t u : Date)
    (aDate : a.convertibleOn = some t) (bDate : b.convertibleOn = some u)
    (earlier : u.stamp ≤ t.stamp) (included : atCutoff (some last) a) :
    atCutoff (some last) b := by
  simp only [atCutoff,aDate,bDate,Option.all,Option.any,decide_eq_true_eq] at *
  omega

def optionBlock : BeneficialPiece :=
  ⟨2000,[(1,2)],some 6,[1],none⟩
def fiveAtTime (early : Bool) : HoldingSnapshot :=
  let blocks := (List.range 5).map (fun i => BeneficialPiece.mk 1000 [] (some (i+1)) [] none)
  let more : BeneficialPiece := ⟨4000,[],none,[],none⟩
  let date : Date := if early then ⟨2025,6,30⟩ else ⟨2025,7,1⟩
  ⟨date,[(1,.person),(2,.person),(3,.plan401),(4,.person),(5,.trustPortion642c)],
    blocks ++ [optionBlock,more],[⟨6,1,.halfSibling,false⟩,⟨1,2,.spouse,false⟩,⟨2,7,.sibling,false⟩],10000⟩
def registerExample (early : Bool) : OwnershipReview :=
  ⟨.concentrated,⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2025,7,1⟩,[fiveAtTime early],true,true,true⟩
theorem option_and_kin :
    originFor (fiveAtTime false) optionBlock 1 true = some .optionRight ∧
    originFor (fiveAtTime false) optionBlock 2 true = some .familyOrPartner ∧
    originFor (fiveAtTime false) optionBlock 7 true = none ∧
    ((firstWitness (registerExample false)).map (·.held)) = some 6000 ∧
    conclusion544 (registerExample true) = some false ∧
    conclusion544 {registerExample false with adverseIncomeEffect := false} = some false := by decide +kernel

def convertibleClasses (simultaneous : Bool) : HoldingSnapshot :=
  let s := fiveAtTime false
  let first : Date := ⟨2027,1,1⟩
  let last : Date := if simultaneous then first else ⟨2028,1,1⟩
  {s with
    blocks := s.blocks.take 5 ++ [⟨5000,[],none,[],none⟩,⟨1000,[],some 1,[],some first⟩,
                                   ⟨1000,[],none,[],some last⟩]
    outstandingValueIncludingConvertibles := 12000}
theorem same_date_classes_together :
    witness544 .concentrated (convertibleClasses true) true = none ∧
    (witness544 .concentrated (convertibleClasses false) true).map (fun w => (w.held,w.total))
      = some (6000,11000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
