import TaxLaw.WaterRecords
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Participant ElectionReturn EdgeState madeElection votesYes wholeElection mayStart terminate)
deriving instance Repr,ToJson,FromJson for ElectionReturn, Participant
deriving instance FromJson for EdgeState

/-- One election per apportioning trade. Parent items require the
    §25105(e),(f) constructive vote test. Alternate signatures refer
    only to the timely notification with authority to bind. -/
structure NoticeOfElection where
  taxpayer : Participant
  parentVotes : California.Enterprise.Factor
  deriving Repr,ToJson,FromJson

def contestant (p : NoticeOfElection) : Participant :=
   {p.taxpayer with itemsOnElectingParentTimelyOriginal :=
      p.taxpayer.itemsOnElectingParentTimelyOriginal && 2*p.parentVotes.here>p.parentVotes.total}

def signedElection (r : ElectionReturn) :=
    r.timelyOriginal ∧ r.consistentComputation ∧ (r.form ∨ r.acceptedAlternateEvidence)

def acceptsEdge (p : NoticeOfElection) :=
  let t := p.taxpayer
  (t.itemsOnElectingParentTimelyOriginal ∧ p.parentVotes.total<2*p.parentVotes.here) ∨
   t.itemsOnElectingTimelyOriginalWithBindingSignature ∨
   (∃ r,t.ownReturn=some r ∧ signedElection r) ∨
   (t.ownReturn=none ∧ ∃ r,t.includedGroupReturn=some r ∧ signedElection r)

theorem separate_overrides_group (p : NoticeOfElection) : votesYes (contestant p) ↔ acceptsEdge p := by
   cases r : p.taxpayer.ownReturn <;> cases h : p.taxpayer.includedGroupReturn <;>
      simp [votesYes,contestant,acceptsEdge,signedElection,madeElection,r,h,and_assoc,or_assoc]

def electingGroup (ns : List NoticeOfElection) : Option Bool :=
  if ns.all fun n => Multistate.validShare n.parentVotes then
     some (wholeElection (ns.map contestant)) else none

theorem every_taxpaying_member (ns : List NoticeOfElection) (v : Bool) :
    electingGroup ns=some v ↔ (∀ x∈ns, Multistate.validShare x.parentVotes) ∧
      (v ↔ (∃ p∈ns,p.taxpayer.subjectAtElection) ∧
        ∀ p∈ns,p.taxpayer.subjectAtElection → acceptsEdge p) := by
   simp [electingGroup]
   rw [Bool.eq_iff_iff (b:=v)]
   simp [wholeElection,separate_overrides_group]
   simp [contestant];grind

structure JoinEdge where
  validElection : Bool
  becameTaxableLater : Bool
  reportingMember : Bool
  foreignUnitarySolely23101b : Bool
  laterYear : Nat
  deriving Repr,ToJson,FromJson

def deemedWithGroup (x : JoinEdge) :=
   x.validElection && x.becameTaxableLater &&
    (x.reportingMember || (x.foreignUnitarySolely23101b && x.laterYear≥2021))

theorem later_nexus (x : JoinEdge) (v : Bool) :
   some (deemedWithGroup x)=some v ↔ (v ↔ x.validElection ∧ x.becameTaxableLater ∧
      (x.reportingMember ∨ (x.foreignUnitarySolely23101b ∧ 2021≤x.laterYear))) := by
   rw [Option.some.injEq,Bool.eq_iff_iff];simp [deemedWithGroup,and_assoc,iff_comm]

structure ElectAgain where
   year : Nat
   month : Nat
   former : EdgeState
   members : List NoticeOfElection
   boardGoodCauseWaiver : Bool
   deriving Repr,ToJson,FromJson

def requestStart (x : ElectAgain) : Option EdgeState :=
   if x.year<2003 then none else
   (electingGroup x.members).map fun yes =>
      if yes && mayStart x.former x.month x.boardGoodCauseWaiver false then
        .current x.month else x.former

def voluntaryStart (x : ElectAgain) : Prop :=
  x.former=.noElection ∨ (∃ m,x.former=.voluntaryEnd m ∧
    (x.month≥m+84 ∨ x.boardGoodCauseWaiver))

theorem blocked_after_voluntary_end (x : ElectAgain) (v : EdgeState) :
   requestStart x=some v ↔ 2003≤x.year ∧ ∃ yes,electingGroup x.members=some yes ∧
    ((yes ∧ voluntaryStart x ∧ v=.current x.month) ∨
     ((¬yes ∨ ¬voluntaryStart x) ∧ v=x.former)) := by
   cases s : x.former <;> simp [requestStart,Option.map_eq_some_iff,voluntaryStart,mayStart,s] <;> grind

def parentElection (points : Nat) : List NoticeOfElection :=
   let y := ElectionReturn.mk true true true false
   let n := ElectionReturn.mk true true false false
   [⟨⟨true,some y,none,false,false⟩,⟨0,1⟩⟩,
    ⟨⟨true,some n,some y,true,false⟩,⟨points,10000⟩⟩]
end TaxLaw.CompanyGroupLaw
