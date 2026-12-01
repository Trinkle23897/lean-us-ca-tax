import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


structure TaxBallot where
  adopted : Date
  election : Date
  operative : Date
  deriving Repr, ToJson, FromJson

def quarterStart (d : Date) := d.day == 1 && (d.month - 1)%3 == 0

def opensInTime (ref d : Date) : Bool :=
  quarterStart d && Home.ordinal d > Home.ordinal ref + 110

def openQuarter (ref d : Date) : Prop :=
  Home.ordinal ref + 111 ≤ Home.ordinal d ∧ (d.month-1)%3 = 0 ∧ d.day = 1

theorem quarter_agrees (ref d : Date) : opensInTime ref d ↔ openQuarter ref d := by
  simp [opensInTime,quarterStart,openQuarter]; grind

def ballotDates (b : TaxBallot) : Bool :=
  b.adopted.valid && b.election.valid && b.operative.valid

def transition (b : TaxBallot) : Bool :=
  b.election.year < 2026 && b.operative.year ≥ 2026 &&
    opensInTime b.election b.operative != opensInTime b.adopted b.operative

def dateCheck := "Verify §7265 dates and the transition between adoption and election rules."

def quarterRun (b : TaxBallot) : Outcome Bool :=
  recordWhen (b.operative.year ≥ 2025) (ballotDates b && !transition b) dateCheck
    (opensInTime (if b.operative.year == 2025 then b.adopted else b.election) b.operative)

def quarterLaw (b : TaxBallot) : Outcome Bool → Prop :=
  recordLaw (b.operative.year ≥ 2025) (¬transition b ∧ ballotDates b) dateCheck fun allowed =>
    allowed ↔ (b.operative.year = 2025 ∧ openQuarter b.adopted b.operative) ∨
      (b.operative.year ≠ 2025 ∧ openQuarter b.election b.operative)

theorem opening_agrees (b : TaxBallot) (y : Outcome Bool) :
    quarterRun b = y ↔ quarterLaw b y := by
  apply record_agrees
  · simp
  · simp [and_comm]
  · intro a
    rw [bool_equivalence _ a,quarter_agrees]
    grind

def ballotTiming : Rule := rule quarterLaw quarterRun opening_agrees
  ⟨⟨2025,2,1⟩,⟨2025,3,1⟩,⟨2025,7,1⟩⟩

inductive PurposeLimit where
  | either | countyPrograms | transit106060
  deriving Repr, DecidableEq

structure LocalGrant where
  agency : String
  maxThousandthsPercent : Nat
  firstElection : Nat
  lastApproval : Nat
  purpose : PurposeLimit
  repealIfNone : Bool

structure OrdinanceFacts where
  agency : String
  asOf : Date
  ballot : TaxBallot
  boardMembers : Nat
  boardYes : Nat
  boardMinimumByLocalLaw : Nat
  votesCast : Nat
  votesYes : Nat
  specialTax : Bool
  supportsCountywidePrograms : Bool
  supportsDistrictTransport : Bool
  rateThousandthsPercent : Nat
  otherCountableRateThousandthsPercent : Nat
  deriving Repr, ToJson, FromJson

structure LocalRate where
  ordinanceApprovedForException : Bool
  conditionalRepealReached : Bool
  operativeOutsideCombinedCap : Bool
  extraRateThousandthsPercent : Nat
  deriving Repr, DecidableEq, ToJson

def votePasses (g : LocalGrant) (x : OrdinanceFacts) : Bool :=
  x.boardYes ≥ x.boardMinimumByLocalLaw && x.votesCast > 0 &&
  (if x.specialTax then 3*x.votesYes ≥ 2*x.votesCast else 2*x.votesYes > x.votesCast) &&
  (g.purpose != .countyPrograms || x.supportsCountywidePrograms) &&
  (g.purpose != .transit106060 ||
    (x.specialTax && x.supportsDistrictTransport && 3*x.boardYes ≥ 2*x.boardMembers))

def voteRequired (g : LocalGrant) (x : OrdinanceFacts) : Prop :=
  (g.purpose = .transit106060 → 2*x.boardMembers ≤ 3*x.boardYes ∧ x.supportsDistrictTransport ∧ x.specialTax) ∧
  (g.purpose = .countyPrograms → x.supportsCountywidePrograms) ∧
  x.boardMinimumByLocalLaw ≤ x.boardYes ∧ 0 < x.votesCast ∧
  ((x.specialTax ∧ 2*x.votesCast ≤ 3*x.votesYes) ∨ (¬x.specialTax ∧ x.votesCast < 2*x.votesYes))

theorem vote_agrees (g : LocalGrant) (x : OrdinanceFacts) :
    votePasses g x ↔ voteRequired g x := by
  simp [votePasses,voteRequired]; grind

def approvedLocally (g : LocalGrant) (x : OrdinanceFacts) : Bool :=
  votePasses g x && g.firstElection ≤ x.ballot.election.stamp && x.ballot.election.stamp ≤ g.lastApproval &&
  x.ballot.election.stamp ≤ x.asOf.stamp && x.rateThousandthsPercent > 0 &&
  x.rateThousandthsPercent ≤ g.maxThousandthsPercent

def approvedOrdinance (g : LocalGrant) (x : OrdinanceFacts) : Prop :=
  0 < x.rateThousandthsPercent ∧ x.rateThousandthsPercent ≤ g.maxThousandthsPercent ∧ voteRequired g x ∧
  g.firstElection ≤ x.ballot.election.stamp ∧ x.ballot.election.stamp ≤ x.asOf.stamp ∧
  x.ballot.election.stamp ≤ g.lastApproval

theorem approval_agrees (g : LocalGrant) (x : OrdinanceFacts) :
    approvedLocally g x ↔ approvedOrdinance g x := by
  simp [approvedLocally,approvedOrdinance,vote_agrees]; grind

def localEffect (g : LocalGrant) (x : OrdinanceFacts) : LocalRate :=
  let approved := approvedLocally g x
  let start := x.ballot.operative
  let active := approved && start.stamp ≤ x.asOf.stamp && opensInTime x.ballot.election start
  ⟨approved,!approved && g.repealIfNone && g.lastApproval ≤ x.asOf.stamp,active,
    if active then x.rateThousandthsPercent else 0⟩

def permittedRate (g : LocalGrant) (x : OrdinanceFacts) (r : LocalRate) : Prop :=
  (r.ordinanceApprovedForException ↔ approvedOrdinance g x) ∧
  (r.conditionalRepealReached ↔ g.lastApproval ≤ x.asOf.stamp ∧ g.repealIfNone ∧
    ¬r.ordinanceApprovedForException) ∧
  (r.operativeOutsideCombinedCap ↔ openQuarter x.ballot.election x.ballot.operative ∧
    x.ballot.operative.stamp ≤ x.asOf.stamp ∧ r.ordinanceApprovedForException) ∧
  r.extraRateThousandthsPercent = if r.operativeOutsideCombinedCap then x.rateThousandthsPercent else 0

theorem rate_agrees (g : LocalGrant) (x : OrdinanceFacts) (r : LocalRate) :
    localEffect g x = r ↔ permittedRate g x r := by
  rcases r with ⟨a,d,o,t⟩
  unfold localEffect permittedRate
  simp only [LocalRate.mk.injEq,←approval_agrees,←quarter_agrees]
  rw [bool_equivalence _ a,bool_equivalence _ d,bool_equivalence _ o]
  simp
  grind

def ordinanceFacts (x : OrdinanceFacts) : Bool :=
  x.asOf.valid && ballotDates x.ballot && x.ballot.adopted.stamp ≤ x.ballot.election.stamp &&
    x.boardYes ≤ x.boardMembers && 0 < x.boardMinimumByLocalLaw && x.boardMinimumByLocalLaw ≤ x.boardMembers &&
    x.votesYes ≤ x.votesCast

def ordinanceRun (g : LocalGrant) (x : OrdinanceFacts) : Outcome LocalRate :=
  recordWhen (g.agency == x.agency && x.otherCountableRateThousandthsPercent+x.rateThousandthsPercent > 2000)
    (ordinanceFacts x) "Supply the dates, council threshold, and voting record." (localEffect g x)

def ordinanceLaw (g : LocalGrant) (x : OrdinanceFacts) : Outcome LocalRate → Prop :=
  recordLaw (2000 < x.rateThousandthsPercent+x.otherCountableRateThousandthsPercent ∧ x.agency = g.agency)
    (ordinanceFacts x) "Supply the dates, council threshold, and voting record." (permittedRate g x)

theorem ordinance_agrees (g : LocalGrant) (x : OrdinanceFacts) (y : Outcome LocalRate) :
    ordinanceRun g x = y ↔ ordinanceLaw g x y := by
  apply record_agrees
  · simp; grind
  · rfl
  · exact rate_agrees g x

def proposedLocal (g : LocalGrant) : OrdinanceFacts :=
  ⟨g.agency,⟨2025,12,31⟩,⟨⟨2026,7,15⟩,⟨2026,11,3⟩,⟨2027,4,1⟩⟩,
    9,6,6,300,200,true,true,true,g.maxThousandthsPercent,2000⟩

theorem no_early_rate (g : LocalGrant) (x : OrdinanceFacts)
    (early : x.asOf.stamp < g.firstElection) :
    (localEffect g x).extraRateThousandthsPercent = 0 := by
  have h : approvedLocally g x = false := by
    simp [approvedLocally]
    grind
  simp [localEffect,h]

def ordinance (g : LocalGrant) : Rule :=
  rule (ordinanceLaw g) (ordinanceRun g) (ordinance_agrees g) (proposedLocal g)

def transitCounty : LocalGrant := ⟨"Monterey-Salinas",250,20260101,20350101,.transit106060,true⟩

theorem authorization_and_votes :
    ordinanceRun transitCounty (proposedLocal transitCounty) = .ordinary ⟨false,false,false,0⟩ ∧
    ordinanceRun transitCounty {(proposedLocal transitCounty) with asOf := ⟨2027,4,1⟩} =
      .ordinary ⟨true,false,true,250⟩ ∧
    ordinanceRun transitCounty {(proposedLocal transitCounty) with boardYes := 5,asOf := ⟨2035,1,1⟩} =
      .ordinary ⟨false,true,false,0⟩ ∧
    opensInTime ⟨2026,6,13⟩ ⟨2026,10,1⟩ = false ∧
    opensInTime ⟨2026,6,12⟩ ⟨2026,10,1⟩ = true := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
