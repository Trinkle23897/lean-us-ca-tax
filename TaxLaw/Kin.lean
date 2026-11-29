import California.Combined
import California.Year

namespace TaxLaw.Kin
open TaxCode.Individual Lean
open California (Date)

/-! §§152, 24, 32 and 21. Optional derivation from facts for a common
    full-year domestic case. Unmarried candidates alive the entire year,
    US citizens or resident aliens. Days include legally counted absences.
    No multiple support agreements, kidnapping or claims by a dependent.
    The two jurisdictions must have the same resolution of competing claims.
    No names or actual identifying numbers are needed. -/

inductive Relation where
  | sonDaughter | step | eligibleFoster | sibling | descendantOfChildOrSibling
  | ownParent | listedRelative | lawfulHouseholdMember | other
  deriving DecidableEq, Repr, FromJson, ToJson

def childLink : Relation → Bool
  | .sonDaughter | .step | .eligibleFoster | .sibling | .descendantOfChildOrSibling => true
  | _ => false

inductive Identification where
  | employmentSSN | issuedOnDeadline | benefitsSSN | itin | atin
  deriving DecidableEq, Repr, ToJson, FromJson

-- All five numbers here are timely, on the return and valid in their
-- stated category. EmploymentSSN is issued strictly BEFORE the return
-- deadline including extensions. The SSA also issues non-work numbers.
def Identification.works32 (id : Identification) : Bool :=
  id == .employmentSSN || id == .issuedOnDeadline

def Identification.accepted3514 (id : Identification) := id != .atin

/-- A custody release requires all statutory conditions, even when
    signed. The same form cannot transfer EIC or dependent care. -/
structure Release where
  receiving : Bool
  separatedUnder152e : Bool
  parentSupport : Nat
  custodyDays : Nat
  signedUnrevokedAndAttached : Bool
  deriving Repr, ToJson, FromJson

inductive Competition where
  | uncontested
  | parentAgainstParent (myNights otherNights : Nat) (otherAGI : Int)
  | parentAgainstNonparent
  | nonparents (highestOtherAGI : Int)
  | eligibleParentsDecline (highestParentAGI : Int)
  deriving Repr, ToJson, FromJson

def prefer (a b : Int) := if a = b then none else some (decide (a > b))

def priority (isParent : Bool) (agi : Int) : Competition → Option Bool
  | .uncontested => some true
  | .parentAgainstParent m n other => if m = n then prefer agi other else some (decide (m > n))
  | .parentAgainstNonparent => some isParent
  | .nonparents other => prefer agi other
  | .eligibleParentsDecline parent => some (decide (agi > parent))

theorem nights_first (m n : Nat) (a b : Int) (more : m > n) :
    priority true a (.parentAgainstParent m n b) = some true := by
  simp [priority,more,show m ≠ n by omega]

theorem exact_tie (n : Nat) (a : Int) :
    priority true a (.parentAgainstParent n n a) = none ∧
    priority false a (.eligibleParentsDecline a) = some false := by simp [priority,prefer]

inductive LivingApart where
  | noException | lastSixMonths | qualifyingAgreementAndSeparateAtYearEnd
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Marital where
  | unmarried
  | married
  | widowedNotRemarried (yearOfDeath : Nat) (jointWasPermitted : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson

structure Cost where
  total : Nat
  paid : Nat
  deriving Repr, ToJson, FromJson

def maintains (h : Cost) := h.paid ≤ h.total && 2*h.paid > h.total

theorem home_costs (h : Cost) (half : 2*h.paid ≤ h.total) :
    maintains h = false := by simp [maintains,Nat.not_lt.mpr half]

structure Candidate where
  key : Nat
  born : Date
  relation : Relation
  totalSupport : Nat
  ownSupport : Nat
  providedByFiler : Nat
  testGrossIncome : Nat
  livedTogetherUS : Nat
  livedTogetherCA : Nat
  idTimely : Identification
  studentMonths : Nat := 0
  permanentlyTotallyDisabled : Bool := false
  unableToCareForSelf : Bool := false
  qualifyingChildOfOther : Bool := false
  priorityRule : Competition := .uncontested
  release : Option Release := none
  deriving Repr, ToJson, FromJson

structure HouseholdFacts where
  headBorn : Date
  jointSpouseBorn : Option Date
  candidates : List Candidate
  verifiedDomesticFacts : Bool
  marital : Marital
  home : Cost
  parentHomeAllYear : Option (Nat × Cost) := none
  apart : LivingApart := .noException
  agiForCompetition : Option Int := none
  deriving Repr, ToJson, FromJson

def age (d : Date) := 2025 - d.year

-- For the 2025 Form 1040 and 540 age-65 boxes both agencies
-- expressly include people born on 1961-01-01. Validate calendar
-- age as usual, then set the adult deduction age. The child
-- tests and the independent dates for childless §32 are unchanged.
def deductionAge (d : Date) (adult : Person) :=
  if d.stamp == 19610101 then {adult with age := 65} else adult
def adultsFor2025 (k : HouseholdFacts) (h : Household) : Household :=
  let sp := match k.jointSpouseBorn with
    | some day => h.spouse.map (deductionAge day)
    | none => h.spouse
  {h with head := deductionAge k.headBorn h.head, spouse := sp}

def ageTest (olderStamp : Nat) (p : Candidate) :=
  p.permanentlyTotallyDisabled ||
  (p.born.stamp > olderStamp && (age p.born < 19 || (age p.born < 24 && p.studentMonths ≥ 5)))

def shared (stamp : Nat) (p : Candidate) :=
  childLink p.relation && ageTest stamp p && p.livedTogetherUS ≥ 183

def relative (p : Candidate) :=
  (p.relation != .other && (p.relation != .lawfulHouseholdMember || p.livedTogetherUS == 365)) &&
  p.testGrossIncome < 5200 && 2*p.providedByFiler > p.totalSupport && !p.qualifyingChildOfOther

theorem support_is_strict (p : Candidate) (h : 2*p.providedByFiler = p.totalSupport) :
    relative p = false := by simp [relative,h]

theorem income_cutoff (p : Candidate) (h : 5200 ≤ p.testGrossIncome) :
    relative p = false := by simp [relative,Nat.not_lt.mpr h]

def validRelease (stamp : Nat) (p : Candidate) (f : Release) :=
  p.relation == .sonDaughter && ageTest stamp p && f.separatedUnder152e &&
  f.custodyDays ≥ 183 && f.custodyDays ≤ 365 &&
  f.parentSupport ≥ p.providedByFiler && f.parentSupport + p.ownSupport ≤ p.totalSupport &&
  2*f.parentSupport > p.totalSupport && f.signedUnrevokedAndAttached &&
  (if f.receiving then p.livedTogetherUS ≤ 182 else p.livedTogetherUS ≥ 183)

structure Qualifications where
  key : Nat
  child : Bool
  relative : Bool
  dependent : Bool
  under17 : Bool
  /-- §32(c)(3)(A)–(C), independent of §32(c)(3)(D)'s count for the table. -/
  qualifyingBeforeSSN : Bool
  usEarnedChild : Bool
  caEarnedChild : Bool
  care : Bool
  youngerThanSix : Bool
  social : Bool
  deriving DecidableEq, Repr, ToJson

def assess (stamp : Nat) (p : Candidate) (won : Bool) : Qualifications :=
  let social := p.idTimely == .employmentSSN
  let cohabits := shared stamp p && won
  let child := (p.release.map (·.receiving)).getD (cohabits && 2*p.ownSupport ≤ p.totalSupport)
  let qr := won && !child && p.release.isNone && relative p
  let custodian := p.release.any (fun f => !f.receiving)
  let care := (custodian || ((child || qr) && p.livedTogetherUS ≥ 183)) &&
    ((age p.born < 13 && (child || custodian)) || p.unableToCareForSelf)
  ⟨p.key,child,qr,child || qr,child && age p.born < 17,cohabits,cohabits && p.idTimely.works32,
    cohabits && p.livedTogetherCA ≥ 183 && p.idTimely.accepted3514,care,age p.born < 6,social⟩

theorem custody_release (stamp : Nat) (p : Candidate) (f : Release)
    (valid : validRelease stamp p f = true) (received : f.receiving = true)
    (h : p.release = some f) :
    let q := assess stamp p true
    q.child = true ∧ q.usEarnedChild = false ∧ q.caEarnedChild = false ∧ q.care = false := by
  have nights : p.livedTogetherUS < 183 := by simp [validRelease,received] at valid; omega
  simp [assess,h,received,shared,Nat.not_le.mpr nights]

theorem independent_support (stamp : Nat) (p : Candidate) (n : Nat) (win : Bool) :
    let a := assess stamp p win
    let b := assess stamp {p with ownSupport := n} win
    b.usEarnedChild = a.usEarnedChild ∧ b.caEarnedChild = a.caEarnedChild := by exact ⟨rfl,rfl⟩

-- The separated-spouse rule can also govern a married HOH filer.
def statusFor32 (h : HouseholdFacts) (f : Filing) :=
  if h.marital == .married && f == .hoh then Filing.mfs else f

-- Form 1040, 2025 step 4. Qualifies on the 25th birthday falling
-- on January 1 immediately after the tax year.
def filerAge32 (d : Date) : Bool :=
  (1960 < d.year) && (d.year < 2001 || (d.year == 2001 && d.month == 1 && d.day == 1))

def eligibleSeparate (f : Filing) (apart : LivingApart) (n : Nat) :=
  f != .mfs || (apart != .noException && n > 0)

/-- §21(e)(4) and §7703(b) require maintaining the household. The
    separate §32(d)(2) test does not. LastSixMonths certifies both
    nonmembership and separate principal abodes in this input domain. -/
def careAsUnmarried (k : HouseholdFacts) :=
  k.apart == .lastSixMonths && maintains k.home

def atHome (p : Candidate) (q : Qualifications) :=
  p.livedTogetherUS ≥ 183 && p.relation != .lawfulHouseholdMember &&
    (q.dependent || p.release.any (fun r => !r.receiving))

def ownChild (p : Candidate) :=
  p.relation == .sonDaughter || p.relation == .step || p.relation == .eligibleFoster

def survivorChild (p : Candidate) (q : Qualifications) :=
  (p.relation == .sonDaughter || p.relation == .step) && p.livedTogetherUS == 365 &&
    (q.dependent || (p.release.isNone && !p.qualifyingChildOfOther &&
       p.testGrossIncome ≥ 5200 && 2*p.providedByFiler > p.totalSupport))

def qualifiesSurvivor (marital : Marital) (home : Cost) (hasChild : Bool) :=
  match marital with
  | .widowedNotRemarried y allowed => (y == 2023 || y == 2024) && allowed && maintains home && hasChild
  | _ => false

def headException (k : HouseholdFacts) (ps : List (Candidate × Qualifications)) :=
  k.apart == .lastSixMonths && maintains k.home && ps.any (fun (p,q) => ownChild p && atHome p q)

def filingAllowed (k : HouseholdFacts) (qs : List Qualifications) (f : Filing) :=
  let ps := k.candidates.zip qs
  let married := k.marital == .married
  let survivor := qualifiesSurvivor k.marital k.home (ps.any (fun (p,q) => survivorChild p q))
  let parent := k.parentHomeAllYear.any fun (id,home) => maintains home &&
    ps.any (fun (p,q) => p.key == id && p.relation == .ownParent && q.dependent)
  let head := if married then headException k ps
    else !survivor && (parent || (maintains k.home && ps.any (fun (p,q) => atHome p q)))
  match f with
  | .mfj | .mfs => married
  | .qss => survivor
  | .hoh => head
  | .single => !married && !survivor && !head

theorem survivor_window (d : Nat) (h : Cost) (joint child : Bool) :
    qualifiesSurvivor (.widowedNotRemarried d joint) h child = true ↔
      (d = 2023 ∨ d = 2024) ∧ joint = true ∧ maintains h = true ∧ child = true := by
  simp [qualifiesSurvivor,and_assoc]

theorem head_exception (k : HouseholdFacts) (qs : List Qualifications) (m : k.marital = .married) :
    filingAllowed k qs .hoh = true ↔ k.apart = .lastSixMonths ∧ maintains k.home = true ∧
      ∃ pq ∈ k.candidates.zip qs, ownChild pq.1 = true ∧ atHome pq.1 pq.2 = true := by
  simp [filingAllowed,m,headException,and_assoc]

theorem separated_child (mode : LivingApart) (n : Nat) :
    eligibleSeparate .mfs mode n = true ↔ mode ≠ .noException ∧ n > 0 := by
  simp [eligibleSeparate]

def review (stamp : Nat) (agi : Option Int) (p : Candidate) : Except String Qualifications := do
  if !p.born.valid || p.born.year ≥ 2025 || p.studentMonths > 12 ||
      p.livedTogetherUS > 365 || p.livedTogetherCA > p.livedTogetherUS ||
      p.ownSupport + p.providedByFiler > p.totalSupport || p.totalSupport == 0 then
    throw "Check full-year support, student and counted residence facts"
  if !p.release.all (validRelease stamp p) then throw "Unresolved custody release"
  let parent := p.relation == .sonDaughter
  if let .parentAgainstParent mine other _ := p.priorityRule then
    if !parent || mine > 365 || other > 365 then throw "Check biological/adoptive parents and nights"
  match p.priorityRule with
  | .uncontested => pure ()
  | rule =>
    if agi.isNone || p.release.isSome || !shared stamp p then throw "Review competing claimants"
    match rule with
    | .nonparents _ | .eligibleParentsDecline _ => if parent then throw "Review relationship"
    | _ => pure ()
  let some won := priority parent (agi.getD 0) p.priorityRule | throw "Tied competing claims"
  return assess stamp p won

def verified (k : HouseholdFacts) (h : Household) (c : California.Facts) :
    Except String (Household × California.Facts × List Qualifications) := do
  if !k.verifiedDomesticFacts || !h.dependents.isEmpty || h.canBeClaimedAsDependent || c.spouseDependent ||
      !k.headBorn.valid || k.headBorn.year ≥ 2025 || age k.headBorn != h.head.age ||
      (k.candidates.map (·.key)).eraseDups.length != k.candidates.length then
    throw "Verify the domestic dependency scope and use each person once"
  let stamp ← match h.filing, k.jointSpouseBorn with
    | .mfj, some d =>
      if d.valid && d.year < 2025 && h.spouse.any (fun s => s.age == age d) then
        pure (min d.stamp k.headBorn.stamp)
      else throw "Verify joint spouse birth date"
    | .mfj, none => throw "Both spouses must be tested on a joint return"
    | _, some _ => throw "Only joint filers can use the second age"
    | _, none => pure k.headBorn.stamp
  let found ← k.candidates.mapM (review stamp k.agiForCompetition)
  if let .widowedNotRemarried y _ := k.marital then
    if y ≥ 2025 then throw "Review joint election in year of death"
  if !filingAllowed k found h.filing || k.home.paid > k.home.total ||
      k.parentHomeAllYear.any (fun p => p.2.paid > p.2.total) ||
      (k.apart != .noException && (k.marital != .married || h.filing == .mfj)) then
    throw "Status conflicts with household facts"
  -- Legacy consumers use the duration only as a half-year test.
  let ds : List Dependent := (k.candidates.zip found).filterMap fun (p,q) =>
    if q.dependent then some {
      age := age p.born, ssn := q.social, student := decide (p.studentMonths ≥ 5),
      disabled := p.permanentlyTotallyDisabled, monthsWithTaxpayer := if p.livedTogetherUS ≥ 183 then 7 else 0 }
    else none
  let children := found.filter (·.caEarnedChild)
  if c.claims.earned.any (fun e => e.qualifyingChildren > 0 || e.childUnderSix) then
    throw "Do not also prescribe California earned-credit child counts"
  if children.isEmpty && c.claims.earned.isSome &&
      (k.headBorn.stamp == 20080101 || k.jointSpouseBorn.any (fun d => d.stamp == 20080101)) then
    throw "Use the dated stateYouthCases 3514 worksheet for the January 1 minimum-age exception"
  let status := statusFor32 k h.filing
  if children.isEmpty && c.claims.earned.isSome && status == .mfs &&
      (k.candidates.zip found).any (fun (p,q) => q.qualifyingBeforeSSN && p.livedTogetherCA ≥ 183) then
    throw "Review separated spouse under FTB 3514 if only child lacks an SSN or ITIN"
  let ca := if eligibleSeparate status k.apart children.length then
    c.claims.earned.map (fun e => {e with
      qualifyingChildren := children.length, childUnderSix := children.any (·.youngerThanSix)}) else none
  if c.claims.care.any (fun x => x.persons != 0) ||
      (h.childCareExpenses > 0 && k.candidates.any (fun p => age p.born == 13)) then
    throw "Do not supply both care counts and candidates. Split expenses in year of 13th birthday"
  let care := if h.filing != .mfs || careAsUnmarried k then
    c.claims.care.map (fun x => {x with persons := (found.filter (·.care)).length}) else none
  return ({adultsFor2025 k h with dependents := ds}, {c with claims := {c.claims with earned := ca, care}}, found)

/-- Keys are anonymous cross-return identities, supplied consistently
    by the two filers. A custody release can legitimately split roles. -/
def collision (a b : Qualifications) :=
  a.key == b.key &&
    ((a.dependent && b.dependent) || (a.qualifyingBeforeSSN && b.qualifyingBeforeSSN) ||
     (a.caEarnedChild && b.caEarnedChild) || (a.care && b.care))

def overlap (as bs : List Qualifications) := as.any (fun a => bs.any (collision a))

theorem no_shared_dependent (as bs : List Qualifications) (a b : Qualifications)
    (ok : overlap as bs = false) (l : a ∈ as) (r : b ∈ bs)
    (identity : a.key = b.key) (claimed : a.dependent = true) : b.dependent = false := by
  cases h : b.dependent with
  | false => rfl
  | true =>
    have yes : collision a b = true := by simp [collision,identity,claimed,h]
    have too : overlap as bs = true := List.any_eq_true.mpr ⟨a,l,List.any_eq_true.mpr ⟨b,r,yes⟩⟩
    rw [ok] at too
    contradiction

end TaxLaw.Kin
