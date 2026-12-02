import TaxLaw.CheckRacehorseTaxes

namespace TaxLaw.WholeRacing
open California (Date)
open StatutoryCheck CheckRacehorseTaxes

-- RTC §5704, for a horse within the statute and an identified capacity.
theorem request_to_third_party (c : Capacity) (req : Bool) (a : OwnerResult) :
    ownerRun (c, req) = .ordinary a ↔
    (a.treatedAsOwner = true ↔ c = .owner ∨ c = .ownersAgent) ∧
    (a.mustIdentifyOwnerOrAgentAndAddress = true ↔ req = true ∧
      (c = .otherPossessor ∨ c = .otherController ∨ c = .otherClaimant)) := by
  rcases a with ⟨b, i⟩
  cases c <;> cases req <;> cases b <;> cases i <;> decide

-- RTC §§5706–5707. Both ends are inclusive, including leap day if applicable.
theorem entire_calendar_year (prior : Bool) (d first last : Date) (h : d.valid = true)
    (answer : yearRun prior () = .ordinary (first, last)) :
    (first.stamp ≤ d.stamp ∧ d.stamp ≤ last.stamp) ↔
    d.year = (if prior then 2024 else 2025) := by
  simp only [Date.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  have bounds : 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ 31 := by
    split at h <;> first | omega | split at h <;> omega
  cases prior <;> simp [yearRun, LevyAuthority.attach] at answer
  all_goals rcases answer with ⟨rfl, rfl⟩; simp [Date.stamp]; omega

-- RTC §5719, in elapsed whole days for a foal.
theorem surviving_foal (n : Nat) :
    liveRun n = .ordinary true ↔ 3 ≤ n := by
  simp [liveRun, SpecialAssets.producing]

-- RTC §5720. The maximum across charges is a separate question (§5720.5).
theorem charge_is_stud_fee (q : Charge) (n : Nat) :
    feeRun q = .ordinary (some n) ↔ q.cents = n ∧
      q.chargedByStallionOwner = true ∧ q.forMatingStallionToBroodmare = true := by
  unfold feeRun
  split <;> simp_all <;> grind

-- RTC §5720.6. A known out-of-state ranch still takes precedence.
theorem statutory_home (p : Place) (b : SpecialAssets.Base) :
    home p = b ↔ p.customaryQuartersJanuary1 = some b ∨
      (p.customaryQuartersJanuary1 = none ∧ p.residenceJanuary1 = b) := by
  cases h : p.customaryQuartersJanuary1 <;> simp [home, h]

-- RTC §5761. The input is the situs of an already taxable horse.
theorem assessed_collector (p : Place) (c : String) :
    dueRun p = .ordinary (some ⟨c, ⟨⟨2025,1,1⟩,1⟩⟩) ↔
    p.customaryQuartersJanuary1 = some (.here c) ∨
      (p.customaryQuartersJanuary1 = none ∧ p.residenceJanuary1 = .here c) := by
  rw [← statutory_home]
  cases h : home p <;> simp [dueRun, h, LevyAuthority.attach]

-- RTC §5768, for an owner of taxable-type racehorses with relevant 2025 records.
theorem copies_and_retention (q : Records) (a : RecordDuty) (h : recordsRun q = .ordinary a) :
    a.retainUntilAnniversary = ⟨2030,1,1⟩ ∧ a.mustProduceCopy = q.requestedByAssessor ∧
    (a.compliedWithRequest = none ↔ q.requestedByAssessor = false) ∧
    (a.compliedWithRequest = some true ↔ q.requestedByAssessor = true ∧
      (q.venue ≠ .elsewhere ∨ q.mutuallyAgreed = true) ∧
      q.coversNumberTypesAndDaysInEachCounty = true ∧ q.trueCopyAvailable = true) := by
  simp only [recordsRun, Outcome.ordinary.injEq] at h
  subst a
  rw [fifth_anniversary]
  cases q.requestedByAssessor <;> simp [and_left_comm, and_comm, and_assoc]

-- RTC §5781 imposes all three institutional duties.
theorem each_board_duty (u : Unit) (a : List BoardAction) (h : boardRun u = .ordinary a) :
    a.Nodup ∧ ∀ duty : BoardAction, duty ∈ a := by
  simp [boardRun] at h
  subst a
  constructor
  · decide
  · intro duty; cases duty <;> decide

-- RTC §5783, for an entry on a filed report with canonical county identities.
theorem remit_tax_with_copy (q : PaidRow) (county : String) (amount : Nat) :
    transferRun q = .ordinary (.auditorRemitsWithCopyFor5790 county amount) ↔
    county = q.beneficiaryCountyOnReport ∧ county ≠ q.filingCounty ∧
      amount = q.taxPaidCents ∧ amount > 0 := by
  unfold transferRun
  split <;> simp_all <;> grind

theorem foal_and_comparable_fees :
    let mare (n : Nat) := {racer with pariMutuelRace2024 := false, breeding := .mare true n}
    let levy (n : Nat) := amountRun ⟨{owned with animal := mare n}, .chargedIn2024 [], 0⟩
    levy 2 = .ordinary 20 ∧ levy 3 = .ordinary 40 ∧
    amountRun {halfMillionCents with fees := .ownMaresOnly [450000,750000]} = .special 750 ∧
    amountRun {halfMillionCents with fees := .ownMaresOnly []} = .needs priceQuestion := by
  decide +kernel

theorem transferred_tax_two_districts :
    transferRun ⟨"Kings","Fresno",15000⟩ = .ordinary (.auditorRemitsWithCopyFor5790 "Fresno" 15000) ∧
    transferRun ⟨"Kings","Fresno",0⟩ = .ordinary .noneRequired ∧
    allocationRun ⟨15000,0,0,true,.elementaryAndHigh⟩ = .ordinary ⟨60000,60000,30000,30000,0⟩ := by
  decide +kernel

-- These functions answer different questions when the levy does not arise.
theorem scope_matters_for_due_and_records :
    let pet : Ownership := ⟨yearling,ranch,true,false,false,false⟩
    systemRun pet = .ordinary .exemptBoth ∧
    dueRun pet.place = .ordinary (some ⟨"Fresno",⟨⟨2025,1,1⟩,1⟩⟩) ∧
    recordsRun ⟨false,.elsewhere,false,false,false⟩ = .ordinary ⟨⟨2030,1,1⟩,false,none⟩ ∧
    home ⟨some .outOfState,.here "Fresno"⟩ = .outOfState := by
  decide +kernel

-- Preserve the situs itself, including information not encoded in a county.
-- Absence of customary quarters must be established, not inferred from an
-- address that nobody has yet investigated.
structure Address where
  addressOrParcel : String
  county : SpecialAssets.Base
  deriving Repr, Lean.ToJson, Lean.FromJson, DecidableEq

inductive Quarters
  | located (site : Address)
  | noneAfterInquiry
  | unverified
  deriving Repr, Lean.ToJson, Lean.FromJson, DecidableEq

structure JanuarySitus where
  horseQuarters : Quarters
  ownerResidence : Option Address
  deriving Repr, Lean.ToJson, Lean.FromJson

def identifySite := "Identify the January 1 home ranch or customary off-track quarters."
def identifyResidence := "Establish the owner's January 1 residence."

def chooseAddress (q : JanuarySitus) : Outcome Address :=
  match q.horseQuarters with
  | .unverified => .needs identifySite
  | .located a => .ordinary a
  | .noneAfterInquiry => (q.ownerResidence.map Outcome.ordinary).getD (.needs identifyResidence)

def locationLaw (q : JanuarySitus) (y : Outcome Address) : Prop :=
  (∃ a, q.horseQuarters = .located a ∧ y = .ordinary a) ∨
  (q.horseQuarters = .unverified ∧ y = .needs identifySite) ∨
  (q.horseQuarters = .noneAfterInquiry ∧
    ((∃ a, q.ownerResidence = some a ∧ y = .ordinary a) ∨
      (q.ownerResidence = none ∧ y = .needs identifyResidence)))

theorem location_agrees (q : JanuarySitus) (y : Outcome Address) :
    chooseAddress q = y ↔ locationLaw q y := by
  rcases q with ⟨h, o⟩
  cases h <;> cases o <;> simp [chooseAddress, locationLaw, eq_comm]

def locatedFacts (ranch : Option Address) (owner : Address) : JanuarySitus :=
  ⟨(ranch.map Quarters.located).getD .noneAfterInquiry, some owner⟩

theorem county_projection (ranch : Option Address) (owner : Address) :
    ∃ chosen, chooseAddress (locatedFacts ranch owner) = .ordinary chosen ∧
      chosen.county = home ⟨ranch.map Address.county, owner.county⟩ := by
  refine ⟨ranch.getD owner, ?_⟩
  cases ranch <;> simp [locatedFacts, chooseAddress, home]

def addressRule := rule locationLaw chooseAddress location_agrees
  ⟨.located ⟨"Example ranch, parcel 1", .here "Fresno"⟩, none⟩

-- For a taxable-type horse, the owner/date, activities, exemptions and
-- California situs matter separately. Evaluate §5721 before imposing §5761.
def annualLevy (x : Ownership) : Prop :=
  x.heldAtDetermination = true ∧
  (x.forCommercialPurpose = true ∨ x.asInvestment = true ∨
    x.heldOrUsedInTradeProfessionOrBusiness = true) ∧
  inScope x.animal.history = true ∧
  ¬(x.animal.age = 0 ∧ x.animal.foaledByRacehorseMare = true) ∧
  home x.place ≠ .outOfState

theorem annual_levy_iff (x : Ownership) :
    systemRun x = .ordinary .inLieu ↔ annualLevy x := by
  have animal : SpecialAssets.racehorse x.history = inScope x.animal.history :=
    either_activity_suffices x.animal.history
  have homeEq : SpecialAssets.domicile x.history = home x.place := rfl
  have currentFoal : SpecialAssets.foal x.history =
      (x.animal.age == 0 && (x.animal.foaledByRacehorseMare && inScope x.animal.history)) := by
    rw [← either_activity_suffices]; rfl
  have privateAnimal : x.history.petExempt =
      (!x.forCommercialPurpose && !x.asInvestment && !x.heldOrUsedInTradeProfessionOrBusiness) := rfl
  unfold systemRun SpecialAssets.system
  rw [animal, homeEq, privateAnimal, currentFoal]
  unfold annualLevy
  grind

def birthFacts := "Establish birth, ownership and exemption at 00:01 on January 1, 2025."

def birthRelevant (x : Ownership) :=
  x.animal.living && x.animal.mayRaceOrProduceEligibleProgenyInCalifornia &&
    x.animal.registration != .neither && !x.history.petExempt &&
    (x.animal.foaledYear == 0 || x.animal.foaledYear > 2025)

def missingBirth (x : Ownership) :=
  x.heldAtDetermination && home x.place != .outOfState && birthRelevant x

def annualDue (x : Ownership) : Outcome (Option TaxDue) :=
  if missingBirth x then .needs birthFacts
  else if systemRun x = .ordinary .inLieu then
    if x.animal.foaledYear = 2025 then .needs birthFacts else dueRun x.place
  else .outside

def dueLaw (x : Ownership) (y : Outcome (Option TaxDue)) : Prop :=
  (missingBirth x = true ∧ y = .needs birthFacts) ∨
  (missingBirth x = false ∧
    ((¬annualLevy x ∧ y = .outside) ∨
     (annualLevy x ∧ x.animal.foaledYear = 2025 ∧ y = .needs birthFacts) ∨
     (annualLevy x ∧ x.animal.foaledYear ≠ 2025 ∧ ∃ c, home x.place = .here c ∧
       y = .ordinary (some ⟨c, ⟨⟨2025,1,1⟩,1⟩⟩))))

theorem annual_due_agrees (x : Ownership) (y : Outcome (Option TaxDue)) :
    annualDue x = y ↔ dueLaw x y := by
  by_cases unknown : missingBirth x = true
  · simp [annualDue, dueLaw, unknown, eq_comm]
  by_cases scope : annualLevy x
  · have h := (annual_levy_iff x).2 scope
    have ca := scope.2.2.2.2
    cases place : home x.place with
    | outOfState => exact (ca place).elim
    | here county =>
      by_cases birth : x.animal.foaledYear = 2025 <;>
        simp [annualDue, dueLaw, scope, h, unknown, birth, dueRun, place,
          LevyAuthority.attach, eq_comm]
  · have h : systemRun x ≠ .ordinary .inLieu := fun bad => scope ((annual_levy_iff x).1 bad)
    simp [annualDue, dueLaw, unknown, h, scope, eq_comm]

def annualDueRule := rule dueLaw annualDue annual_due_agrees owned

-- One owner's business records for the 2025 levy. Some [] is a known
-- empty roster. None means the relevant horses have not been established.
structure OwnerFiles where
  capacity : Capacity
  relevantHorses : Option (List Ownership)
  records : Records
  deriving Repr, Lean.ToJson, Lean.FromJson

def hasLevy (x : Ownership) :=
  match annualDue x with
  | .ordinary (some _) => true
  | _ => false

theorem has_levy_iff (x : Ownership) :
    hasLevy x = true ↔
      annualLevy x ∧ missingBirth x = false ∧ x.animal.foaledYear ≠ 2025 := by
  by_cases scope : annualLevy x
  · have tax := (annual_levy_iff x).2 scope
    cases h : home x.place with
    | outOfState => exact (scope.2.2.2.2 h).elim
    | here c =>
      cases hb : missingBirth x <;> by_cases age : x.animal.foaledYear = 2025 <;>
        simp [hasLevy, annualDue, dueRun, scope, tax, h, hb, age]
  · have tax : systemRun x ≠ .ordinary .inLieu := fun h => scope ((annual_levy_iff x).1 h)
    cases hb : missingBirth x <;> simp [hasLevy, annualDue, hb, scope, tax]

def recordsQuestion := "Establish all horses and tax periods to which these business records relate."
def typeQuestion := "Resolve taxable-type status and the relevant levy date for these records."

-- No identified levy for this owner. Out-of-state domicile or acquisition
-- later in the year alone does not resolve a request concerning any taxable period.
def checkType (x : Ownership) :=
  birthRelevant x ||
    [SpecialAssets.TaxSystem.inLieu, .notDomiciled].contains (SpecialAssets.system x.history)

def ownersRecords (q : OwnerFiles) : Outcome RecordDuty :=
  if q.capacity == .owner || q.capacity == .ownersAgent then
    match q.relevantHorses with
    | none => .needs recordsQuestion
    | some horses =>
      if horses.any hasLevy then recordsRun q.records
      else if horses.any checkType then .needs typeQuestion
      else .outside
  else .outside

def filesLaw (q : OwnerFiles) (y : Outcome RecordDuty) : Prop :=
  if q.capacity = .owner ∨ q.capacity = .ownersAgent then
    match q.relevantHorses with
    | none => y = .needs recordsQuestion
    | some horses =>
      let linked := ∃ x ∈ horses, annualLevy x ∧ missingBirth x = false ∧ x.animal.foaledYear ≠ 2025
      let unresolved := ∃ x ∈ horses, checkType x = true
      (linked ∧ y = .ordinary (predictRecords q.records)) ∨
      (¬linked ∧ ((unresolved ∧ y = .needs typeQuestion) ∨ (¬unresolved ∧ y = .outside)))
  else y = .outside

theorem owners_records_agree (q : OwnerFiles) (y : Outcome RecordDuty) :
    ownersRecords q = y ↔ filesLaw q y := by
  unfold ownersRecords filesLaw
  simp only [Bool.or_eq_true, beq_iff_eq]
  split
  · cases q.relevantHorses with
    | none => exact eq_comm
    | some xs =>
      have a : xs.any hasLevy = true ↔
          ∃ x ∈ xs, annualLevy x ∧ missingBirth x = false ∧ x.animal.foaledYear ≠ 2025 := by
        simp [has_levy_iff]
      have b : xs.any checkType = true ↔ ∃ x ∈ xs, checkType x = true := by simp
      simp only [← a, ← b, records_answer]
      cases xs.any hasLevy <;> cases xs.any checkType <;> simp [eq_comm]
  · exact eq_comm

def ownersRecordsRule := rule filesLaw ownersRecords owners_records_agree
  ⟨.owner, some [owned], ⟨false,.elsewhere,false,false,false⟩⟩

theorem site_edges :
    let barn : Address := ⟨"Example barn, parcel 1", .here "Fresno"⟩
    let house : Address := ⟨"Example house, parcel 2", .here "Fresno"⟩
    chooseAddress ⟨.located barn, some house⟩ = .ordinary barn ∧
    chooseAddress ⟨.noneAfterInquiry, some house⟩ = .ordinary house ∧
    chooseAddress ⟨.unverified, some house⟩ = .needs identifySite ∧
    chooseAddress ⟨.noneAfterInquiry, none⟩ = .needs identifyResidence := by
  decide +kernel

theorem levy_precedes_collection :
    let pet : Ownership := ⟨yearling,ranch,true,false,false,false⟩
    let abroad := {owned with place := ⟨some .outOfState,.here "Fresno"⟩}
    let records : Records := ⟨true,.elsewhere,false,true,true⟩
    annualDue pet = .outside ∧ annualDue abroad = .outside ∧
    annualDue {pet with animal := {yearling with foaledYear := 0}} = .outside ∧
    annualDue {owned with animal := {yearling with foaledYear := 2025}} = .outside ∧
    annualDue owned = .ordinary (some ⟨"Fresno",⟨⟨2025,1,1⟩,1⟩⟩) ∧
    annualDue {owned with animal := {racer with foaledYear := 0}} = .needs birthFacts ∧
    ownersRecords ⟨.owner, some [pet], records⟩ = .outside ∧
    ownersRecords ⟨.owner, some [abroad], records⟩ = .needs typeQuestion ∧
    ownersRecords ⟨.owner, none, records⟩ = .needs recordsQuestion ∧
    ownersRecords ⟨.otherPossessor, some [owned], records⟩ = .outside ∧
    ownersRecords ⟨.ownersAgent, some [pet,owned], records⟩ =
      .ordinary ⟨⟨2030,1,1⟩,true,some false⟩ ∧
    ownersRecords ⟨.owner, some [owned], {records with mutuallyAgreed := true}⟩ =
      .ordinary ⟨⟨2030,1,1⟩,true,some true⟩ := by
  decide +kernel

end TaxLaw.WholeRacing
