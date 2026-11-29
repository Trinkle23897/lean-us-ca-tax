import TaxLaw.SourceReading
import TaxLaw.Households
namespace TaxLaw.Definitions
open SourceReading California Lean

inductive Source where
  | compensation | business | propertyGain | interest | rents | royalties | dividends | annuities
  | insuranceEndowment | pensions | discharge | partnership | decedent | estateTrust | other
  deriving DecidableEq

structure Receipt61 where
  incomeEstablished : Bool
  category : Source
  amount : Nat
  exclusionByOtherProvision : Nat

def included (x : Receipt61) := if x.incomeEstablished then x.amount - x.exclusionByOtherProvision else 0

def grossIncome : Article "US:61" :=
  ⟨direct (fun _ => true) (fun xs : List Receipt61 =>
    ((xs.map included).sum,"Specific inclusions in Part II and exclusions in Part III"))⟩

theorem open_ended (x : Receipt61) (confirmed : x.incomeEstablished) :
    included {x with category := .other} = x.amount - x.exclusionByOtherProvision := by
  simp [included,confirmed]

structure Trade where
  saleOrExchange : Bool
  capitalAsset : Bool
  under1231b : Bool
  otherLawMakesOrdinary : Bool
  realized : Int

-- The statutory "includes" is open-ended. A negative test does
-- not assert that a gain or loss must have capital character.
def recognizedOrdinary (gain : Bool) (x : Trade) : Bool :=
  x.saleOrExchange && (if gain then x.realized > 0 else x.realized < 0) &&
    (x.otherLawMakesOrdinary || (!x.capitalAsset && (!gain || !x.under1231b)))

def treatGain : Article "US:64" :=
  ⟨direct (recognizedOrdinary true) (fun t => (t.realized,"ordinary gain deemed neither capital asset nor §1231(b)"))⟩
def treatLoss : Article "US:65" :=
  ⟨direct (recognizedOrdinary false) (fun t => (t.realized,"ordinary loss deemed noncapital asset"))⟩

theorem not_symmetric (n : Int) (pos : n > 0) :
    recognizedOrdinary true ⟨true,false,true,false,n⟩ = false ∧
    recognizedOrdinary false ⟨true,false,true,false,-n⟩ = true := by
  simp [recognizedOrdinary]; omega

-- §62. Inputs to each aggregate are deductions allowable under
-- their own provisions. Each identifier denotes an entire unit
-- (one award, employer, educator, reservist itinerary, etc.).
structure Artist where
  artsPayAggregatedByDistinctEmployer : List Nat
  grossFromAllArtsEmployment : Nat
  expenses162 : Nat
  jointAGIWithoutThisCategory : Int
  married7703a : Bool
  apartAllYear : Bool
  joint6013 : Bool

def performing (a : Artist) : Bool :=
  (a.artsPayAggregatedByDistinctEmployer.filter (· ≥ 200)).length ≥ 2 &&
    10*a.expenses162 > a.grossFromAllArtsEmployment && a.jointAGIWithoutThisCategory ≤ 16000 &&
    (!a.married7703a || a.apartAllYear || a.joint6013)

theorem performer_edges :
    performing ⟨[200,200],400,40,16000,false,false,false⟩ = false ∧
    performing ⟨[200,200],400,41,16000,false,false,false⟩ = true ∧
    performing ⟨[200,199],399,41,16000,false,false,false⟩ = false ∧
    performing ⟨[200,200],400,41,16001,false,false,false⟩ = false := by decide +kernel

structure Reimbursement where
  connectionToEmployeeServicesPartVI : Bool
  arrangementWithEmployer : Bool
  requiresSubstantiation : Bool
  regulations274dWaiveForPortion : Bool
  rightToKeepExcess : Bool
  thirdPartyPays : Bool

def accountable (q : Reimbursement) :=
  q.connectionToEmployeeServicesPartVI && q.arrangementWithEmployer &&
    (q.requiresSubstantiation || q.regulations274dWaiveForPortion) && !q.rightToKeepExcess

theorem arranger (q : Reimbursement) : accountable {q with thirdPartyPays := true} = accountable q ∧
    accountable {q with rightToKeepExcess := true} = false := by
  simp [accountable]

inductive Activity where
  | teacherInstructorCounselorPrincipalAide | interscholasticSportsAdministratorOrCoach | other
  deriving DecidableEq

inductive Facility where
  | stateRecognizedK12
  | earlyChildhood (nonresidentChildrenUnder6 : Nat) (publicOrReceivesFeesPaymentsGrants : Bool)
  | neither

def eligibleFacility (year : Nat) : Facility → Bool
  | .stateRecognizedK12 => true
  | .earlyChildhood n p => year ≥ 2026 && n > 2 && p
  | .neither => false

structure Instructor where
  job : Activity
  facility : Facility
  hours : Nat
  pedagogicalCurriculumOrStudentDevelopment162 : Nat
  qualifyingClassroomCost162 : Nat
  nonathleticPEAndOtherInstructionOnly : Nat
  taxFreeOrReimbursed : Nat

def educator (x : Instructor) : Educator.Teacher :=
  ⟨x.job == .teacherInstructorCounselorPrincipalAide && eligibleFacility 2025 x.facility,
   x.hours,x.pedagogicalCurriculumOrStudentDevelopment162+x.qualifyingClassroomCost162,x.taxFreeOrReimbursed⟩

def supplementalEducator (year : Nat) (x : Instructor) (alreadyDeducted : Nat) :=
  if year > 2025 && eligibleFacility year x.facility && x.job != .other && x.hours ≥ 900 then
    (x.pedagogicalCurriculumOrStudentDevelopment162+x.qualifyingClassroomCost162+
      x.nonathleticPEAndOtherInstructionOnly)-x.taxFreeOrReimbursed-alreadyDeducted
  else 0

theorem no_early_claim (x : Instructor) (n : Nat) (paid : Bool) :
    Educator.allowed (educator {x with facility := .earlyChildhood n paid}) = 0 ∧
      supplementalEducator 2025 x 0 = 0 := by
  simp [Educator.allowed,educator,eligibleFacility,supplementalEducator]

-- A listed provision or the functional catch-all at §62(e)(18).
inductive Discrimination where
  | civil302 | congressional201to208 | laborRelations | fairLabor | age4or15 | rehabilitation501or504
  | erisa510 | titleIX | polygraph | adjustmentRetraining | familyLeave105 | veteransCh43
  | revised1977or1979or1980 | civil703or704or717 | housing804to806or808or818
  | disability102or202or302or503 | federalWhistleblowerProtection
  | anyCivilRightsOrEmploymentLawIncludingCommonLaw
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Action where
  | discrimination (basis : Discrimination) | civilFalseClaims31USC37III | medicareSecondary
  | irs7623b | exchange21F | stateFalseClaims | commodities23 | other
  deriving Repr, ToJson, FromJson, DecidableEq

def category21 : Action → Bool
  | .irs7623b | .exchange21F | .stateFalseClaims | .commodities23 => true | _ => false

structure Proceeding where
  kind : Action
  includedThisYear : Nat
  allowableAttorneyAndCourtPaidByOrFor : Nat
  deriving Repr, ToJson, FromJson

def fees (ca : Bool) (p : Proceeding) :=
  if p.kind == .other || (ca && category21 p.kind) then 0
  else min p.includedThisYear p.allowableAttorneyAndCourtPaidByOrFor

theorem limited_award (x : Proceeding) :
    fees true x ≤ fees false x ∧ fees false x ≤ x.includedThisYear ∧
      (category21 x.kind → fees true x = 0) := by
  unfold fees; grind

inductive Cost where
  | nonemployeeBusiness (notPartVII : Bool)
  | reimbursement (q : Reimbursement)
  | performingArts (q : Artist)
  | stateLocalOfficial (compensatedInPartOrWholeOnFees : Bool)
  | classroom (q : Instructor)
  | reserveComponent (serviceDistanceTenthsMiles federalTravelLimit : Nat)
  | partVISaleLoss
  | producingRentsOrRoyaltiesPartVI212or611
  | lifeTenantTrustBeneficiaryOrEstateSuccessor167or611
  | employee401c1deduction404
  | retirement219
  | forfeitedTimeDepositProfitLoss165
  | reforestation194
  | repaymentTo501c9or17trustTradingAct231or232
  | juryCompensationRemittedToEmployer
  | moving217 | archer220 | studentLoan221 | hsa223
  | proceeding (x : Proceeding)
  | qualifiedBusiness199A | other

def adjustment (allowedUnderUnderlyingLaw : Nat) : Cost → Nat
  | .nonemployeeBusiness yes | .stateLocalOfficial yes => if yes then allowedUnderUnderlyingLaw else 0
  | .reimbursement q => if accountable q then allowedUnderUnderlyingLaw else 0
  | .performingArts a => if performing a then min a.expenses162 allowedUnderUnderlyingLaw else 0
  | .classroom q => min allowedUnderUnderlyingLaw (Educator.allowed (educator q))
  | .reserveComponent m limit => if m>1000 then min allowedUnderUnderlyingLaw limit else 0
  | .proceeding p => min allowedUnderUnderlyingLaw (fees false p)
  | .qualifiedBusiness199A | .other => 0
  | _ => allowedUnderUnderlyingLaw

structure Line where
  itemKey : Nat
  basis : Cost
  allowable : Nat

def adjusted (gross : Int) (costs : List Line) : Option Int :=
  if (costs.map Line.itemKey).Nodup then
    some (gross - (costs.map (fun p => adjustment p.allowable p.basis)).sum) else none

theorem no_double_entry (gross : Int) (key feesPaid : Nat) (a b : Cost) :
    adjusted gross [⟨key,a,feesPaid⟩,⟨key,b,feesPaid⟩] = none ∧
      adjustment feesPaid .qualifiedBusiness199A = 0 := by
  simp [adjusted,adjustment]

def agi : Article "US:62" := ⟨direct (fun _ => true) (fun p : Int × List Line => adjusted p.1 p.2)⟩

-- §66 and §879. The couple's legal classification of income
-- under the applicable state, possession or foreign law is prior.
inductive CommunityKind where
  | tradeBusiness | partnership | otherEarned911 | fromSeparateProperty | remainder
inductive Assign where
  | per1402a5 | earnedBy | owner | perCommunityLaw
  deriving DecidableEq

def assigned : CommunityKind → Assign
  | .tradeBusiness | .partnership => .per1402a5
  | .otherEarned911 => .earnedBy
  | .fromSeparateProperty => .owner
  | .remainder => .perCommunityLaw

structure Couple where
  married7703aAndAtLeastOneNonresidentAlien : Bool
  election6013gorh : Bool
  isCommunityIncome : Bool
  kind : CommunityKind

def section879 : Article "US:879" :=
  ⟨direct (fun p : Couple => p.married7703aAndAtLeastOneNonresidentAlien &&
    !p.election6013gorh && p.isCommunityIncome) (fun p => assigned p.kind)⟩

structure Shared where
  marriedAtAnyPoint : Bool
  apartEveryDay : Bool
  noJointYearStartingOrEndingHere : Bool
  earnedCommunity911 : Bool
  earnedTransferredInYear : Bool
  item : CommunityKind
  actedSolelyEntitled : Bool
  timelyNotifiedOfNatureAndAmount : Bool
  nonJointOmissionIncludibleAnd879assignsToOther : Bool
  establishedNoKnowledgeOrReason : Bool
  inequitableToInclude : Bool
  inequitableTaxOrDeficiency : Bool

structure Allocation where
  use879 : Option Assign
  secretaryMayDisallowBenefits : Bool
  mustIncludeInsteadInOtherSpouse : Bool
  secretaryMayRelieveWholeOrPart : Bool

def shared (x : Shared) : Allocation :=
  let apart := Community.rule66a x.marriedAtAnyPoint x.apartEveryDay
    x.noJointYearStartingOrEndingHere x.earnedCommunity911 x.earnedTransferredInYear
  let mandatory := x.nonJointOmissionIncludibleAnd879assignsToOther &&
    x.establishedNoKnowledgeOrReason && x.inequitableToInclude
  ⟨if apart then some (assigned x.item) else none,
   x.actedSolelyEntitled && !x.timelyNotifiedOfNatureAndAmount,
   mandatory,!mandatory && x.inequitableTaxOrDeficiency⟩

def accounting : Article "US:66" := ⟨direct (fun _ => true) shared⟩

theorem separate_relief (x : Shared) (required : (shared x).mustIncludeInsteadInOtherSpouse) :
    (shared x).secretaryMayRelieveWholeOrPart = false := by unfold shared at *; grind

end TaxLaw.Definitions
