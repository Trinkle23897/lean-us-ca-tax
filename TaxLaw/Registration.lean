import TaxLaw.Transport

namespace TaxLaw.Registration
open Lean Transport SourceReading

inductive Penalties where
  | section6292 | section6293 | asIf6451
  deriving Repr, DecidableEq, ToJson

-- §6291 fixes payment at first taxable storage/use, but does not set
-- a single delinquency date. §§6292–6294 and §6451 are separate.
def regime (a : Asset) :=
  if registered a then Penalties.section6292 else
  if identified a || trailer a then .section6293 else .asIf6451

structure Use where
  asset : Asset
  firstTaxableStorageUseOrConsumption : Nat

def useDue : Article "CA:6291" :=
  ⟨direct (fun s : Use => listed s.asset) (fun s => (s.firstTaxableStorageUseOrConsumption,regime s.asset))⟩

inductive Destination where
  | housing | motorVehicles
  deriving Repr, DecidableEq, ToJson

def office : Asset → Destination
  | .home | .coach => .housing
  | _ => .motorVehicles

structure Application where
  submittedStamp : Option Nat
  lateAndSubjectToRegistrationPenalty : Bool
  unpaidWhenRequired : Nat
  lateAgencyReturn : Bool
  deriving Repr, ToJson, FromJson

inductive Chapter where
  | registered | identified | undocumented
  deriving Repr, DecidableEq, ToJson

def trigger (t : Transaction) (c : Chapter) :=
  t.retail && match c with
    | .registered => registered t.asset && !license t && !t.lease
    | .identified => (identified t.asset || trailer t.asset) && !license t && !t.lease &&
        !t.sellerPermitRequiredForThisKind
    | .undocumented => t.asset == .vessel true && !t.holderRegularlySellingVessels

structure Default where
  penalty6591NoInterestForApplication : Bool
  chapter5OnUnpaidAmount : Nat
  deriving Repr, DecidableEq, ToJson

def defaults (a : Application) : Default :=
  let late := a.submittedStamp.isSome && a.lateAndSubjectToRegistrationPenalty
  let failure := a.submittedStamp.isNone || a.unpaidWhenRequired > 0 || a.lateAgencyReturn
  ⟨late,if failure then a.unpaidWhenRequired else 0⟩

theorem late_application_alone (a : Application) (filed : a.submittedStamp.isSome)
    (late : a.lateAndSubjectToRegistrationPenalty) (paid : a.unpaidWhenRequired = 0) :
    defaults a = ⟨true,0⟩ := by simp [defaults,filed,late,paid]

structure Purchaser where
  purchaserPays : Destination
  retailerMayCollect : Bool
  relievedOf6452 : Bool
  consequences : Default
  deriving Repr, DecidableEq, ToJson

def payable (x : Transaction × Application) : Purchaser :=
  ⟨office x.1.asset,false,x.2.submittedStamp.isSome,defaults x.2⟩

theorem buyer_path (t : Transaction) (a : Application) :
    (payable (t,a)).retailerMayCollect = false ∧
      ((payable (t,a)).relievedOf6452 = true ↔ ∃ date, a.submittedStamp = some date) := by
  cases h : a.submittedStamp <;> simp [payable,h]

def registry (c : Chapter) := direct (fun x => trigger x.1 c) payable

def registration : Article "CA:6292" := ⟨registry .registered⟩
def identification : Article "CA:6293" := ⟨registry .identified⟩
def undocumented : Article "CA:6294" := ⟨registry .undocumented⟩

-- §6295. Permission for an administrative decision is distinguished
-- from a granted extension, a granted exemption, and its revocation.
inductive DealerClass where
  | licensed11700 | franchise331point1 | rvFranchise331point3 | manufacturer | remanufacturer
  | dismantler | lessorRetailer | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Dealer where
  seller : DealerClass
  registeredMotorRetail : Bool
  excludedRV18010 : Bool
  saleStamp : Nat
  firstLicenseStamp : Nat
  permitRestoredOrUnderreportedInLastTwoYears : Bool
  previousSales : Nat
  approvedOperationalStart : Option Nat
  deriving Repr, ToJson, FromJson

def early (d : Dealer) :=
  20190101 ≤ d.firstLicenseStamp || d.permitRestoredOrUnderreportedInLastTwoYears

def latest (d : Dealer) :=
  if early d then 20210101 else if d.previousSales > 300 then 20260101 else 20230101

def start (d : Dealer) := d.approvedOperationalStart.getD 20210101

def withinSchedule (d : Dealer) :=
  20210101 ≤ start d && start d ≤ latest d && d.firstLicenseStamp ≤ d.saleStamp

theorem no_automatic_delay (d : Dealer) :
    (d.approvedOperationalStart = none → start d = 20210101) ∧
    (withinSchedule d → 20230101 < start d → d.previousSales > 300 ∧ early d = false ∧
        start d ≤ 20260101) := by
  refine ⟨by intro h; simp [start,h],?_⟩
  unfold withinSchedule latest; grind

structure Exemption where
  eligibilityStamp : Nat
  previousAtTest : Nat
  currentAtTest : Nat
  priorQuartersTimelyIncludingPrepayments : List Bool
  grantAfterConsultation : Bool
  failedStandingSince : Bool
  below1000InYearBeginningOnOrAfterEffectiveDate : Bool
  daysSinceNoticeOfGround : Option Nat
  revoked : Bool
  deriving Repr, ToJson, FromJson

def mayGrant (e : Exemption) :=
  20250627 ≤ e.eligibilityStamp && (1000 ≤ e.previousAtTest || 1000 ≤ e.currentAtTest) &&
    e.priorQuartersTimelyIncludingPrepayments.length == 12 &&
    e.priorQuartersTimelyIncludingPrepayments.all id

def mayRevoke (e : Exemption) :=
  (e.failedStandingSince || e.below1000InYearBeginningOnOrAfterEffectiveDate) &&
  e.daysSinceNoticeOfGround.any (fun days => 30 < days)

theorem grant_predicates (e : Exemption) : mayGrant e = true ↔
    20250627 ≤ e.eligibilityStamp ∧ (1000 ≤ e.previousAtTest ∨ 1000 ≤ e.currentAtTest) ∧
      e.priorQuartersTimelyIncludingPrepayments.length = 12 ∧
        ∀ q ∈ e.priorQuartersTimelyIncludingPrepayments, q = true := by simp [mayGrant,and_assoc]

structure Submission where
  dealer : Dealer
  exemption : Exemption
  filing : Application
  reportingBegan : Nat
  salesTax : Nat
  districtUseTax : Nat
  deriving Repr, ToJson, FromJson

def covered (s : Submission) :=
  let d := s.dealer
  d.seller == .licensed11700 && d.registeredMotorRetail && !d.excludedRV18010 && d.saleStamp ≥ 20210101

def irregular (s : Submission) :=
  let e := s.exemption
  !withinSchedule s.dealer || (e.grantAfterConsultation && (!mayGrant e || s.dealer.saleStamp < e.eligibilityStamp)) ||
    (e.revoked && (!e.grantAfterConsultation || !mayRevoke e))

def exempted (s : Submission) :=
  s.dealer.saleStamp < start s.dealer || (s.exemption.grantAfterConsultation && !s.exemption.revoked)

structure DealerDuty where
  toDMV : Nat
  deemedReturnDateForReportedAmounts : Option Nat
  subjectToPartAndDMVRules : Bool
  consequences : Default
  deriving DecidableEq, Repr, ToJson

def obligation (s : Submission) : DealerDuty :=
  ⟨s.salesTax+s.districtUseTax, if 20210101 ≤ s.reportingBegan then s.filing.submittedStamp else none,
   true,defaults s.filing⟩

inductive Route where
  | review | ordinaryRemittance | dmv (due : DealerDuty)
  deriving DecidableEq, Repr, ToJson

def route (s : Submission) : Route :=
  if !covered s then .ordinaryRemittance else
  if irregular s then .review else if exempted s then .ordinaryRemittance else .dmv (obligation s)

theorem routing (s : Submission) : Rules.Clauses (covered s) (irregular s || exempted s)
    .ordinaryRemittance (.dmv (obligation s)) (if irregular s then .review else .ordinaryRemittance)
    (route s) := by unfold route Rules.Clauses; grind

def dealerRule : Article "CA:6295" :=
  ⟨checked covered (fun s => irregular s || exempted s)
     (fun s => .dmv (obligation s)) (fun s => if irregular s then .review else .ordinaryRemittance) route
     (by intro s h; unfold route; grind)⟩

theorem permission_is_distinct (s : Submission) (a : covered s) (b : irregular s = false)
    (due : start s.dealer ≤ s.dealer.saleStamp) (noGrant : s.exemption.grantAfterConsultation = false) :
    route s = .dmv (obligation s) := by simp [route,exempted,a,b,noGrant,Nat.not_lt.mpr due]

def dealerCase (granted : Bool) : Submission :=
  ⟨⟨.licensed11700,true,false,20250701,20200101,false,1040,none⟩,
   ⟨20250627,1040,550,List.replicate 12 true,granted,false,false,none,false⟩,
   ⟨some 20250708,false,0,false⟩,20250701,145000,15000⟩

theorem notice_period :
    let e := (dealerCase true).exemption
    mayGrant {e with eligibilityStamp := 20250626} = false ∧
    mayGrant e = true ∧
    mayRevoke {e with failedStandingSince := true,daysSinceNoticeOfGround := some 30} = false ∧
    mayRevoke {e with failedStandingSince := true,daysSinceNoticeOfGround := some 31} = true ∧
    route (dealerCase true) = .ordinaryRemittance := by decide +kernel

end TaxLaw.Registration
