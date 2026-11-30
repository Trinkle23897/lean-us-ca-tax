import TaxLaw.FederalRateYears
import TaxLaw.BusinessDays
import TaxLaw.Procedure

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open California (Date)

/-- Dollar amounts before deductions. The first-year input includes
    outstanding pledges. Later periods count receipts once in each year. -/
inductive NormalReceipts where
  | first (received pledgedNotReceived : Nat)
  | second (firstYear thisYear : Nat)
  | later (twoYearsAgo lastYear thisYear : Nat)
  deriving Repr, ToJson, FromJson
def annualReceipts : NormalReceipts → Nat
  | .first y _ | .second _ y | .later _ _ y => y
def normallyUnder (limit : Nat) : NormalReceipts → Bool
  | .first y pledged => 2*(y+pledged) ≤ 3*limit
  | .second f y => 5*(f+y) ≤ 12*limit
  | .later f v y => f+v+y ≤ 3*limit

theorem small_implies_ordinary_limit (r : NormalReceipts) :
    normallyUnder 5000 r = true → normallyUnder 50000 r = true := by
  cases r <;> simp [normallyUnder] <;> omega

inductive SmallOrganization where
  | religiousC3 | educational170 | publicCharitySupported | supervisedByReligiousC3
  | fraternalC8 | governmentOwnedC1 | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive PoliticalRole where
  | partyOrCandidateLocal | localOfficials | authorizedFederal | nationalParty
  | congressionalPartyCommittee | reportsUnderFECA | onlyBy527f1 | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive EntityReportingClass where
  | exempt501 (cNumber : Nat) | trust4947a1 | taxablePrivateFoundation
  | pension401a | political527 | outside6033
  deriving Repr, DecidableEq, ToJson, FromJson
inductive StateReportingClass where
  | code23701d | other23701 | governmentFunctionControlled | political23701r
  | stateTuition23711 | education23712 | pension17631 | outside
  deriving Repr, DecidableEq, ToJson, FromJson
inductive FilingAccommodation where
  | simplified | agencyStatement | authorizedGroup | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive AnnualDuty where
  | returnRequired | foundationReturn | postcardOrAnnual | approvedGroup
  | approvedStatement | prescribedPlanFiling | relieved | outside
  deriving Repr, DecidableEq, ToJson, FromJson

structure ExemptEntity where
  kind : EntityReportingClass
  caKind : StateReportingClass
  churchOrIntegratedAuxiliaryOrConvention : Bool
  exclusivelyReligiousOrder : Bool
  foundation509 : Bool
  foundation23709 : Bool
  supporting509a3 : Bool
  supportsReligiousC3 : Bool
  smallClass : SmallOrganization
  political : PoliticalRole
  qualifiedStateOrLocal527 : Bool
  secretaryAnnualReliefOtherThanReceipts : Bool
  ftbAccommodation : FilingAccommodation
  federalSpecialFullReturnOnly : Bool
  adoptedGroup990 : Bool
  receipts : NormalReceipts
  caSeparateReceiptHistory : Option NormalReceipts
  deriving Repr, ToJson, FromJson

def exempt501A (x : ExemptEntity) : Bool :=
  match x.kind with
  | .exempt501 _ | .pension401a => true
  | _ => false
def treatedAsCharity (x : ExemptEntity) :=
  x.kind == .exempt501 3 || x.kind == .trust4947a1 || x.kind == .taxablePrivateFoundation
def usFoundation (x : ExemptEntity) := x.foundation509 || x.kind == .taxablePrivateFoundation
def religiousRelief (x : ExemptEntity) := x.churchOrIntegratedAuxiliaryOrConvention || x.exclusivelyReligiousOrder
def statutorySmall (x : ExemptEntity) :=
  !usFoundation x && normallyUnder 5000 x.receipts &&
    (x.smallClass != .other || (x.supporting509a3 && x.supportsReligiousC3))
def restrictedForm (x : ExemptEntity) :=
  match x.kind with
  | .exempt501 n => [1,20,23,24,29].contains n || x.federalSpecialFullReturnOnly
  | _ => true
def federalPostcard (x : ExemptEntity) :=
  !usFoundation x && !restrictedForm x &&
    if x.supporting509a3 then x.supportsReligiousC3 && normallyUnder 5000 x.receipts
    else normallyUnder 50000 x.receipts
def politicalThreshold (x : ExemptEntity) := if x.qualifiedStateOrLocal527 then 100000 else 25000
def politicalSize (x : ExemptEntity) :=
  x.kind == .political527 && annualReceipts x.receipts ≥ politicalThreshold x
def federalDuty (x : ExemptEntity) : AnnualDuty :=
  match x.kind with
  | .outside6033 => .outside
  | .pension401a => .prescribedPlanFiling
  | .political527 =>
    if !politicalSize x || x.political != .none || x.secretaryAnnualReliefOtherThanReceipts then .relieved
    else .returnRequired
  | _ =>
    if usFoundation x then .foundationReturn
    else if x.kind == .trust4947a1 then .returnRequired
    else if religiousRelief x || (x.secretaryAnnualReliefOtherThanReceipts && !x.supporting509a3) then .relieved
    else if x.adoptedGroup990 then .approvedGroup
    else if federalPostcard x then .postcardOrAnnual
    else .returnRequired

def caPotential (x : ExemptEntity) :=
  x.caKind == .code23701d || x.caKind == .other23701 || x.kind == .trust4947a1
def caSmall (x : ExemptEntity) :=
  !x.foundation23709 && x.kind != .trust4947a1 && normallyUnder 50000 (x.caSeparateReceiptHistory.getD x.receipts)
def stateDuty (x : ExemptEntity) : AnnualDuty :=
  if x.caKind == .outside && x.kind != .trust4947a1 then .outside
  else if !caPotential x || religiousRelief x then .relieved
  else if x.foundation23709 || x.kind == .trust4947a1 then .foundationReturn
  else if x.ftbAccommodation == .authorizedGroup then .approvedGroup
  else if caSmall x then .postcardOrAnnual
  else if x.ftbAccommodation == .agencyStatement then .approvedStatement
  else .returnRequired

def mustReturn (d : AnnualDuty) :=
  d == .returnRequired || d == .foundationReturn || d == .approvedGroup || d == .prescribedPlanFiling
def mustReport (d : AnnualDuty) :=
  mustReturn d || d == .postcardOrAnnual || d == .approvedStatement

inductive TaxYearStatus where
  | filed | requiredAndMissed | noDuty | unverified
  deriving Repr, DecidableEq, ToJson, FromJson

structure ThreeFilings where
  twoYearsAgo : TaxYearStatus
  lastYear : TaxYearStatus
  current : TaxYearStatus
  statutoryDue : Date
  reinstatementApplication : Bool
  acceptedReasonableCause : Bool
  retroactiveReinstatementGranted : Bool
  deriving Repr, ToJson, FromJson
structure AnnualStatus where
  secondYearWarning : Bool
  automaticRevocationFrom : Option Date
  reinstatedFrom : Option Date
  deriving Repr, ToJson, DecidableEq

/-- The last three annual periods, ending in the period classified above.
    A miss means a required filing was still missing on the applicable deadline. -/
def statusAfter (us monitored : Bool) (d : AnnualDuty) (f : ThreeFilings) : Option AnnualStatus := do
  if !monitored || !mustReport d then return ⟨false,none,none⟩
  guard (f.current == .filed || f.current == .requiredAndMissed)
  if f.current == .filed then return ⟨false,none,none⟩
  guard (f.lastYear != .unverified)
  if f.lastYear != .requiredAndMissed then return ⟨false,none,none⟩
  guard (f.twoYearsAgo != .unverified)
  if f.twoYearsAgo != .requiredAndMissed then return ⟨us,none,none⟩
  guard f.statutoryDue.valid
  let retro := f.reinstatementApplication && f.acceptedReasonableCause && f.retroactiveReinstatementGranted
  return ⟨false,some f.statutoryDue,if retro then some f.statutoryDue else none⟩

structure MemberDues where
  duesDollars : Nat
  lobby162eOutside : Nat
  inHouseWithoutADOverhead : Nat
  inHouseADOverhead : Nat
  /-- These costs have already been separated from the three preceding fields. -/
  taxedUnder527f : Nat
  previousExcessAndWaivedAmount : Nat
  substantiallyAllNondeductibleAccepted : Bool
  electedToPayProxy : Bool
  notifiedDollars : Nat
  agreedAdjustmentAndWaiverGranted : Bool
  deriving Repr, ToJson, FromJson
def subjectToProxy (x : ExemptEntity) (p : MemberDues) :=
  exempt501A x && x.kind != .exempt501 3 && !p.substantiallyAllNondeductibleAccepted
def coveredExpenditures (p : MemberDues) :=
  p.previousExcessAndWaivedAmount + p.lobby162eOutside +
    if p.inHouseWithoutADOverhead > 2000 then p.inHouseWithoutADOverhead + p.inHouseADOverhead else 0
structure ProxyAssessment where
  expenses : Nat
  allocatedToDues : Nat
  excessCarried : Nat
  omittedAmount : Nat
  adjustedNextYear : Nat
  proxyTaxCents : Nat
  deriving Repr, DecidableEq, ToJson
def duesTax (x : ExemptEntity) (p : MemberDues) : ProxyAssessment :=
  let expense := if subjectToProxy x p then coveredExpenditures p else 0
  let dues := min expense p.duesDollars
  let omitted := if p.electedToPayProxy then dues else dues-p.notifiedDollars
  let adjusted := if !p.electedToPayProxy && p.agreedAdjustmentAndWaiverGranted then omitted else 0
  ⟨expense,dues,expense-dues,omitted,adjusted,21*(omitted-adjusted)⟩
theorem dues_and_carry (x : ExemptEntity) (p : MemberDues) :
    let r := duesTax x p
    r.allocatedToDues + r.excessCarried = r.expenses ∧
      r.proxyTaxCents + 21*r.adjustedNextYear = 21*r.omittedAmount ∧
      r.proxyTaxCents ≤ 21*p.duesDollars := by
  simp only [duesTax]
  grind

end TaxLaw.IncomeDeductionsLaw
