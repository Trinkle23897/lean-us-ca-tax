import TaxLaw.MarketEntries
import TaxLaw.PublicPartnership
import TaxLaw.PayrollAgency
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace CPEO

deriving instance Repr, ToJson, FromJson for Conform.Application, Conform.Compliance

end CPEO
inductive Receipt70524 where
  | direct | mineral | fuel | aviationNew | hydrogen | qualifiedPower | carbonCapture | advanced45J | thermalOrElectric | property48
  deriving Repr, DecidableEq, ToJson, FromJson
structure PtpReceipt where
  base : Conform.QIncome
  stream : Receipt70524
  amount : Nat
  inventoryCost : Nat
  qualifiedOxide : Nat
  totalOxide : Nat
  deriving Repr, ToJson, FromJson

structure PtpValuation where
  history : Conform.PublicInterest
  year : Nat
  partnerBps : Nat
  income : List PtpReceipt
  separateCA : Option Conform.PublicInterest
  deriving Repr, ToJson, FromJson

structure CertifiedWorks where
  filing : Conform.Compliance
  location : Conform.Site
  today : California.Date
  yearEnd : California.Date
  quarterEnd : California.Date
  filed : Option California.Date
  groupCombined : Bool
  written : Bool
  wages : Bool
  employerTax : Bool
  employeeBenefits : Bool
  sharedPersonnel : Bool
  records : Bool
  agrees3511 : Bool
  deriving Repr, ToJson, FromJson

-- Different substantive grounds for the same receipt must be allocated only once.
def classifyPtpIncome (x : PtpReceipt) : Conform.QIncome :=
  match x.stream with
  | .direct => x.base
  | .mineral | .fuel => .eligibleResourceOrTransport
  | .qualifiedPower | .carbonCapture =>
    if x.totalOxide != 0 && 2*x.qualifiedOxide ≥ x.totalOxide && x.qualifiedOxide ≤ x.totalOxide
    then .extra70524 else .other
  | _ => .extra70524

def ptpRevenue (r : PtpReceipt) :=
  if classifyPtpIncome r == .dispositionOfReal then Conform.inventoryRealRevenue r.amount r.inventoryCost
  else r.amount
def ptpAccumulated (x : PtpValuation) (accept : PtpReceipt → Bool) :=
  ((x.income.filter accept).map ptpRevenue).sum
def ptpWithReceipts (x : PtpValuation) : Conform.PublicInterest :=
  let gross := ptpAccumulated x fun _ => true
  let included := ptpAccumulated x fun i => Conform.qualifyingType x.year (classifyPtpIncome i)
  {x.history with current := {x.history.current with gross := gross, qualifying := included}}

def siteContract (x : CertifiedWorks) :=
  Conform.coveredContract x.written x.wages x.employerTax x.employeeBenefits x.sharedPersonnel x.records x.agrees3511
def agencySite (x : CertifiedWorks) : Conform.Site :=
  {x.location with
    certifiedAgency := Conform.certified x.filing.filer
    employeeWorksUnderQualifyingContractAtSite := x.location.employeeWorksUnderQualifyingContractAtSite && siteContract x}

structure ServiceOrganization where
  certified : Bool
  continuingRequirements : Bool
  publish : Bool
  bondYear : Nat
  requiredBondCents : Nat
  auditDate : California.Date
  assertionBy : California.Date
  lateSince : Option California.Date
  roles3511 : Option Conform.PayrollRoles
  deriving Repr, DecidableEq, ToJson
def certifiedOrganization (x : CertifiedWorks) : ServiceOrganization :=
  let q := x.filing
  let deadline := Procedure.monthEndAfter x.quarterEnd 2
  let timely := (x.filed.any (·.stamp ≤ deadline.stamp)) && q.timelyQuarterlyAssertionAndAttestation
  let late := !timely && x.today.stamp > deadline.stamp
  ⟨Conform.certified q.filer,
    x.groupCombined && !late && Conform.ongoing q,Conform.publishNameAddress q.filer,
    Conform.precedingBondBasisYear x.today,Conform.requiredBondCents q.group3511LiabilityCents,
    Procedure.months x.yearEnd 6,deadline,if late then some deadline else none,
    (Conform.employerRoles (agencySite x)).toOption⟩

inductive PublicEntityResult where
  | partnership (qualifying gross : Nat) (us : Option Conform.Classification) (ca : Option Conform.Classification)
  | agency (result : ServiceOrganization)
  deriving Repr, DecidableEq, ToJson

def energyStreams : PtpValuation :=
  ⟨Conform.energyPartnership 890000 false,2025,500,[⟨.dividend,.direct,890000,0,0,0⟩,
    ⟨.other,.qualifiedPower,10000,0,500,1000⟩,⟨.other,.direct,100000,0,0,0⟩],none⟩
def peoOffice : CertifiedWorks :=
  ⟨⟨⟨true,true,true,true,true,true,true,true,false⟩,800000000,40000000,true,true,true⟩,
    Conform.jobCount 85,⟨2025,3,1⟩,⟨2024,12,31⟩,⟨2024,12,31⟩,some ⟨2025,2,28⟩,
    true,true,true,true,true,true,true,true⟩

theorem energy_partnership_effective :
    (Conform.ptp (ptpWithReceipts energyStreams)).company ∧
    !(Conform.ptp (ptpWithReceipts {energyStreams with year := 2026})).company ∧
    (certifiedOrganization peoOffice).requiredBondCents = 40000000 := by decide +kernel

def publicIncomeRevenueValue (x : PtpValuation) : PublicEntityResult :=
  let p := ptpWithReceipts x
  let us := (Conform.classifyPublic p).toOption
  let state := x.separateCA.bind (fun t => (Conform.classifyPublic t).toOption)
  .partnership p.current.qualifying p.current.gross us (if x.separateCA.isNone && x.year == 2025 then us else state)

def organizationContractValue (x : CertifiedWorks) : PublicEntityResult :=
  .agency (certifiedOrganization x)


def publicIncomeRevenueRows (x : PtpValuation) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let p := ptpWithReceipts x
  let c := p.current
  let b := Conform.ptp p
  let valueFor (k : Conform.QIncome) := val (Conform.qualifyingType x.year k) (ptpAccumulated x fun i => classifyPtpIncome i == k)
  let energy (key : Receipt70524) := val true (ptpAccumulated x fun i => i.stream == key && Conform.qualifyingType x.year (classifyPtpIncome i))

  List.flatten
    [[[ok b.company],
      [ok b.publicPartnership],
      [ok p.establishedMarket],
      [ok p.readilyTradableOrSubstantialEquivalent],
      [ok b.incomeRoute],
      [ratioIf true c.qualifying c.gross],
      [ok (p.ricIfDomestic && !p.specialCommodityException)],
      [val true c.qualifying],
      [val true c.qualifying],
      [valueFor (.interest false false)],
      [valueFor .dividend],
      [valueFor .realRentAsModified],
      [valueFor .dispositionOfReal],
      [valueFor .eligibleResourceOrTransport, valueFor .extra70524],
      [energy .mineral],
      [energy .fuel, energy .aviationNew],
      [energy .fuel, energy .aviationNew],
      [energy .hydrogen],
      [energy .qualifiedPower, energy .carbonCapture],
      [energy .qualifiedPower],
      [energy .carbonCapture],
      [energy .advanced45J],
      [energy .thermalOrElectric],
      [energy .property48],
      [valueFor .gainOnPropertyHeldForEligibleIncome],
      [valueFor .commoditiesOfSpecialPartnership],
      [energy .mineral],
      [valueFor (.interest true true), valueFor (.interest true false)],
      [valueFor (.interest true true), valueFor (.interest true false)],
      [valueFor (.interest false true)],
      [valueFor .realRentAsModified],
      [valueFor .realRentAsModified],
      [ok (Conform.attributePartnerStockForRent x.partnerBps)],
      [valueFor .eligible851or856],
      [valueFor .dispositionOfReal],
      [ok (!Conform.passes90 c)],
      [ok (!Conform.passes90 c)],
      [ok c.inadvertentFinding],
      [ok c.curedInReasonableTime],
      [ok c.agreedAdjustmentOrPayment],
      [ok (!Conform.passes90 c && Conform.safeYear c)]],
     List.replicate 3 [ok b.assetsForStockThenLiquidation],
     [[ok b.binding1987],
      [ok b.binding1987],
      [ok p.history.existing10211],
      [ok p.history.neverCorporate1988Through1997EvenIgnoring90],
      [ok p.history.electedAndConsentedFirstYearAfter1997],
      [ok p.history.substantialNewLineSince1997],
      [val b.binding1987 b.partnershipTaxUS],
      [val b.binding1987 p.activeBusinessGrossIncludingLowerTiers],
      [val b.binding1987 b.partnershipTaxUS],
      [ok p.history.everRevoked]]]

def organizationContractRows (x : CertifiedWorks) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let d := certifiedOrganization x
  let q := x.filing
  let f := q.filer
  let site := agencySite x

  [[ok d.certified],
   [ok (Conform.qualifications f)],
   [ok f.statusBackgroundExperienceLocationAudits],
   [ok f.agreesBondReview],
   [ok f.agreesReporting],
   [ok f.accrualOrApproved],
   [ok f.agreesPeriodicVerification],
   [ok f.agreesTimelyWrittenNotice],
   [ok d.continuingRequirements],
   [ok (q.acceptableBondCents ≥ d.requiredBondCents)],
   [ok (q.mostRecentIndependentAuditProvided && q.timelyQuarterlyAssertionAndAttestation)],
   [ok (q.acceptableBondCents ≥ d.requiredBondCents)],
   [pay true d.requiredBondCents],
   [pay true (min 100000000 ((q.group3511LiabilityCents+19)/20))],
   [val true 50000],
   [ok (q.mostRecentIndependentAuditProvided && q.timelyQuarterlyAssertionAndAttestation)],
   [ok q.mostRecentIndependentAuditProvided],
   [dateIf true d.assertionBy],
   [ok q.timelyQuarterlyAssertionAndAttestation],
   [ok x.groupCombined],
   [day d.lateSince],
   [dateIf true d.auditDate],
   [checkIf (!d.continuingRequirements) "Discretionary suspension or revocation"],
   [ok (Conform.worksite site)],
   [ok (Conform.worksite site)],
   [ok (siteContract x && site.employeeWorksUnderQualifyingContractAtSite)],
   [ok (Conform.worksite site)],
   [ok (siteContract x && site.employeeWorksUnderQualifyingContractAtSite)],
   [ok x.wages],
   [ok x.employerTax],
   [ok x.employeeBenefits],
   [ok x.sharedPersonnel],
   [ok x.records],
   [ok x.agrees3511],
   [ok (Conform.worksite site)],
   [ok d.publish],
   [ok d.certified],
   [ok f.suspendedOrRevoked],
   [checkIf d.certified "§3511 employer treatment"],
   [checkIf d.certified "§3511 employer treatment"]]

inductive PublicAndPayrollQuestion where
  | publicIncomeRevenue (facts : PtpValuation)
  | organizationContract (facts : CertifiedWorks)
  deriving Repr, ToJson, FromJson

def publicAndPayrollPlan : PublicAndPayrollQuestion → Plan TradeEffect
  | .publicIncomeRevenue x => ⟨"US:7704",publicIncomeRevenueRows x⟩
  | .organizationContract x => ⟨"US:7705",organizationContractRows x⟩

abbrev publicAndPayrollRule := readPlan publicAndPayrollPlan
theorem publicAndPayroll_cases (k : String) (x : PublicAndPayrollQuestion) (v : Judgments TradeEffect) :
    resolve (publicAndPayrollRule k) x = some v ↔ permits (publicAndPayrollRule k) x v :=
  prescribed_effect _ _ _

def publicAndPayrollAnswer (x : PublicAndPayrollQuestion) :=
  some (match x with
    | .publicIncomeRevenue q => publicIncomeRevenueValue q
    | .organizationContract q => organizationContractValue q)

def publicAndPayrollCalcRule (k : String) (x : PublicAndPayrollQuestion) : Option (Resolution PublicEntityResult) := do
  let ok : Bool := match x with
    | .publicIncomeRevenue _ => k == "US:7704"
    | .organizationContract _ => k == "US:7705"
  guard ok
  let r ← publicAndPayrollAnswer x
  return .onlyWhen true r r

theorem publicAndPayrollCalc_exact (k : String) (x : PublicAndPayrollQuestion) (r : PublicEntityResult) :
    resolve (publicAndPayrollCalcRule k) x = some r ↔ permits (publicAndPayrollCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
