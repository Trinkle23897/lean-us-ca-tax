import TaxLaw.ReviewFederalBasics
import TaxLaw.PublicEntitiesAndAgencies

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (CertifiedWorks agencySite peoOffice certifiedOrganization)

/-- Worksite counts are for the same individual, customer and site, after
    §414(q)(5) exclusions and §301.7705-1(b)(17)(ii) counting adjustments. -/
structure Headcount where
  day : Date
  underContract : Nat
  population : Nat
  deriving Repr, ToJson, FromJson

structure PayrollQuarter where
  firm : CertifiedWorks
  commencementReported : Bool
  newContractDuringSuspension : Bool
  suspensionOnlyUnderPriorContract : Bool
  revocationOrVoluntaryTerminationEffective : Bool
  otherDaysAtSite : List Headcount
  goodFaithWorksiteDesignation : Bool
  deriving Repr, ToJson, FromJson

def payrollSite (x : PayrollQuarter) : Conform.Site :=
  let p := agencySite x.firm
  let s := x.firm.filing.filer
  let prior := s.applied && s.secretaryCertified && x.suspensionOnlyUnderPriorContract
  {p with certifiedAgency := (p.certifiedAgency || prior) && x.commencementReported &&
    !x.newContractDuringSuspension && !x.revocationOrVoluntaryTerminationEffective}

def quarterMet (today : Date) (h : Headcount) :=
  h.day.valid && h.day.year == today.year && h.day.quarter == today.quarter &&
    h.population > 0 && h.underContract ≤ h.population && 100*h.underContract ≥ 85*h.population

def worksiteForQuarter (x : PayrollQuarter) :=
  let p := payrollSite x
  Conform.forCustomer p && (Conform.worksite p || x.goodFaithWorksiteDesignation ||
    x.otherDaysAtSite.any (quarterMet x.firm.today))

def payrollQuarter (x : PayrollQuarter) : Findings :=
  let p := payrollSite x
  let covered := Conform.forCustomer p
  let sole := worksiteForQuarter x
  if !x.firm.today.valid || x.firm.today.stamp < 20190503 || !Conform.validSite p then
    [give (.missing "Applicable date from May 3, 2019 and valid employment counts")]
  else
    [test "Covered for §3511 as to remuneration remitted by the CPEO" covered,
     test "CPEO is exclusive federal employment-tax employer for those remittances" sole,
     whenTrue (covered && !sole) (.duty "The CPEO is liable and another independently determined employer can also be liable"),
     whenTrue sole (.finding "§3511(b) wage-base predecessor and successor treatment on contract entry or exit" true),
     whenTrue (sole && p.coveredCredit) (.units "Reimbursed customer wages for specified credits in input units"
       (min p.paidByAgency p.reimbursedByCustomer))]

def agencyQuarter : PayrollQuarter := ⟨peoOffice,true,false,false,false,[],false⟩

def employerScope : Rule :=
  rule (fun q : Option PayrollQuarter =>
    [give (.duty "Outside §3511 determine employer and employee status independently of §7705")] ++
    withFact "CPEO contract, remittances, IRS notices and headcounts for one customer and site" q payrollQuarter)
    (some agencyQuarter)

theorem excludes_unreported_and_revoked (x : PayrollQuarter) :
    worksiteForQuarter {x with commencementReported := false} = false ∧
    worksiteForQuarter {x with revocationOrVoluntaryTerminationEffective := true} = false :=
  by simp [worksiteForQuarter,Conform.forCustomer,payrollSite]

theorem threshold_once_in_quarter :
    let x := {agencyQuarter with firm := {peoOffice with location := Conform.jobCount 84}}
    worksiteForQuarter x = false ∧
    worksiteForQuarter {x with otherDaysAtSite := [⟨⟨2025,1,31⟩,85,100⟩]} = true ∧
    worksiteForQuarter {x with otherDaysAtSite := [⟨⟨2024,12,31⟩,85,100⟩]} = false :=
  by decide +kernel

def certificationRules : Rule :=
  rule (fun q : Option CertifiedWorks =>
    [give (.duty "Treasury prescribes necessary or appropriate certification regulations"),
     give (.reference "26 CFR 301.7705-1 and 301.7705-2")] ++
    withFact "Controlled-group aggregate prior bond-year liability and acceptable bond" q fun x =>
      let d := certifiedOrganization x
      [give (.units "Bond liability base year" d.bondYear),give (.cents d.requiredBondCents),
       test "Posted bond reaches the required amount" (x.filing.acceptableBondCents ≥ d.requiredBondCents),
       test "Current certification" d.certified])
    (some peoOffice)

theorem bond_april_rollover (x : CertifiedWorks) :
    (certifiedOrganization {x with today := ⟨2025,3,31⟩}).bondYear = 2023 ∧
    (certifiedOrganization {x with today := ⟨2025,4,1⟩}).bondYear = 2024 ∧
    (certifiedOrganization x).requiredBondCents ≤ 100000000 := by
  exact ⟨rfl,rfl,(Conform.ceiling_floor _).2⟩

end TaxLaw.ReviewFederal
