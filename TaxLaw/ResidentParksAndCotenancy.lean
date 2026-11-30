import TaxLaw.CompanyBusinessTests
import TaxLaw.MarinasAndTenantParks
import TaxLaw.PortionReassessed

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RealEstateLaw
open ReturnsAndCollectionLaw (resolve)

def treatmentOfTenants (x : Option TenantTreatment) : Finding :=
  let message := match x with
    | some (.sale .excluded) => some "Exclude acquisition."
    | some (.sale .temporarilyProtected) => some "Tenant notice stays reappraisal pending timely compliance."
    | some (.sale .pendingWithoutStay) => some "Acquisition window still open without stay."
    | some (.sale .escape) => some "Window expired. Levy escape assessment."
    | some (.sale .escapeOrSupplemental) => some "Reappraise with escape or supplemental assessment."
    | some (.sale .notShown) | some .notEstablished => some "Claimed route unavailable. Check other exclusions."
    | _ => none
  reviewIf x.isNone "Verify dates, party, percentages and event." ++
    instructionIf message.isSome (message.getD "")

def sitePercentage (r : Option TenantTreatment) : Option (Nat × Nat × Bool) :=
  match r with | some (.laterTransfer p n old) => some (p,n,old) | _ => none

def siteReportItems (dock : Bool) (r : Option TenantTreatment) : List Finding :=
  let annual := match r with | some (.mustReport d ..) => some d | _ => none
  let owner := match r with | some (.mustReport _ d ..) => d | _ => none
  let report := instructionIf annual.isSome
  [optionalDate annual ++ report "Submit annual ownership report to county assessor without recorded deeds.",
   report "Each holder's full name and mailing address.",
   report (if dock then "Situs with berth and dock." else "Unit situs with space number."),
   report "Ownership acquisition date.",
   report (if dock then "HCD decal or serial number or both." else "For manufactured homes include HCD decal or serial and vehicle fee or property tax status."),
   optionalDate owner ++ instructionIf owner.isSome "New owner files §480 or §480.2 statement."]

def tenantParkNotice (x : SiteSale) : List Finding :=
  let action := resolve (parkOrMarina "62.1") x
  let later := sitePercentage action
  let (n,d,old) := later.getD (0,1,false)
  let entity := match x with | .group b => some b | _ => none
  let spaces := match x with | .spaces s => some s | _ => none
  let notices := match x with | .reports true .. => true | _ => false
  let prior := instructionIf old
  [treatmentOfTenants action,
   instructionIf entity.isSome "Require tenant purchasing entity since 1985 and both 51 percent tests since 1989. Since 1998 permit one-year cure with tenant-notice stay." ++ optionalDate ((entity.filter (fun b => b.day.stamp >= 19980101)).map (fun b => ISO.afterMonths b.day 12)),
   optionalDate (spaces.map (fun s => ISO.afterMonths s.firstPurchase 12)) ++ instructionIf spaces.isSome "Since 1985 require five years operation, purchase of 51 percent by tenants and timely resident organization for maintenance and operation.",
   instructionIf later.isSome "Pro rata reset for post-1988 interest change other than protected conversion or §§62, 63, 63.1 or 63.2.",
   ratioIf later.isSome n d ++ instructionIf later.isSome "Denominator includes unissued interests.",
   instructionIf later.isSome "Separate assessment under §2188.10 permitted.",
   prior "For specified 1989–2001 transfers unassessed before 2000 bar escape and supplemental. Supply valuation data for correction from January 2002.",
   prior "Notify of assistance through Controller or FTB for seniors and blind or disabled residents.",
   prior "Cancel outstanding 2000–01 levies. No pre-2002 refund."] ++
    siteReportItems false action ++
    [instructionIf notices "Missing annual report carries §482 penalty.",
     instructionIf true "Facilitate affordable bona fide tenant purchases including nonprofit conversions."]

def tenantMarinaNotice (x : SiteSale) : List Finding :=
  let action := resolve (parkOrMarina "62.5") x
  let later := sitePercentage action
  let (n,d,_) := later.getD (0,1,false)
  [treatmentOfTenants action ++ instructionIf true "Require tenant buying group with both berth and ownership participation at least 51 percent.",
   instructionIf later.isSome "Pro rata ownership change subject to conversion and §§62, 63, 63.1 and 63.2 exclusions."] ++
    siteReportItems true action ++ [instructionIf true "Apply special definitions.",
    instructionIf true "Use Civil Code §800.4 marina.",ratioIf later.isSome n d ++
    instructionIf later.isSome "Include unissued shares in denominator."]

def intermediaryDeadline (x : Replacement.Resale) :=
  ISO.afterMonths x.bought (if Replacement.extraEscrow x then 42 else Replacement.waitMonths x)

def intermediarySale (x : Replacement.Resale) : List Finding :=
  let action := resolve (parkOrMarina "62.2") (.throughIntermediary x)
  let valid := x.bought.stamp >= 19890101 && action.isSome
  let special := valid && Replacement.specialLA x
  let disaster := instructionIf special
  let escrow := valid && Replacement.extraEscrow x
  [treatmentOfTenants action ++ instructionIf valid "Entity including government retransfers under §62.1(a)(1) or at least 51 percent of spaces under (2) within 18 months unless extended.",
   dateIf (valid && x.bought.stamp >= 19930101) (ISO.afterMonths x.bought 36) ++ instructionIf escrow "From 1995 signed purchase and bona fide licensed tenant escrow may extend closing.",
   optionalDate (if escrow then x.tenantSpaceLicensedEscrowContractOpened else none),
   dateIf escrow (intermediaryDeadline x),
   dateIf special (intermediaryDeadline x),
   disaster "Governor’s Northridge declaration and certification in Los Angeles County.",
   disaster "Federal major-disaster finding.",
   disaster "Applies in 1995–96. Earlier specified levies October 1991 through June 1995 need no refund.",
   instructionIf (valid && x.tenantsHoldBothMajorities) "Tenant renters of majority participate through majority ownership.",
   shareIf valid (15*x.originalConsideration+100*x.allowableAccruedInterestAndTaxes) 100 ++ instructionIf valid "Combined fees cannot exceed ceiling.",
   instructionIf (valid && x.intendedAtFilingInWriting) "Written intent with ownership statement stays reappraisal subject to compliance.",
   disaster "Limit assessment under §532(b) or §75.11(d).",
   dateIf special (ISO.afterMonths x.bought 76) ++ disaster "Treat this day as initial assessor report."]

def cotenantSuccession (x : Coresidents) : List Finding :=
  let answer := resolve (survivingOwner "62.3") x
  let before := oneYearBefore x.death
  let rule := instructionIf true
  [instructionIf (answer == some .excludeThisTransfer) "Exclude cotenant transfer." ++ instructionIf (answer == some .noExclusionUnder62point3) "Cotenancy exclusion unavailable." ++ reviewIf answer.isNone "Verify death, prior-year anniversary and dates.",
   instructionIf x.onlyTwoIndividualsJointOrInCommonEntirety "Two persons alone hold all interests.",
   instructionIf x.survivorTakesWholeImmediatelyAtDeath "Survivor immediately owns entire property.",
   dateIf (answer.isSome && x.recordedCotenancySince.stamp <= before.stamp) x.recordedCotenancySince,
   instructionIf x.principalHomeOfBothEligibleForEitherExemptionImmediatelyBefore "Both principal residences immediately before death.",
   dateIf (answer.isSome && x.continuousJointUseSince.stamp <= before.stamp) x.continuousJointUseSince,
   instructionIf x.signedAffidavitUnderPenaltyOfPerjury "Survivor attested continuous year together under penalty of perjury.",
   rule "Permitted succession at death.",
   instructionIf (x.succession == .byWillOrTrust) "Will or trust.",
   instructionIf (x.succession == .intestacy) "Intestate succession.",
   instructionIf (x.succession == .operationOfLaw) "Operation of law.",
   instructionIf x.otherExclusion "Separate exclusion controls.",
   rule "Apply both definitions.",
   rule "Joint tenancy or tenancy in common.",
   rule "Homeowners’ or disabled veterans’ exemption eligibility.",
   dateIf (answer.isSome && x.death.year >= 2013) x.death]

def sixMonthsToClose (day : Nat) : Replacement.Resale :=
  ⟨⟨2022,1,1⟩,⟨2025,7,10⟩,false,true,300000,0,45000,true,some ⟨2025,7,day⟩,some ⟨2024,12,31⟩⟩

theorem escrow_may_close_on_but_not_after_six_month_anniversary :
    resolve (parkOrMarina "62.2") (.throughIntermediary (sixMonthsToClose 1)) = some (.sale .excluded) ∧
    resolve (parkOrMarina "62.2") (.throughIntermediary (sixMonthsToClose 2)) = some (.sale .escapeOrSupplemental) :=
  by decide +kernel

theorem tenant_shortfall_cure_is_specific_to_mobilehome_parks :
    resolve (parkOrMarina "62.1") insufficientOwners = some (.sale .temporarilyProtected) ∧
    resolve (parkOrMarina "62.5") insufficientOwners = some (.sale .notShown) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
