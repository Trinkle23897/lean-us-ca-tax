import TaxLaw.ReviewProcedureCommon
import TaxLaw.CampusAndShelter

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open California (Date)

/-- 26 CFR 53.4965-8. Each row is an item attributable to this transaction.
    The two dates are when the item enters income, proceeds or deductions
    under the indicated accounting method, including a deemed short year. -/
structure ShelterItem where
  cashDate : Date
  establishedMethodDate : Option Date
  grossIncome : Nat
  chapter1DeductionIfTaxable : Nat
  otherSubtitleDTax : Nat
  considerationForExemptFacilitation : Nat
  additionalDesignatedProceeds : Nat
  giftOutsideOtherProceeds : Nat
  deriving Repr, ToJson, FromJson

inductive EntryAction where
  | committedEntity | votedYes | merelyRecommended | abstained | votedNo | implementedOnly
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One row per distinct decision maker on entry. Actual and constructive
    knowledge concern the facts available to that person upon approval. -/
structure EntryDecision where
  authorityToCommitIndividuallyOrCollectively : Bool
  action : EntryAction
  knewProhibited : Bool
  factsWouldInformReasonablePerson : Option Bool
  deriving Repr, ToJson, FromJson

def EntryDecision.chargeable (d : EntryDecision) : Option Bool :=
  if !d.authorityToCommitIndividuallyOrCollectively ||
      (d.action != .committedEntity && d.action != .votedYes) then some false
  else if d.knewProhibited then some true
  else d.factsWouldInformReasonablePerson

/-- 2025 calendar-year non-plan entity and managers. The entity is a party
    under §53.4965-4. A prohibited reportable transaction on entry uses
    its entry classification even if it is later listed. -/
structure ShelterBooks where
  kind : ExemptStructure
  status : ShelterClass
  entered : Date
  partyAnyTimeThisYear : Bool
  establishedNoncashMethod : Bool
  cashForPreAndPostListing : Bool
  items : List ShelterItem
  entryDecisions : List EntryDecision
  deriving Repr, ToJson, FromJson

def shelteredAmounts (x : ShelterBooks) : Option ListedParticipation := do
  let party : ListedParticipation :=
    ⟨x.kind,x.status,x.entered,x.partyAnyTimeThisYear,false,0,0,0⟩
  guard (party.withEntityTax && x.entered.valid)
  let start ← match x.status with
    | .laterListed d => if d.valid && d.stamp > x.entered.stamp then some d else none
    | _ => some x.entered
  if x.status == .none || start.year > 2025 || (party.later && !x.partyAnyTimeThisYear) then
    return party
  let cash := !x.establishedNoncashMethod ||
    (party.later && start.year == 2025 && x.cashForPreAndPostListing)
  let mut income : Int := 0
  let mut proceeds := 0
  for row in x.items do
    let recognized ← if cash then some row.cashDate else row.establishedMethodDate
    guard recognized.valid
    if recognized.year == 2025 && (!party.later || start.stamp ≤ recognized.stamp) then
      income := income + row.grossIncome - row.chapter1DeductionIfTaxable - row.otherSubtitleDTax
      proceeds := proceeds + row.considerationForExemptFacilitation +
        row.additionalDesignatedProceeds + row.giftOutsideOtherProceeds
  let decisions ← if !party.later && x.entered.stamp > 20060517 then
      x.entryDecisions.mapM EntryDecision.chargeable else some []
  let approvals := (decisions.filter id).length
  return {party with
    remainsPartyDuringYear := true
    knewOrShouldHaveKnownOnEntry := approvals > 0
    allocableNetAfterTax := income.toNat
    allocableProceeds := proceeds
    knownApprovalsThisYearByDistinctManagers := if x.entered.year == 2025 then approvals else 0}

def shelterTerms (x : ShelterBooks) : Findings :=
  match shelteredAmounts x with
  | none => [showIf true (.missing
      "Non-plan entity, entry and listing dates, short-year recognition dates and each approving manager's knowledge")]
  | some p =>
    match priceParticipation p with
    | none => [showIf true (.missing "Effective participation and listing dates")]
    | some a =>
      (a.allocationStarts.toList.map (fun d => showIf true (.date d))) ++
      [showIf true (.units "Gross proceeds in the taxable period, dollars" p.allocableProceeds),
       showIf true (.units "Nonnegative net income after other taxes, dollars" p.allocableNetAfterTax),
       showIf true (.units "Entity excise, dollars" a.entityLevyDollars),
       showIf true (.units "Separate manager levies in 2025, combined dollars" a.managersLevyDollars)]

def laterBooks : ShelterBooks :=
  ⟨.under501,.laterListed ⟨2025,8,1⟩,⟨2010,5,21⟩,true,true,true,
    [⟨⟨2025,7,31⟩,some ⟨2025,7,31⟩,500,0,0,500,0,0⟩,
     ⟨⟨2025,8,1⟩,some ⟨2025,7,31⟩,36000,14000,2000,36000,0,4000⟩],
    [⟨true,.votedYes,true,none⟩,⟨true,.abstained,true,none⟩]⟩

def shelterRule : ReviewEvidence.Rule := ReviewEvidence.rule shelterTerms laterBooks

theorem shelter_short_year_and_approval :
    (shelteredAmounts laterBooks >>= priceParticipation) =
      some ⟨some ⟨2025,8,1⟩,6300,0,false⟩ ∧
    (shelteredAmounts {laterBooks with cashForPreAndPostListing := false} >>= priceParticipation) =
      some ⟨some ⟨2025,8,1⟩,0,0,false⟩ ∧
    (shelteredAmounts {laterBooks with entered := ⟨2025,1,1⟩, status := .confidential}
      >>= priceParticipation) = some ⟨some ⟨2025,1,1⟩,30375,20000,true⟩ ∧
    EntryDecision.chargeable ⟨true,.votedYes,false,none⟩ = none := by decide +kernel

/-- Each nonoverlapping affiliate lot has an attributed ownership or
    governance record. Trust lots are split when control reaches only a
    portion of corpus. Holdings include §318(a)(2) attribution. -/
inductive CampusControl where
  | exemptStockCorporation (voteBP valueBP : Nat)
  | nonstock (appointmentWithRemovalOrRecurringBP : Nat) (canCompelOrVetoSpendingOrSignificantAct : Bool)
  | trust (substantiallySoleForIncomeAndPrincipal pooledIncome contributedOrDemandableLot : Bool)
  | fundedEmployeePlan | unfundedCampusBenefitTrust | excludedUnder53_4968_3_a2
  deriving Repr, ToJson, FromJson

structure CampusLot where
  amounts : CampusAffiliate
  control : CampusControl
  supporting509a3 : Bool := false
  typeIIIOn20171231 : Bool := false
  controlsSchoolOrSupportedBySchool : Bool := false
  commonControllersSchoolBoardBP : Nat := 0
  otherBoardControlledBP : Nat := 0
  earmarkedForSchool : Bool := false
  schoolCanDrawAtWill : Bool := false
  otherwiseFairlyAttributable : Bool := false
  deriving Repr, ToJson, FromJson

/-- §53.4968-3(d)(1) applies the largest inclusion among overlapping
    relations. Amounts here are distinct lots after any reasonable,
    consistent multi-school allocation. Each lot belongs to one school. -/
def campusLot (x : CampusLot) : Option CampusAffiliate := do
  guard (x.commonControllersSchoolBoardBP ≤ 10000 && x.otherBoardControlledBP ≤ 10000)
  let controlled : Bool ← match x.control with
    | .exemptStockCorporation v p => if max v p ≤ 10000 then some (max v p > 5000) else none
    | .nonstock a veto => if a ≤ 10000 then some (veto || a > 5000) else none
    | .trust sole pooled lot => some (sole || pooled || lot)
    | .unfundedCampusBenefitTrust => some true
    | _ => some false
  let excluded := match x.control with
    | .fundedEmployeePlan | .excludedUnder53_4968_3_a2 => true
    | _ => false
  let supporting := x.supporting509a3 && !x.typeIIIOn20171231
  let common := x.commonControllersSchoolBoardBP > 5000 && x.otherBoardControlledBP > 5000
  let available := x.earmarkedForSchool || x.schoolCanDrawAtWill || x.otherwiseFairlyAttributable
  let related := x.supporting509a3 || x.controlsSchoolOrSupportedBySchool || common
  let relation : AffiliationRule :=
    if excluded then .unrelated else if controlled then .controlled
    else if supporting then .supporting else if related && available then .supported
    else .unrelated
  return {x.amounts with relation, intendedOrAvailable := available}

structure EndowmentLots where
  /-- School-level counts, with only the institution's own accounts. -/
  school : CampusPortfolio
  affiliates : List CampusLot
  restructuredToReduceCountedValues : Bool
  deriving Repr, ToJson, FromJson

def endowed (x : EndowmentLots) : Option SchoolEndowment := do
  guard (x.school.accounts.all (fun a => a.relation == .own && a.notCountedForAnotherInstitution))
  let extra ← x.affiliates.mapM campusLot
  campusTax {x.school with accounts := x.school.accounts ++ extra}

def campusTerms (x : EndowmentLots) : Findings :=
  let after := x.school.year > 2025
  let mandate := [showIf after (.duty "Treasury prescribes needed anti-avoidance guidance under §4968(h)")]
  if after && x.restructuredToReduceCountedValues then
    mandate ++ [showIf true (.missing "Applicable restructuring guidance and amounts attributable under that guidance")]
  else match endowed x with
    | none => [showIf true (.missing "2025 or 2026 school counts, own accounts and valid attributed interests")]
    | some y => mandate ++
      [showIf true (.units "Prior year-end nonoperating assets, dollars" y.assets),
       showIf true (.units "Net investment income, dollars" y.net),
       showIf true (.units "Rate in basis points" y.basisPoints),
       showIf true (.units "Institution tax, dollars" y.institutionTaxDollars)]

def thresholdLots (year bp : Nat) : EndowmentLots :=
  let s := campusThreshold year
  let extra := (s.accounts.drop 1).map (fun a =>
    {amounts := a, control := .exemptStockCorporation bp 0 : CampusLot})
  ⟨{s with accounts := s.accounts.take 1},extra,false⟩

def campusRule : ReviewEvidence.Rule :=
  ReviewEvidence.rule campusTerms (thresholdLots 2025 5001)

theorem campus_ownership_and_year :
    endowed (thresholdLots 2025 5001) = campusTax (campusThreshold 2025) ∧
    (endowed (thresholdLots 2025 5001)).map (·.institutionTaxDollars) = some 350000 ∧
    (endowed (thresholdLots 2026 5000)).map (·.institutionTaxDollars) = some 354200 ∧
    (endowed (thresholdLots 2026 5001)).map (·.institutionTaxDollars) = some 1012000 ∧
    endowed (thresholdLots 2026 10001) = none := by decide +kernel

end TaxLaw.ReviewProcedure
