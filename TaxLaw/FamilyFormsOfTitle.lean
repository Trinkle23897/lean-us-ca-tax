import TaxLaw.ChangingALandInterest
import TaxLaw.CompanyBusinessTests
import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RealEstateLaw
open ReturnsAndCollectionLaw (resolve)

deriving instance Repr, ToJson, FromJson for Title.Spousal, Title.Partnership, Title.ClosedFamily, Title.Finance, Title.NoChange

/-- The event constructor includes the required relationship, including
    the distinction between a former partner and a current partner. -/
def pairedTitleTransfers (x : Title.Spousal) : List Finding :=
  [instructionIf (Title.eligiblePair x) "Exclude the pair's transfer. Illustrations are nonexclusive.",
   instructionIf (x == .trusteeForSpouseOrSurvivorOrBackToSpouse) "Transfer in trust for a partner or survivor, or back from trustee.",
   instructionIf (x == .spouseDeath) "Transfer effective at partner's death.",
   instructionIf (x == .dissolutionOrSeparationDecreeOrSettlementIncludingFormer) "Transfer under separation or dissolution order or property settlement including former partner.",
   instructionIf (x == .coownershipSolelyBetween) "Create, transfer or terminate coownership solely between the pair.",
   instructionIf (x == .entityDistributionInExchangeOnDissolution) "Entity distributes property in exchange for interests on dissolution."]

def partnerReversal (localOnly : Bool) (q : Title.Partnership) : List Finding :=
  let x := if localOnly then {q with stateRegistered297 := false}
    else {q with localRegisteredSameSexAtRegistrationNeitherWithOtherAtTransfer := false}
  let eligible := Title.partners x
  let approved := Title.reversal x
  let claim := instructionIf (eligible && x.reassessedErroneously)
  let granted := instructionIf approved
  let limit : California.Date := if localOnly then ⟨2022,6,30⟩ else ⟨2009,6,30⟩
  whenPlanApplies eligible (pairedTitleTransfers x.transaction) ++
  [dateIf (eligible && (localOnly || x.day <= 20060101)) limit ++ granted "Reverse contrary county reassessment on timely proof. Fee at most cost. Construe liberally.",
   claim "BOE prescribes form after consultation with assessors.",
   claim "Identify property, parties, transfer date and partnership status.",
   claim "Verify claim under penalty of perjury.",
   claim "Submit proof of registration by transfer date.",
   granted "Apply from filing year's lien date. No earlier refund.",
   granted "Restore pre-transfer base with both adjustments.",
   granted "Annual §51 inflation.",
   granted "Intervening new construction."]

def exclusionParagraph : Title.NoChange → Nat
  | .coownersTitleOnly .. => 1
  | .toOrFromEntityTitleOnly .. => 2
  | .perfectTitle => 3
  | .securityOrTrusteeReplacement => 4
  | .trustIntoBySettlorSpousePartnerOrBack .. | .trustCreatedOrEndedReversionRetained .. => 5
  | .termOrLifeReserved .. => 6
  | .jointTransfer .. => 7
  | .lessor .. => 8
  | .financialInstitutionCollectiveUnits => 9
  | .cooperative .. => 10
  | .historicalCoowners .. => 11
  | .sameDenominationSpecifiedCorporations => 12
  | .correctedDeedOriginalPartiesAndRelation => 13
  | .deathCourtOrderForMinorChildrenOrSiblingsPrincipalHomeMaintained => 14
  | .inheritedChildOrWardHome .. => 15
  | .subjectToSublease .. => 16
  | .rdp .. => 17
  | .parentCompany .. => 50

def retainedTitleRows (q : Title.NoChange) : List Finding :=
  let ok := Title.statutoryExclusion q
  let idx := exclusionParagraph q
  let reason := fun (i : Nat) => instructionIf (idx == i)
  let p : Title.Partnership := match q with
    | .rdp r => r
    | _ => ⟨0,false,false,.outside,false,none,false⟩
  let h : Title.ClosedFamily := match q with
    | .parentCompany r => r
    | _ => ⟨0,false,false,false,0⟩
  let localPair := p.localRegisteredSameSexAtRegistrationNeitherWithOtherAtTransfer
  let company := idx == 50
  [instructionIf ok "Exclude from ownership change." ++ instructionIf (!ok) "The claimed §62 ground fails.",
   reason 1 "Title form only. Preserve each coowner’s proportion.",
   reason 2 "Proportions in each parcel unchanged after entity transfer. Exclude §64(b) transactions from this route.",
   reason 3 "Perfect title.",
   reason 4 "Security interest or change of trustee.",
   reason 5 "Trustor, spouse or partner transfers with present benefit or revocability, retransfer, or retained reversion with others’ interests at most twelve years.",
   reason 6 "Reserved term or life estate. Test again at termination except qualifying trust or spousal transfer.",
   reason 7 "Transferors must remain joint tenants.",
   reason 8 "Transferred lessor interest with remaining term including options of at least 35 years.",
   reason 9 "Units of a financial institution’s collective investment fund.",
   reason 10 "Specified housing finance, approvals and transferee income eligibility. Later ineligible transfer subject to reassessment.",
   reason 11 "Historic shared exempt home. Apply by March 26, 1982. No refund before 1980–81.",
   reason 12 "Specified religious corporations under same denomination.",
   reason 13 "Correct deed to true intent between original parties with unchanged relationship.",
   reason 14 "Intrafamily court order after death preserving principal home for minors.",
   reason 15 "Disabled children or wards, five years disability and occupancy, continued residence, group AGI at most $20,000. Special 1984–85 deadline 30 days after later notice or fiscal close.",
   reason 16 "Possessory interest encumbered by sublease longer than half the remaining lease including options."] ++
  partnerReversal false p ++ partnerReversal true p ++
  [instructionIf localPair "Local registration on qualifying terms. Transfer January 2000 through June 26, 2015.",
   instructionIf localPair "Same sex when registered.",
   instructionIf localPair "Neither married nor registered with another on transfer.",
   instructionIf (company && ok && h.parentToChildStockOnDeath) "Exclude qualifying property when parent’s death transfers stock to child.",
   reason 50 "Report claims and excluded amounts quarterly to BOE.",
   reason 50 "Limited to the qualified parcel.",
   reason 50 "Test both corporation and property.",
   reason 50 "Require all corporation conditions.",
   countIf (company && h.dateCreated >= 19750301 && h.dateCreated <= 19861106) h.dateCreated,
   reason 50 "Corporation owns the qualifying property.",
   instructionIf (company && h.onlyParentsAndTheirChildrenEverOwned) "Only parents and their children ever held stock.",
   reason 50 "Test residence and adjusted value.",
   instructionIf (company && h.parentalPrincipalHomeAndChildContinuousSinceCreation) "Parents’ principal home and child resident continuously from formation.",
   amountIf company h.adjustedValueBeforeFinalParentDeath ++ instructionIf (company && h.adjustedValueBeforeFinalParentDeath <= 1000000) "Within ceiling immediately before death of last parent."]

structure DeedAnalysis where
  event : InterestEvent
  exemption : Option Title.NoChange := none
  betweenSpouses : Title.Spousal := .outside
  subleaseStep : LeaseEvent := .created
  deriving Repr, ToJson, FromJson

def classifiedDeed (x : DeedAnalysis) : Option Title.Extent := do
  let .extent base ← resolve (transferAnalysis "61") x.event | none
  if x.exemption.any Title.statutoryExclusion || Title.eligiblePair x.betweenSpouses then
    return .excluded
  return base

def interestParagraph (x : DeedAnalysis) : Nat :=
  match x.event with
  | .rental q =>
    match q.action with | .created => 6 | .terminated => 7 | .lesseeSells => 8 | .lessorSells => 9
  | .transfer t _ =>
    match t with
    | .mineral => 1
    | .newTaxablePossessionExemptRealty => 2
    | .optionOnly => 3
    | .renewOrExtend _ => 4
    | .assign _ => 5
    | .subleaseExemptRealty true .. => 15
    | .subleaseExemptRealty false .. =>
      match x.subleaseStep with | .created => 12 | .terminated => 13 | _ => 14
    | .joint => 16
    | .inCommon => 17
    | .lifeOrSimilarEnds => 18
    | .trustIrrevocable .. => 19
    | .cooperative .. => 20
    | .entityAndPerson => 21
    | _ => 0
  | _ => 0

def specificDeedChange (x : DeedAnalysis) : List Finding :=
  let outcome := classifiedDeed x
  let idx := interestParagraph x
  let has := fun (n : Nat) => instructionIf (idx == n)
  let lease := match x.event with | .rental q => some (effectiveLease q) | _ => none
  [instructionIf (outcome == some .excluded) "Apply exclusion before the §61 list." ++ instructionIf (outcome == some .changedInterestOnly || outcome == some .mineralOnly) "Reappraise changed interest." ++ instructionIf (outcome == some .atEndUsingNewReasonablyAnticipatedTerm) "Defer until anticipated term ends." ++ reviewIf (outcome.isNone || outcome == some .unlisted) "Check §60, §§62–66 and applicable exclusions.",
   has 1 "Any mineral production or extraction term. Preserve balance of property.",
   instructionIf (idx >= 2 && idx <= 5) "Taxable possession of exempt property. Any term.",
   has 3 "Granting option alone is neither renewal nor extension.",
   has 4 "If within assessed anticipated term, defer and establish a new anticipated term.",
   has 5 "Assignment transfers all rights.",
   has 6 "Creation with options totaling at least 35 years.",
   has 7 "Termination with original term including options at least 35 years.",
   has 8 "Lessee transfer with 35 years or more remaining with options.",
   has 9 "Lessor transfer with fewer than 35 years remaining with options.",
   countIf lease.isSome ((lease.map (·.monthsIncludingOptions)).getD 0) ++ instructionIf lease.isSome "Limit to affected property.",
   instructionIf (lease.any (·.leasedLandForExemptHomeFrom1979ExceptPart13And229)) "Conclusive renewal option at least 35 years.",
   has 12 "New sublease exceeds half the remaining possessory term including options.",
   has 13 "Original term of terminated sublease exceeds half the lease remainder including options.",
   has 14 "Remaining sublessee term exceeds half the remaining lease including applicable options.",
   has 15 "Transfer of underlying possession with sublease at most half remaining term.",
   has 16 "Joint tenancy except §§62(f), 63 and 65.",
   has 17 "Tenancy in common subject to stated exceptions.",
   has 18 "Remainder or reversion possession at end of prior interest except §§62(d), 63.",
   has 19 "Revocable trust now irrevocable and interest vests outside trustor and spouse.",
   has 20 "Cooperative stock conferring exclusive possession subject to §62(i).",
   has 21 "Transfer between entity and person subject to other exclusions."]

def homeCompanyTransfer (value : Nat) : Title.NoChange :=
  .parentCompany ⟨19861106,true,true,true,value⟩

def assignedHomeLease (elapsed : Nat) : DeedAnalysis :=
  { event := leasedSeller elapsed false }

theorem one_month_flips_the_lessor_transfer :
    classifiedDeed (assignedHomeLease 60) = some .excluded ∧
    classifiedDeed (assignedHomeLease 61) = some .changedInterestOnly ∧
    classifiedDeed { (assignedHomeLease 61) with betweenSpouses := .coownershipSolelyBetween } =
      some .excluded := by decide +kernel

theorem corporate_home_cap_is_on_entire_qualified_parcel :
    Title.statutoryExclusion (homeCompanyTransfer 1000000) = true ∧
    Title.statutoryExclusion (homeCompanyTransfer 1000001) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
