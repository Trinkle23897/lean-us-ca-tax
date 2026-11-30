import TaxLaw.WaterRecords
import TaxLaw.CompanyBusinessTests
import TaxLaw.RegulatedIncomeAdjustments

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw

structure EdgeFactsForItem where
  line : ForeignLine
  domesticSalesRatherThanExportTrade : Bool
  commonlyControlled : Bool
  dividend : RelatedDividend
  saleTerritory : Multistate.Territory
  localNetIncomeTax : Bool
  localAssignmentRules : Bool
  saleMayBeTaxed : Bool
  saleToIncludedCompany : Bool
  deriving Repr, ToJson, FromJson

def edgeScopeRows (s : EdgeFactsForItem) : List Finding :=
  let x := s.line.item
  let group := x.groupFacts
  let qualified := lineAvailable x
  let member := qualified && x.inWorldwide
  let r := edgeAmount s.line
  let avg := usAverage x
  let whole := member && allWithin x == some true
  let special := member && x.discOrExportTrade
  let part := member && allWithin x == some false
  let cfc := part && x.cfc
  let q := cfcRatio x
  let d := s.dividend
  let related := presumedBusiness d
  let agrees := qualified && d.recipientIncluded
  let votes := d.votes
  let domestic := Multistate.insideUS s.saleTerritory
  let localFormula := Multistate.stateRules s.localNetIncomeTax s.localAssignmentRules
  [ratableAdjustment r.isSome (r.getD (0,1)).1 (r.getD (0,1)).2 ++
     reviewIf r.isNone "Check election period, eligibility, missing factors and overlap.",
   balanceIf whole x.worldwideItem,
   instructionIf (special && s.domesticSalesRatherThanExportTrade) "DISC in full.",
   ratioIf (member && !x.bank && avg.total > 0) avg.here avg.total ++
     instructionIf (whole && !x.bank && avg.total > 0 && 5*avg.here ≥ avg.total) "US average reaches 20 percent.",
   instructionIf (member && Multistate.insideUS x.territory && !x.election931to934) "Domestic, no possessions election.",
   instructionIf (special && !s.domesticSalesRatherThanExportTrade) "Export trade corporation in full.",
   instructionIf part "Apply US books and any CFC inclusion.",
   balanceIf part x.booksUSItem,
   ratioIf cfc q.here q.total ++
     ratableAdjustment (cfc && r.isSome) ((x.worldwideItem-x.booksUSItem)*q.here) q.total,
   instructionIf cfc "Use tax-year figures under the applicable federal provisions.",
   amountIf cfc x.caSubpartF,
   balanceIf cfc x.currentEP,
   amountIf (qualified && !x.inWorldwide) 0,
   reviewIf (cfc && q.here > 0 && !coordinated s.line) "Establish the residual after US items." ++
     instructionIf (cfc && q.here > 0 && r.isSome) "Full US line enters only once.",
   instructionIf true "Definitions extend to §24411.",
   instructionIf s.commonlyControlled "Affiliated under §25105.",
   instructionIf (group.taxpayerSubjectToPart11 && group.filedDiscoveryConsent && group.dividendAgreement)
     "Qualified taxpayer.",
   instructionIf group.filedDiscoveryConsent "Return includes deposition and reasonable subpoena production consent.",
   instructionIf (agrees && related == some true) "Presume dividend is business income." ++
     reviewIf (agrees && related.isNone) "Validate voting and input or output fractions.",
   ratioIf (agrees && related.isSome && d.sameGeneralLine && 2*votes.here > votes.total) votes.here votes.total,
   instructionIf (agrees && related.isSome && d.purchaseAndSupplyBothDirections.any Multistate.significant)
     "At least 15 percent of input or output on either side.",
   instructionIf (agrees && related == some false) "Classify independently.",
   instructionIf (qualified && domestic && localFormula) "Use that state's factor definitions and assignment rules." ++
     instructionIf (qualified && domestic && !localFormula) "Apply California Article 2 to factor assignment.",
   instructionIf (qualified && Multistate.usAssignedSale s.saleTerritory s.saleMayBeTaxed s.saleToIncludedCompany)
     "May count sale in assigning the US amount.",
   instructionIf domestic "In the 50 states or DC.",
   instructionIf qualified "Treat §25101 references as embracing this computation."]

def internationalItem (basisPoints : Nat) : EdgeFactsForItem :=
  ⟨twoStreams 100 30,false,true,inputSeller basisPoints,.state,true,false,true,false⟩

def federalAuditTreatment (p : BoardAudit) : List Finding :=
  let x := examineEdge p
  [instructionIf (x.any (·.mustExamine)) "Examine water's-edge returns.",
   instructionIf (x.any (·.allocationPower)) "Redistribute or apportion related items to prevent avoidance or reflect income." ++
     instructionIf (x.any (·.commensurateIncome)) "Intangible consideration commensurate with income.",
   instructionIf (x.any (·.generallyUse482WithoutOALReview)) "Generally use IRS §482 procedures without OAL review.",
   instructionIf (x.any (·.presumeNoFurther)) "Presume no further adjustment." ++
     instructionIf (x.any (·.presumeNoAdjustment)) "Presume no adjustment." ++
     instructionIf (x.any (·.noInferenceFromAbsence)) "Absence of an IRS audit creates no inference." ++
     instructionIf (x.isSome && p.subject && p.affects25110 && (p.determination482orN == .detailNoMadeOrProposed ||
       p.determination482orN == .detailAdjustment) &&
       (p.demonstratedError || p.demonstratedMinimalChange || p.sameResultUnderOtherSections)) "Presumption overcome.",
   instructionIf x.isSome "Use date of first FTB contact about an examination."]

theorem supply_threshold_is_inclusive :
    presumedBusiness (internationalItem 1499).dividend = some false ∧
    presumedBusiness (internationalItem 1500).dividend = some true ∧
    edgeAmount (internationalItem 1500).line = some (3770000,100) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
