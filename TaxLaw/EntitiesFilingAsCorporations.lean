import TaxLaw.CompanyBusinessTests
import TaxLaw.OrganizedAndDoingBusiness
import TaxLaw.PartnershipAssessment

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ConstructionLaw (Classified PriorAssociation association covered listedBusiness ActivePair activeAcross statusFor)
open California (Date)

structure CorporateDesignation where
  route : Classified
  eligibleHistory : Option PriorAssociation
  deriving Repr, ToJson, FromJson

def classifiedRoute (x : CorporateDesignation) : Option Classified := do
  let r := x.route
  if r.yearBegins < 1997 || x.eligibleHistory.isNone then return r
  let h ← x.eligibleHistory
  guard (r.yearBegins == h.first1997OrLater)
  let (s,_) ← association h
  let org := match r.organization with
    | .exercisesHereLLC _ => .exercisesHereLLC (s.recognized == .corporate)
    | .modernBusinessTrustOrEntityClassifiedAssociation =>
        if s.recognized == .corporate then r.organization else .other
    | _ => r.organization
  return {r with organization := org}

def corporationDefinitionRows (x : CorporateDesignation) : List Finding :=
  let q := classifiedRoute x
  let r := q.getD x.route
  let found := q.bind listedBusiness
  let yes := found == some true
  let newer := r.yearBegins ≥ 1997
  let associationRoute := match r.organization with
    | .nonbankAssociation | .nonprofitNonbank .. | .oldTrust _ |
      .modernBusinessTrustOrEntityClassifiedAssociation => true
    | _ => false
  let h := if newer && q.isSome then x.eligibleHistory else none
  let held := h.any (fun t => Conform.carryClass (covered t))
  let f := (h.bind association).map Prod.fst
  let ignored := f.any (fun v => v.recognized == .ignored)
  let status := instructionIf yes "Included as a corporation."
  [status ++ instructionIf (found == some false) "An express exemption controls." ++
      reviewIf q.isNone "Reconcile the year in the classification and election histories.",
   instructionIf (yes && !newer && associationRoute) "Chapter 3 pre-1997 association or trust.",
   instructionIf (yes && newer && associationRoute) "Chapter 3 association or classified entity.",
   dateIf h.isSome ⟨2014,5,1⟩,
   instructionIf (f.isSome && !held && !ignored) "Match the federal partnership or corporate classification.",
   instructionIf ignored "Disregard generally." ++
      instructionIf (ignored && f.any (·.separateForPurpose)) "Separate treatment for this listed purpose.",
   instructionIf held "Retain the 1992–96 corporate classification until a valid alignment election.",
   countIf newer 1997,
   instructionIf (yes && r.organization == .exercisesHereLLC true) "Include the LLC for the franchise tax.",
   instructionIf (yes && r.organization == .underCourtOrAssignment) "Include court or assignee operation.",
   instructionIf (yes && r.organization == .professional13400) "Include the professional corporation.",
   instructionIf (yes && r.organization == .trust23701d) "Include the qualifying exclusive-purpose trust.",
   instructionIf true "Civil liability of the LLC and its members is governed separately."]

def priorLLC (aligned : Bool) : CorporateDesignation :=
  ⟨⟨.ch2,.exercisesHereLLC false,2025,false⟩,some ⟨2025,.ignored,[1996],true,aligned,"23036"⟩⟩

theorem association_history_before_credit_exception :
    ((classifiedRoute (priorLLC false)).bind listedBusiness) = some true ∧
    ((priorLLC true).eligibleHistory.bind association).map (·.1.recognized) = some .ignored ∧
    ((priorLLC true).eligibleHistory.bind association).map (·.1.separateForPurpose) = some true :=
  by decide +kernel

structure TradingCompany where
  year : Nat
  interest : Conform.PublicInterest
  directReportableGross : ActivePair
  separateLowerTierShares : List ActivePair
  partnershipDue : Date
  ceasedElectedOn : Option Date := none
  deriving Repr, ToJson, FromJson

def publicCompanyStatus (x : TradingCompany) : Option Conform.Classification := do
  guard (x.year≥1998)
  let total := activeAcross (x.directReportableGross,x.separateLowerTierShares)
  let p := {x.interest with
    activeBusinessGrossIncludingLowerTiers := total.1,
    caReportableActiveGrossIncludingLowerTiers := total.2}
  let r ← statusFor p
  guard (x.ceasedElectedOn.all (fun d => d.valid && d.year ≥ 1998 && (!r.binding1987 || d.year > x.year)))
  return r

def partnershipCompanyRows (x : TradingCompany) : List Finding :=
  let r := publicCompanyStatus x
  let old := x.interest.history
  let binding := r.any (·.binding1987)
  let publicStatus := r.any (·.publicPartnership)
  let gross := activeAcross (x.directReportableGross,x.separateLowerTierShares)
  let ended := x.ceasedElectedOn.filter (fun d => d.valid && d.year ≥ 1998 && d.year ≤ x.year)
  [instructionIf (r.any (·.company)) "Apply §7704 corporate classification." ++
     instructionIf (r.any (·.incomeRoute)) "Qualifying income exception." ++
     reviewIf r.isNone "Check effective edition, market, qualifying income and history.",
   instructionIf binding "Displace federal classification as a corporation.",
   instructionIf binding "Electing 1987 partnership.",
   instructionIf (publicStatus && old.existing10211) "Existing partnership.",
   instructionIf (publicStatus && old.neverCorporate1988Through1997EvenIgnoring90) "Pass the historic nonapplication test.",
   instructionIf (publicStatus && old.electedAndConsentedFirstYearAfter1997) "Federal election timely made.",
   instructionIf binding "Federal election binding. No separate state election.",
   instructionIf binding "Consent to the state tax.",
   dateIf (r.isSome && !binding && ended.isSome) (ended.getD x.partnershipDue) ++
     reviewIf (r.isNone && x.ceasedElectedOn.isSome) "Reconcile cessation and the reported election history.",
   amountIf binding ((r.map (·.partnershipTaxCA)).getD 0),
   dateIf (binding && x.partnershipDue.valid) x.partnershipDue ++
     instructionIf binding "Pay at §18633 filing date. Corporate procedures apply. Use gross income under §19147.",
   amountIf binding gross.2,
   amountIf binding 0 ++ instructionIf binding "Exclude this tax from the credit base.",
   instructionIf (old.everRevoked) "Federal revocation binds and cannot be reinstated." ++
     instructionIf binding "Continue in later years absent federal revocation or termination.",
   countIf (x.year≥1998) 1998]

def tieredTrading (grandfathered : Bool) : TradingCompany :=
  ⟨2025,Conform.energyPartnership 899999 grandfathered,(800000,250000),[(200000,150000)],⟨2026,3,16⟩,none⟩

theorem gross_at_both_levels :
    (publicCompanyStatus (tieredTrading true)).map
      (fun q => (q.partnershipTaxUS,q.partnershipTaxCA)) = some (35000,4000) ∧
    (publicCompanyStatus (tieredTrading false)).map (·.company) = some true :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
