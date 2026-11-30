import TaxLaw.ExemptEmploymentTax

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California

structure CampusAffiliate where
  relation : AffiliationRule
  notCountedForAnotherInstitution : Bool
  intendedOrAvailable : Bool
  nonoperatingAssets : Nat
  netInvestmentBeforeNewItems : Int
  newlyIncludedStudentLoanInterest : Nat
  newlyIncludedFederalResearchRoyalties : Nat
  deriving Repr, ToJson, FromJson

def CampusAffiliate.included (x : CampusAffiliate) :=
  x.notCountedForAnotherInstitution && x.relation != .unrelated && x.relation != .vebaSponsor &&
    (x.relation==.own || x.relation==.controlled || x.relation==.supporting || x.intendedOrAvailable)

/-- 26 USC 4968(a)–(d) (2024). P.L. 119-21 §70415(c) applies the
    new thresholds and additions for years beginning after 2025-12-31. -/
structure CampusPortfolio where
  year : Nat
  eligibleExcludingStateColleges : Bool
  dailyAverageTuitionPayingFTE : Nat
  tuitionPayingFTEInUS : Nat
  allFTE : Nat
  accounts : List CampusAffiliate
  inspect : Nat := 0
  deriving Repr, ToJson, FromJson

structure SchoolEndowment where
  assets : Nat
  net : Nat
  newLoanInterest : Nat
  newRoyalties : Nat
  basisPoints : Nat
  institutionTaxDollars : Nat
  deriving Repr, DecidableEq, ToJson

def campusTax (x : CampusPortfolio) : Option SchoolEndowment := do
  let group := x.accounts.filter (·.included)
  guard ((x.year==2025 || x.year==2026) && group.any (fun q => q.relation==.own))
  let assets := (group.map (·.nonoperatingAssets)).sum
  let net := (group.map (·.netInvestmentBeforeNewItems)).sum
  let loans := (group.map (·.newlyIncludedStudentLoanInterest)).sum
  let royalties := (group.map (·.newlyIncludedFederalResearchRoyalties)).sum
  let school : CharityDuty.School := ⟨x.eligibleExcludingStateColleges,x.dailyAverageTuitionPayingFTE,
    x.tuitionPayingFTEInUS,x.allFTE,assets,net.toNat,(net+loans+royalties).toNat,true⟩
  let b ← (CharityDuty.schoolCheck school).toOption
  return if x.year==2025 then ⟨assets,net.toNat,0,0,b.rateBP2025,b.levy2025⟩
    else ⟨assets,school.netInvestmentFor2026,loans,royalties,b.comparatorRateBP2026,b.conditionalLevy2026⟩

def campusRows (x : CampusPortfolio) : TradeRows :=
  let a := campusTax x
  let ok := a.isSome
  let b := a.getD ⟨0,0,0,0,0,0⟩
  let newer := ok && x.year==2026
  let eligible := ok && b.basisPoints>0
  let rate := fun n => ratioIf (eligible && b.basisPoints==n) n 10000
  let assets := ratioIf ok b.assets x.allFTE
  let value := valueIf ok b.net
  let royalties := valueIf newer b.newRoyalties
  let f := x.accounts[x.inspect]?
  let part := fun (q : CampusAffiliate → Bool) => valueIf (f.any q)
    ((f.map (fun z => if z.included then z.nonoperatingAssets else 0)).getD 0 : Nat)
  [[valueIf ok b.institutionTaxDollars],[ratioIf eligible b.basisPoints 10000],[rate 140],[rate 400],[rate 800],
   [traceIf eligible "Applicable educational institution"],
   [countIf ok x.dailyAverageTuitionPayingFTE,countIf ok (if newer then 3000 else 500)],
   [ratioIf ok x.tuitionPayingFTEInUS x.dailyAverageTuitionPayingFTE],[assets],
   [traceIf x.eligibleExcludingStateColleges "Private institution"],[assets],[valueIf ok b.assets],
   [countIf ok x.allFTE],[countIf ok x.allFTE],[value],[value],[valueIf newer b.newLoanInterest],
   [royalties],[royalties],[royalties],[royalties],[royalties],
   [part (·.included)],[part (fun q => !q.notCountedForAnotherInstitution)],
   [part (fun q => !q.intendedOrAvailable)],[part (·.included)],
   [part (fun q => q.relation==.controlling || q.relation==.controlled)],
   [part (fun q => q.relation==.commonControl)],
   [part (fun q => q.relation==.supported || q.relation==.supporting)],
   [checkIf eligible "Verify affiliate allocation and anti-avoidance determinations"]]

def campusThreshold (year : Nat) : CampusPortfolio :=
  ⟨year,true,3000,2000,4000,
   [⟨.own,true,true,3000000000,25000000,200000,100000⟩,⟨.controlled,true,false,1,0,0,0⟩],1⟩

theorem rate_and_student_income_change_on_january :
    (campusTax (campusThreshold 2025)).map (·.institutionTaxDollars) = some 350000 ∧
    (campusTax (campusThreshold 2026)).map (·.institutionTaxDollars) = some 1012000 := by decide +kernel

inductive ExemptStructure where
  | under501 | charitable170 | tribal | retirement4979 | college529 | deferral457b
  | contribution4973 | able529A | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ShelterClass where
  | listedAtEntry | laterListed (listed : Date) | confidential | contractual | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure ListedParticipation where
  legalKind : ExemptStructure
  status : ShelterClass
  partySince : Date
  remainsPartyDuringYear : Bool
  knewOrShouldHaveKnownOnEntry : Bool
  allocableNetAfterTax : Nat
  allocableProceeds : Nat
  knownApprovalsThisYearByDistinctManagers : Nat
  deriving Repr, ToJson, FromJson

def ListedParticipation.withEntityTax (x : ListedParticipation) :=
  [ExemptStructure.under501,.charitable170,.tribal].contains x.legalKind

def ListedParticipation.later (x : ListedParticipation) :=
  match x.status with | .laterListed _ => true | _ => false

structure ListedAssessment where
  allocationStarts : Option Date
  entityLevyDollars : Nat
  managersLevyDollars : Nat
  aggravated : Bool
  deriving Repr, DecidableEq, ToJson

def priceParticipation (x : ListedParticipation) : Option ListedAssessment := do
  let p := x.partySince
  guard p.valid
  let entered ← match x.status with
    | .laterListed d => if d.valid && d.stamp>p.stamp then some d else none
    | _ => some p
  let applies := x.legalKind != .none && x.status != .none && x.remainsPartyDuringYear && entered.year≤2025
  if !applies then return ⟨none,0,0,false⟩
  let known := !x.later && x.knewOrShouldHaveKnownOnEntry
  let old := p.stamp≤20060517
  let m := x.knownApprovalsThisYearByDistinctManagers
  let s : CharityDuty.Shelter := ⟨x.withEntityTax,true,known,old,x.allocableNetAfterTax,x.allocableProceeds,m⟩
  let tax := CharityDuty.shelterDuty s
  return ⟨some (if entered.year<2025 then ⟨2025,1,1⟩ else entered),tax.1,tax.2,x.withEntityTax && known && !old⟩

end TaxLaw.BusinessCreditsLaw
