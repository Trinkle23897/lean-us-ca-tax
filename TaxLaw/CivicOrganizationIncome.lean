import TaxLaw.CompanyBusinessTests
import TaxLaw.HomeownersAndCommonProperty
import TaxLaw.TypesOfPoliticalFunds

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

def propertyOfMembersRows (q : HOA) : List Finding :=
  let valid := totalGross q > 0 && spent q > 0
  let assessment := if valid then memberAssociation true q else none
  let portion := fun (shared : Bool) =>
    amountIf true (((q.receipts.filter (fun z => countsFor true false q.kind z &&
      (z.payor == .timeshareOwner) == shared)).map Dues.received).sum)
  let costs := fun (who : AssociationProperty) =>
    amountIf true (((q.spending.filter (fun p => countsExpense true q.kind p && p.property == who)).map Project.outlay).sum)
  [instructionIf assessment.isSome "Apply the state homeowners rules." ++
    reviewIf (!valid) "Resolve the percentage tests in the empty year." ++
    instructionIf (valid && assessment.isNone) "Association fails membership, property, funding or percentage tests.",
   ratioIf valid (duesCount true false q) (totalGross q) ++
    instructionIf (valid && 3*totalGross q ≤ 5*duesCount true false q) "Meets 60% receipts requirement.",
   portion false,portion true,
   ratioIf valid (allowedOutlay true q) (spent q) ++ costs .memberActivities ++
    instructionIf (valid && 9*spent q ≤ 10*allowedOutlay true q) "Meets 90% expenditure requirement.",
   instructionIf q.noInurementExceptPropertyActivitiesOrDuesRebate "No forbidden inurement.",
   instructionIf (!q.unusedDuesInTrustAndStateDetermination) "Verify unspent dues transfer to property trust and state recognition.",
   amountIf valid (allowedOutlay true q),costs .heldByAssociation,costs .heldInCommon,costs .heldPrivatelyWithin,
   costs .timeshareRecordedRights,
   optionalAmount (assessment.map (·.regular)) ++ optionalAmount (if valid then (bothAssociations q).bothRegular else none),
   optionalAmount (assessment.map (·.taxable)),optionalAmount (assessment.map (·.includedGross)),
   amountIf assessment.isSome q.authorizedConnectedCostsCalifornia,
   amountIf assessment.isSome (duesCount true true q),
   instructionIf true "Includes condominiums, residential real estate, time-shares and cooperative housing.",
   instructionIf (q.kind == .cooperativeOnly) "Includes limited-equity Health and Safety §33007.5 public or mutual benefit housing cooperative.",
   instructionIf (q.kind == .timeshare) "Property-care organization other than condo management. Member has time-share use or ownership.",
   dateIf true ⟨1998,1,1⟩]

structure PoliticalDisbursements where
  year : PoliticalYear
  contributionToExemptPolitical : Nat
  toExempt509a1Or2 : Nat
  toPublicGeneralFundOrUSTreasury : Nat
  corporationHereOrQualified : Bool
  minimumPaidOrCertificateObtained : Bool
  deriving Repr, FromJson, ToJson

def exemptCivicRows (q : PoliticalDisbursements) : List Finding :=
  let p := q.year
  let a := politicalIncome true p
  let both := TaxExempt.bothSpecial (politicalIncome false p) a
  let eligible := politicalStatus p.category
  let check := instructionIf eligible
  let subtotal := fun (take : PoliticalReceipt → Bool) =>
    amountIf eligible (((p.items.filter (fun z => excludedItem true z && take z.source)).map FundItem.received).sum)
  let out := q.contributionToExemptPolitical+q.toExempt509a1Or2+q.toPublicGeneralFundOrUSTreasury
  let separate := match p.category with | .segregatedFund legal sponsor _ => legal && sponsor | _ => false
  let announced := match p.category with | .newsletter _ _ yes _ => yes | _ => false
  let lawful := match p.category with | .newsletter _ _ _ yes => yes | _ => false
  let news := forNewsletter p.category
  [optionalAmount (a.map (·.regular)) ++ optionalAmount both.bothRegular ++
     reviewIf (eligible && a.isNone) "Check segregation, deductions and applicable period.",
   optionalAmount (a.map (·.taxable)),optionalAmount (a.map (·.includedGross)),
   amountIf a.isSome (amountsFor (p.items.map (fundEarnings true))).costs,
   optionalAmount (a.map (fun v => (p.items.map FundItem.received).sum-v.includedGross)),
   subtotal (fun z => match z with | .contribution => true | _ => false),
   subtotal (fun z => match z with | .membershipDuesFeesAssessment => true | _ => false),
   subtotal (fun z => match z with | .eventOrMaterials _ => true | _ => false),
   amountIf eligible out ++ check "Protected transfers are neither personal diversion nor deductible costs.",
   amountIf eligible q.contributionToExemptPolitical,amountIf eligible q.toExempt509a1Or2,
   amountIf eligible q.toPublicGeneralFundOrUSTreasury,
   check "Apply state definitions.",
   instructionIf (eligible && !news) "Primarily receives contributions or spends directly or indirectly for an exempt function.",
   instructionIf (eligible && !news) "Seeking governmental or party office or election of presidential electors suffices regardless of outcome. Include §162(a) office costs.",
   check "§24434(b)(2) defines contributions.",check "§24434(b)(3) defines expenditures.",
   instructionIf separate "Legally segregated fund of an eligible §23701a–p or s entity is separate.",
   instructionIf (news && eligible) "Qualifying elected person's or candidate's fund treated as political.",
   instructionIf (news && eligible) "Only own newsletter preparation and circulation is exempt.",
   instructionIf (announced && lawful) "Candidate.",instructionIf announced "Publicly announced.",
   instructionIf lawful "Legally qualified.",
   check "§23701(a) waived." ++ instructionIf (eligible && q.corporationHereOrQualified &&
     !q.minimumPaidOrCertificateObtained) "Pay §23153 minimum or obtain FTB certificate before filing articles.",
   check "Waive §§23772,23774,18505,18506,18601." ++
     instructionIf (a.any (·.incomeReturn)) "Taxable income requires FTB Chapter 3 filings."]

def segregatedReturns : PoliticalDisbursements := ⟨party true false,250,0,0,true,false⟩

theorem public_site_breaks_california_threshold :
    (bothAssociations (neighborhood true)).california = none ∧
    (bothAssociations (neighborhood true)).federal.isSome ∧
    (bothAssociations (neighborhood false)).california.isSome := by decide +kernel
end TaxLaw.CorporateEarningsLaw
