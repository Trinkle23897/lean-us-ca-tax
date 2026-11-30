import TaxLaw.GiftSunsets
namespace TaxLaw.IncomeDeductionsLaw
open Checkoff CodeConstructionLaw Lean

structure SchoolMatch where
  cash : Nat
  donorVerifiedInKind : Nat
  retailCeiling : Nat
  statewide501c3WithAgreement : Bool
  suppliesAssembledAndReceiptVerified : Bool
  shelters : Bool
  eligibleLivingCenters : Bool
  revocation? : Option Date
  deriving Repr, ToJson, FromJson

def matchValue (q : SchoolMatch) := q.cash + min q.donorVerifiedInKind q.retailCeiling

structure GrantFacts where
  credited : List Gift
  proposed : Nat
  separateAppropriation : Bool
  earlierOfficerBalance : Bool
  filing : Date
  attributableBoardAndController : Nat
  directPart : Nat
  eligibleAgencyCost : Nat
  balanceToProgram : Nat
  promotion : Nat
  administration : Nat
  prescribedBeneficiariesAndProjects : Bool
  replacesPublicSupport : Bool
  spentOutsideCA : Bool
  priorFundBalance : Nat
  reportedAwardsProcessCostsAndRecipients : Bool
  researchWithinIllustrativeList : Bool
  agingFinanceCap? : Option Nat
  agencyPopulation60 : Nat
  statewidePopulation60 : Nat
  matchForSupplies : SchoolMatch
  deriving Repr, ToJson, FromJson

def allowedAgencyCost (f : Fund) :=
  [Fund.als,.mental,.dementia,.supplies].contains f

def reimburse (f : Fund) (x : GrantFacts) :=
  let base := if f == .endangered then x.directPart else x.attributableBoardAndController
  base + if allowedAgencyCost f then x.eligibleAgencyCost else 0

def appropriated (f : Fund) (x : GrantFacts) : Bool :=
  continuous f || x.separateAppropriation || (f == .officers && x.earlierOfficerBalance)

def transferWithin (f : Fund) (x : GrantFacts) := decide (x.proposed ≤ aggregateFor f x.credited)

def balanced (f : Fund) (x : GrantFacts) : Bool :=
  transferWithin f x && appropriated f x && x.directPart ≤ x.attributableBoardAndController &&
  (allowedAgencyCost f || x.eligibleAgencyCost == 0) &&
  reimburse f x + x.balanceToProgram == x.proposed

def recipientEligible (f : Fund) (x : GrantFacts) : Bool :=
  let s := x.matchForSupplies
  balanced f x && x.prescribedBeneficiariesAndProjects &&
  !(x.replacesPublicSupport && [Fund.animals,.food,.endangered].contains f) &&
  !(x.spentOutsideCA && f == .dementia) &&
  (f != .supplies || (s.statewide501c3WithAgreement && s.suppliesAssembledAndReceiptVerified &&
                        x.balanceToProgram ≤ matchValue s)) &&
  x.promotion+x.administration ≤ x.balanceToProgram &&
  expenseMeets f x.balanceToProgram x.administration x.promotion

def fundDisclosure (f : Fund) (x : GrantFacts) : EstimateLine :=
  let university := [Fund.cancer,.pediatric,.breast].contains f
  taxLine true (if university then "Legislature requests UC publication of award procedures, costs and recipients."
               else "Administering agency must publish award procedures, administrative costs and itemized awards.") ++
  missingEstimate (!university && !x.reportedAwardsProcessCostsAndRecipients) "Verify agency disclosure."

def fundTransfer (f : Fund) (x : GrantFacts) : EstimateLine :=
  baseLine true (aggregateFor f x.credited) ++
  taxUnless true (!transferWithin f x) "FTB notifies the Controller. Transfer no more than the designated amount from the Personal Income Tax Fund."

def privilege (f : Fund) (x : GrantFacts) :=
  taxUnless true (!appropriated f x)
    (if continuous f then "Continuous appropriation." else "Require appropriation of the transferred money.")

def reimbursement (f : Fund) (x : GrantFacts) :=
  baseLine (balanced f x) (reimburse f x) ++
  missingEstimate (!balanced f x) "Reconcile authority, costs owed and balance of the proposed transfer."

def permittedBudget (f : Fund) (x : GrantFacts) :=
  taxUnless (balanced f x) (!recipientEligible f x) f.program ++
  baseLine (recipientEligible f x) x.balanceToProgram

def creationRows (f : Fund) (x : GrantFacts) : List EstimateLine :=
  let creation := taxLine true ("State Treasury fund for " ++ f.program ++ ".")
  let transfer := fundTransfer f x
  match f with
  | .seniors => [creation,transfer]
  | .endangered => [transfer, privilege f x, reimbursement f x,
       permittedBudget f x ++ taxLine true "Fish and Game Code §1771.",fundDisclosure f x]
  | .advocacy => [creation ++ transfer,taxLine true
      "Succeed to California Senior Legislature Fund assets, liabilities, receipts, expenditures and references." ++
      baseLine true x.priorFundBalance]
  | .animals => [creation,baseLine true (aggregateFor f x.credited),transfer,
       baseLine true x.priorFundBalance ++ taxLine true "Transfer the former fund's receipts under its prior article."]
  | _ => [creation ++ transfer]

def supplyUses (x : GrantFacts) : List EstimateLine :=
  let s := x.matchForSupplies
  let y := x.filing.year
  let noEarlier := (s.revocation?.map (fun d => ISO.afterMonths d 3)).getD x.filing
  [taxLine (y == 2014) "Transfer the two 2014–15 appropriations from Education to Social Services." ++
     baseLine true (matchValue s) ++
     taxUnless s.statewide501c3WithAgreement (matchValue s < x.balanceToProgram)
       "At least a full match. Use donor-verified values bounded by retail market value.",
   quarterDate (y ≥ 2017 && (y-2017)%3 == 0) ⟨y,1,1⟩ ++ quarterDate s.revocation?.isSome noEarlier ++
     taxLine s.revocation?.isSome "Redesignate within three calendar months or as soon as administratively feasible.",
   taxUnless true (!s.suppliesAssembledAndReceiptVerified) "Distribution follows evidence of eligible recipients' receipt.",
   taxUnless true (x.administration+x.promotion > 0) "Only procurement, assembly and shipping of permitted products.",
   taxLine s.shelters "Supply children in domestic violence shelters.",
   taxLine s.eligibleLivingCenters "Supply eligible homeless youth and children at qualified basic or transitional centers.",
   taxLine true "Social Services verifies procurement and matching cash or materials.",
   fundDisclosure .supplies x ++ taxLine true "Report distributed amounts and the match annually."]

def grantRows (f : Fund) (x : GrantFacts) : List EstimateLine :=
  let process := privilege f x
  let fees := reimbursement f x
  let grant := permittedBudget f x
  let report := fundDisclosure f x
  let target := taxLine (recipientEligible f x)
  let carry := taxLine (x.priorFundBalance > 0) "Unspent authorized money may carry over."
  let cap := x.balanceToProgram/20
  match f with
  | .coast => [process,fees,grant ++ target "Whale Tail grants and direct program expenses.",carry,report]
  | .dementia => [process,fees,grant,carry,taxUnless true x.spentOutsideCA "Grant use limited to this state.",report]
  | .breast | .pediatric => [process,fees,grant ++ baseLine true cap ++
        taxUnless true (x.administration+x.promotion > cap) "Joint 5% ceiling for administration and promotion.",report]
  | .advocacy => [process,fees,grant ++ baseLine true ((x.balanceToProgram+9)/10) ++
       taxUnless true (10*x.promotion < x.balanceToProgram) "Spend at least a tenth on marketing and promotion.",
       carry,target "Joint Rules Committee oversees spending under bylaws adopted by majority vote.",report]
  | .firefighters => [process,fees,grant,target "Limit use to authorized memorial purposes.",
       target "Maintain and repair California Firefighters’ Memorial.",target "Memorial ceremonies.",
       taxLine (recipientEligible f x && x.filing.stamp ≥ 20040101) "Family survivor benefits guide."]
  | .officers => [process,fees,grant ++ target "Sacramento memorial and activities for surviving families.",
       taxLine x.earlierOfficerBalance "Previously transferred sums are appropriated under this section.",
       taxLine true "Foundation publishes preceding year's distributions by category annually."]
  | .supplies => [process,fees,grant] ++ supplyUses x
  | .mental => [process,fees,grant ++ target "CHP disburses to NAMI California for Crisis Intervention Team training.",
       baseLine true cap ++ taxUnless true (x.administration > cap) "5% limit on NAMI administrative use.",report]
  | .als => [process,fees,grant,taxUnless true (x.administration > 0) "No administrative use by Golden West Chapter.",
       quarterDate (x.filing.year ≥ 2025) ⟨x.filing.year,1,1⟩ ++
       taxLine true "Annual itemized accounting to Public Health for website publication."]
  | .animals => [process,fees,grant,
       baseLine true cap ++ taxUnless true (x.promotion > cap) "5% ceiling on promotion.",
       baseLine true cap ++ taxUnless true (x.administration > cap) "Separate 5% ceiling on administration.",
       baseLine (recipientEligible f x) (x.balanceToProgram-x.promotion-x.administration) ++
         target "Pet Lover’s Fund grant program under Vehicle Code §5168(c), (e).",
       target "Excepted from §5168(d) allocations.",
       taxUnless true x.replacesPublicSupport "Preserve General Fund support.",report]
  | .parks => [process,fees,grant ++ target "Pay pass issuance costs and protect and preserve state parks."]
  | .food => [process,fees,grant ++ taxUnless true (x.administration > 0)
       "Emergency Food Assistance direct services only.",report]
  | .wildlife => [process,fees,grant ++ target "Fish and Game Code article beginning at §1773.",report]
  | .cancer => [process,fees,grant ++ target "Research, education, prevention for at-risk communities and grant costs.",report]
  | _ => [process,fees,grant,report]

def sampleBudget (f : Fund) : GrantFacts :=
  ⟨[⟨f,112000⟩],112000,true,false,⟨2026,3,16⟩,2000,2000,0,110000,
   if f == .advocacy then 11000 else 0,0,true,false,false,120,true,true,none,800,16000,
   ⟨95000,24000,15500,true,true,true,false,none⟩⟩

theorem reimbursed_department_and_recipient :
    recipientEligible .als {sampleBudget .als with eligibleAgencyCost := 300, balanceToProgram := 109700} = true ∧
    recipientEligible .als {sampleBudget .als with administration := 1} = false ∧
    recipientEligible .supplies (sampleBudget .supplies) = true ∧
    recipientEligible .food {sampleBudget .food with administration := 1} = false := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
