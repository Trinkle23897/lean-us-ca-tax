import TaxLaw.IncomeMethodAndTaxYears

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts AnnualTaxLaw

structure AccountingClient where
  method : Interest.Method
  farm : Agriculture
  partnership : Bool := false
  qualifiedServiceTimeBP : Nat := 0
  lowestQualifyingOwnedBP : Nat := 0
  parentElection : Bool := false
  sameFieldGroupBP : Nat := 0
  lowestGroupQualifyingOwnedBP : Nat := 0
  accrualServices : Bool := false
  qualifyingServices : Bool := false
  everyPriorYearSmall : Bool := false
  bearsInterestOrPenalty : Bool := false
  expectedUncollectible : Nat := 0
  deriving Repr, ToJson, FromJson

def electedServiceGroup (x : AccountingClient) :=
  x.parentElection && 9000 ≤ x.sameFieldGroupBP && x.sameFieldGroupBP ≤ 10000

def serviceOwnershipBP (x : AccountingClient) :=
  if electedServiceGroup x then x.lowestGroupQualifyingOwnedBP else x.lowestQualifyingOwnedBP

def trustMethod448 (x : AccountingClient) : Interest.Method :=
  let service := !x.partnership && x.qualifiedServiceTimeBP ≥ 9500 && x.qualifiedServiceTimeBP ≤ 10000 &&
    serviceOwnershipBP x ≥ 9500 && serviceOwnershipBP x ≤ 10000
  { x.method with qualifiedService := service }

def methodRequired (x : AccountingClient) : Option Bool := do
  let (_,cashBar) ← cashTest (trustMethod448 x)
  let farm ← accrual447 x.farm
  return cashBar || farm != .no447

def accruedServiceException (x : AccountingClient) :=
  if x.accrualServices && (x.qualifyingServices || x.everyPriorYearSmall) && !x.bearsInterestOrPenalty then
    x.expectedUncollectible else 0

def farmMandate (x : AccountingClient) : List Finding :=
  let p := x.farm
  let trade := p.trade != .other
  let r := accrual447 p
  let exempt := r == some .no447
  let annual := r == some .annualAllowed
  let rule := instructionIf trade
  [instructionIf (methodRequired x == some true) "Cash unavailable after applying both §§447 and 448." ++ reviewIf r.isNone "Validate each corporate person and receipt period.",
   instructionIf (!x.partnership && !p.corporatePersonsNotS.isEmpty) "Corporate farming.",
   countIf x.partnership p.corporatePersonsNotS.length,
   instructionIf (r == some .accrual) "Accrual mandatory." ++ instructionIf exempt "Outside farm mandate. Except nursery, sod and non-fruit or nut timber.",
   rule "Preproductive costs subject to §263A.",
   rule "Remove exempt corporations.",
   rule "Omit S corporations.",
   countIf trade ((p.corporatePersonsNotS.filter Interest.small).length),
   rule "Treat required §481 change as taxpayer initiated and consented.",
   rule "Test annual accrual privilege despite §263A.",
   instructionIf p.historicAnnualAccrual "Ten years ending with first post-1975 year.",
   countIf trade p.harvestMonths,
   rule "Require annual method for every intervening year.",
   instructionIf annual "May continue annual accrual.",
   rule "Apply accrual. Charge current preproductive cost to harvest or currently deduct.",
   rule "Tack qualifying history on acquisition of substantially all qualified business assets.",
   rule "Corporate nonrecognition for both sides.",
   rule "Qualified partnership receives §721 assets from partner.",
   rule "Count transferor annual accrual years.",
   rule "Apply qualifying farm definitions.",
   rule "All partners must be eligible corporations.",
   rule "Exclude S corporation partners.",
   rule "Exclude personal holding company partners.",
   rule "Limit qualifying crops.",
   rule "Include sugar cane.",
   rule "Allow plants with preproductive period at most two years.",
   rule "Election may cover other plants except citrus and almond trees.",
   rule "Only sugar cane in partnership or corporate transfer rule.",
   rule "Deem §263A(d)(3) election for (e)(1),(2).",
   rule "First farming year beginning after 1986. Other timing or revocation requires consent."]

def grossReceiptRestriction (x : AccountingClient) : List Finding :=
  let p := trustMethod448 x
  let v := cashTest p
  let small := v.any (·.1)
  let bar := v.any (·.2)
  let count := p.prior.length
  let rule := instructionIf true
  [instructionIf (methodRequired x == some true) "Cash barred after combining statutory restrictions." ++ reviewIf (methodRequired x).isNone "Check annual receipts and farm facts.",
   instructionIf (!x.partnership && p.cOrTaxableTrustOrCPartnerAfterServiceRule) "C corporation or taxable trust.",
   instructionIf (x.partnership && p.cOrTaxableTrustOrCPartnerAfterServiceRule) "Partnership with C partner after service corporation exception.",
   instructionIf p.prohibitedShelter "Shelter independently barred.",
   instructionIf bar "§448 prohibits cash." ++ instructionIf (v.isSome && !bar) "Outside §448 prohibition.",
   instructionIf p.farming "Farming exception only to corporate rules.",
   instructionIf p.qualifiedService "Qualified personal service corporation excepted. Treat as individual partner.",
   instructionIf small "Receipts exception applies to corporate rules.",
   rule "Test business size.",
   shareIf (v.isSome && count > 0) ((p.prior.map Interest.annual).sum) (27720*count),
   rule "Aggregate §52(a),(b) and §414(m),(o) employer groups.",
   rule "Apply measurement rules.",
   countIf v.isSome count,
   rule "Annualize short years by twelve divided by months.",
   rule "Subtract returns and allowances.",
   rule "Include predecessor.",
   amountIf true 31000000,
   rule "Index $25 million.",
   rule "Use §1(f)(3) with 2017 base.",
   rule "Round to nearest million.",
   rule "Apply statutory definitions.",
   rule "Use §263A(e)(4) farming business.",
   rule "Include specified §263A(c)(5) trees.",
   instructionIf p.qualifiedService "Both service and ownership tests met.",
   ratioIf true x.qualifiedServiceTimeBP 10000 ++ instructionIf true "Health, law, engineering, architecture, accounting, actuarial science, performing arts or consulting.",
   ratioIf true (serviceOwnershipBP x) 10000,
   rule "Count performing employees.",
   rule "Count retired performing employees.",
   rule "Count estates of either.",
   rule "Other death transferee within two years only.",
   rule "Look through trusts as prescribed.",
   rule "Use §461(i)(3),(4). General state exemption notice alone does not turn S corporation into shelter.",
   rule "Apply ownership rules.",
   rule "Ignore community property.",
   rule "Attribute exempt §401(a) stock as prescribed.",
   instructionIf (electedServiceGroup x) "Combine §1504 group for ownership.",
   amountIf x.accrualServices (accruedServiceException x),
   instructionIf x.qualifyingServices "Listed field.",
   instructionIf x.everyPriorYearSmall "Meets receipts test for all prior years.",
   instructionIf x.bearsInterestOrPenalty "No nonaccrual treatment.",
   rule "Use authorized computations of collection experience.",
   rule "Treat §511(b) trust as C corporation.",
   rule "Required method change consented and taxpayer initiated under §481.",
   rule "Apply Treasury regulations."]

structure SuppliesAndBirds where
  prepay : Prepay
  businessBirds : Nat := 0
  usefulMonths : Nat := 0
  heldForSale : Nat := 0
  deriving Repr, ToJson, FromJson

def prepaidFarmRules (q : SuppliesAndBirds) : List Finding :=
  let x := q.prepay
  let r := allowed x
  let ok := validPrepay x
  let later := ok && r.delayed > 0
  let rule := instructionIf true
  [amountIf ok r.deductibleNow ++ amountIf ok r.delayed ++ instructionIf later "Defer excess to later of use or otherwise deductible year." ++ reviewIf (!ok) "Verify feed, seed or supplies prepayment conditions.",
   instructionIf later "Apply poultry timing to restricted portion.",
   shareIf (later && q.usefulMonths > 0) q.businessBirds (min 12 q.usefulMonths),
   amountIf later q.heldForSale ++ instructionIf later "Deduct on sale or disposal.",
   amountIf ok x.casualtyOnHand,
   instructionIf later "Restriction requires all tests.",
   instructionIf x.cash "Nonaccrual.",
   amountIf later r.delayed,
   instructionIf (!r.qualifies) "No related farmer exception.",
   instructionIf r.qualifies "Qualified farm-related taxpayer.",
   amountIf ok x.prepaidPriorThree,
   shareIf ok x.otherPriorThree 2,
   instructionIf x.extraordinaryChangeCausedExcess "Extraordinary operational change.",
   instructionIf x.residenceOccupationOrFamily "Related to farming.",
   rule "Principal residence on farm.",
   rule "Principal occupation farming.",
   rule "Family under §461(k)(2)(E).",
   rule "Apply expense definitions.",
   shareIf ok (2*x.supplies-x.otherExpense) 2,
   rule "Include items ordinarily deferred under supply and poultry timing.",
   rule "Include all deductible farm operation expenses.",
   rule "Include horticulture and animal husbandry. Exclude trees other than fruit and nut."]

def farmingBooks (over : Nat) : AccountingClient :=
  { method := { method2025 over with farming := true }, farm := farmGroup over, partnership := true }

def accountingFirm (bp : Nat) : AccountingClient :=
  { method := method2025 1, farm := ⟨.other,[],false,0,false⟩,
    qualifiedServiceTimeBP := 9600, lowestQualifyingOwnedBP := bp }

def buysSpringInputs (prior : Nat) : SuppliesAndBirds := {prepay := fertilizer prior}

theorem farm_exception_still_requires_accrual_for_large_partner :
    cashTest (trustMethod448 (farmingBooks 1)) = some (false,false) ∧
    methodRequired (farmingBooks 1) = some true ∧ methodRequired (farmingBooks 0) = some false := by decide +kernel

theorem service_ownership_and_shelter_control_independently :
    methodRequired (accountingFirm 9499) = some true ∧
    methodRequired (accountingFirm 9500) = some false ∧
    methodRequired { accountingFirm 9500 with method := { method2025 1 with prohibitedShelter := true } } = some true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
