import TaxLaw.TradingSpouseAttribution
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (CausedBy)

structure MaritalReliefRequest where
  spouseForLiability : Bool
  registeredPartner297 : Bool
  dissolved : Bool
  legallySeparated : Bool
  noLongerSameHousehold : Bool
  completedAgencyForm : Bool
  writtenSpecificRequest : Bool
  signedAndDated : Bool
  taxAndAccountIdentified : Bool
  periodIdentified : Bool
  specificGroundsGiven : Bool
  filedByAcceptedChannel : Bool
  earlierProcedureConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure MaritalTaxIssue where
  request : MaritalReliefRequest
  period : ExciseClaimPeriod
  liabilityArose : Date
  item : TradingLiability
  determinationFinal : Option Date
  returnOrBillingDue : Option Date
  firstAgencyContactWithClaimant : Option Date
  filed : Date
  resJudicata : Bool
  knew : Bool
  prudentPersonWouldHaveKnown : Bool
  establishedLackOfKnowledge : Bool
  consideredSignificantDirectOrIndirectBenefit : Bool
  consideredAllCircumstances : Bool
  inequitableToImpose : Bool
  deriving Repr, ToJson, FromJson
def authorizedSpousalRelationship (src : String) (x : MaritalTaxIssue) :=
  x.request.spouseForLiability ||
    (x.request.registeredPartner297 && (src != "6456" || x.filed.year ≥ 2005))
def spouseRequestFiled (src : String) (x : MaritalTaxIssue) :=
  let q := x.request
  let special := src == "11408.5" || src == "32258"
  let separate := q.dissolved || q.legallySeparated || q.noLongerSameHousehold
  let papers := q.completedAgencyForm || (q.writtenSpecificRequest && q.taxAndAccountIdentified &&
     q.specificGroundsGiven && (if special then q.periodIdentified else q.signedAndDated))
  if x.filed.stamp < 20180319 then q.earlierProcedureConfirmed
  else q.filedByAcceptedChannel && separate && papers
def applicableNonpaymentDue (src : String) (x : MaritalTaxIssue) :=
  if x.item.discrepancy == .unpaidReportedOrBilled &&
    (x.item.basis == .requiredReturn || (src == "30285" && x.item.basis == .requiredReport) ||
      (src == "43159.2" && x.item.basis == .feeBill))
  then x.returnOrBillingDue else none
def maritalClaimLast (src : String) (x : MaritalTaxIssue) : Option Date :=
  let due := applicableNonpaymentDue src x
  let fiveYearsFrom := (x.determinationFinal.map (Procedure.later · due)).orElse (fun _ => due)
  let first := x.firstAgencyContactWithClaimant
  match fiveYearsFrom with
  | none => first.map (Procedure.months · 12)
  | some date => some (Merchants.spouseLast ⟨date,first,x.filed,x.resJudicata,false,false,false,false,0⟩)
def maritalWindow (src : String) (x : MaritalTaxIssue) :=
  x.liabilityArose.valid && x.filed.valid && x.liabilityArose.stamp ≤ x.filed.stamp &&
    x.filed.year ≥ (if src == "6456" then 2001 else 2008) &&
    [x.determinationFinal,applicableNonpaymentDue src x,x.firstAgencyContactWithClaimant].all
      (fun o => o.all Date.valid) &&
    (maritalPeriods src).contains x.period && !x.resJudicata &&
    (maritalClaimLast src x).any (fun last => x.filed.stamp ≤ last.stamp)
def maritalDocket (src : String) (x : MaritalTaxIssue) :=
  authorizedSpousalRelationship src x && spouseRequestFiled src x &&
    maritalWindow src x && maritalTaxCovers src x.item
def absenceOfKnowledge (x : MaritalTaxIssue) :=
  x.establishedLackOfKnowledge && !x.knew && !x.prudentPersonWouldHaveKnown
def maritalInequity (x : MaritalTaxIssue) :=
  x.consideredAllCircumstances && x.inequitableToImpose
def statutoryMaritalRelief (src : String) (x : MaritalTaxIssue) :=
  maritalDocket src x && specifiedMaritalItem src x.item &&
    attributionOfTradingItem src x.item == .other && absenceOfKnowledge x &&
    x.consideredSignificantDirectOrIndirectBenefit && maritalInequity x
def equitableMaritalRelief (src : String) (x : MaritalTaxIssue) :=
  maritalDocket src x && maritalInequity x && !statutoryMaritalRelief src x
theorem marital_relief_cannot_stack (src : String) (x : MaritalTaxIssue)
    (required : statutoryMaritalRelief src x) : equitableMaritalRelief src x = false := by
  simp [equitableMaritalRelief,required]
def tradingSpouseRows (src : String) (x : MaritalTaxIssue) : Plan Effect :=
  let covered := maritalTaxCovers src x.item
  let active := maritalDocket src x
  let must := statutoryMaritalRelief src x
  let last := maritalClaimLast src x
  let who := attributionOfTradingItem src x.item
  let may := equitableMaritalRelief src x
  let amount := totalTradingItem x.item
  let pre := [
    [clause (covered && !spouseRequestFiled src x) False (.review "Verify a properly filed request and divorce, separation or separate households under the applicable regulation."),
     clause (!covered) False (.instruction "This charge is outside this spouse provision.")],
    directRow (active && specifiedMaritalItem src x.item && who == .other)
      "The specified unpaid liability or understatement is attributable to the nonrequesting spouse.",
    directRow (active && absenceOfKnowledge x) "The claimant established absence of knowledge and reason to know."]
  let equity := directRow (active && maritalInequity x && x.consideredSignificantDirectOrIndirectBenefit)
    "Liability would be inequitable after considering significant benefit and all facts and circumstances."
  let release := [clause must False (.instruction "Relieve the claimant of this distinct liability and related interest, penalties and other amounts."),
     clause must False (.cents amount)]
  let middle := [
    directRow covered "Determine attribution without community property laws, subject to the express no-service rule.",
    [clause (covered && last.isSome) False (.deadline (last.getD x.filed)),
     clause (covered && last.isNone) False (.review "Establish finality, the applicable nonpayment due date or first contact."),
     clause (covered && !maritalWindow src x && last.isSome) False (.instruction "Check the period, dates and res judicata bar before awarding relief.")],
    directRow (active && x.prudentPersonWouldHaveKnown) "A reasonably prudent person would have reason to know.",
    [clause (active && who == .undivided) False (.instruction "Treat the applicable item as community property and determine any attributable share."),
     clause (active && who == .unresolved) False (.review "Resolve competing substantial service evidence or attribution of this distinct item."),
     clause (active && x.item.discrepancy == .erroneousCreditOrDeduction) False
       (.instruction "Identify who caused the deduction or credit to be entered.")],
    [clause may False (.instruction "For any portion lacking mandatory relief the agency may grant equitable relief within this limit."),
     clause may False (.cents amount)]]
  let tail := [
    directRow (covered && x.request.registeredPartner297) "Registered domestic partners under Family Code section 297 have the same rights and duties.",
    directRow (active && x.liabilityArose.stamp < 20080101) "Relief also reaches pre-2008 liabilities within the claim period."]
  ⟨src,pre ++ (if src == "41099" then [equity ++ release] else [equity,release]) ++
       middle ++ (if src == "6456" then [] else tail)⟩
def maritalItemExample (src : String) : MaritalTaxIssue :=
  let q : MaritalReliefRequest := ⟨false,true,false,true,true,true,true,true,true,true,true,true,false⟩
  let lead := src == "43159.2"
  let item : TradingLiability :=
    ⟨true,lead,if lead then .feeBill else if src == "11408.5" then .railLevy else .requiredReturn,
     if lead then .unpaidReportedOrBilled else .omittedItem,50000,2000,5000,0,
     [],(tradingActivities src).take 1,true,.unresolved⟩
  ⟨q,(maritalPeriods src).head?.getD .year,⟨2019,3,31⟩,item,some ⟨2019,7,3⟩,some ⟨2019,7,5⟩,
    some ⟨2024,10,15⟩,⟨2025,10,15⟩,false,false,false,true,true,true,true⟩
theorem spouse_scope_and_last_contact :
    let x := maritalItemExample "43159.2"
    statutoryMaritalRelief "43159.2" x ∧ !statutoryMaritalRelief "43159.1" x ∧
    !statutoryMaritalRelief "43159.2" {x with filed := ⟨2025,10,16⟩} ∧
    !equitableMaritalRelief "43159.2" {x with resJudicata := true} ∧
    equitableMaritalRelief "43159.2" {x with prudentPersonWouldHaveKnown := true} ∧
    !statutoryMaritalRelief "43159.2" {x with item := {x.item with partnerServices := [.electricityConsumption]}} ∧
    attributionOfTradingItem "30285" {(maritalItemExample "30285").item with
      partnerServices := [.interstateSellerOrOrdersForCaliforniaTobaccoDelivery]} = .undivided ∧
    statutoryMaritalRelief "6456" (maritalItemExample "6456") := by decide +kernel
end TaxLaw.StateProcedureLaw
