import TaxLaw.ProgramAllowance
namespace TaxLaw.FinancingLaw
open Lean
open PersonalCredit
-- An initial, single-unit, ordinary 2025 purchase under the
-- published safe harbors. Both comparison prices must be from the
-- SAME publication. No §143(f)(3)(A) or §25(e)(2) deemed approval.
structure HouseOffer where
 procurement : DatedMortgage × Locality
 grossMedianArea : Nat
 grossMedianState : Nat
 grossMedianUS : Nat
 familySize : Nat
 familyIncome : Nat
 targetArea : Bool
 cost : Cost
 deriving Repr,ToJson,FromJson
def applicant (x : HouseOffer) (t : PriceReport) : Household :=
 ⟨⟨x.grossMedianArea,x.grossMedianState,x.grossMedianUS,t.applicableArea,t.nationwide,
                  t.applicableArea,t.nationwide⟩,x.familySize,x.familyIncome⟩
structure OfferTest where
 prices : PriceReport
 income : IncomeReport
 acquisitionCost : Nat
 withinPrice : Bool
 withinIncome : Bool
 deriving DecidableEq,Repr,ToJson
def assembleOffer (x : HouseOffer) (p : PriceReport) (i : IncomeReport) (cost : Nat) : OfferTest :=
 ⟨p,i,cost,meetsPrice ⟨cost,p.applicableArea,x.targetArea,false⟩,
    if x.targetArea then i.passesTargetRemainder else i.passesOrdinary⟩
def offer (x : HouseOffer) : Option OfferTest :=
 if x.procurement.2.units != 1 then none else
 (published x.procurement).bind fun p=>
 (examineFamily (applicant x p)).bind fun i=>
 (price143 (x.cost,i.highCost)).map (assembleOffer x p i)
theorem same_vintage (x : HouseOffer) (v : OfferTest) :
 offer x=some v ↔ x.procurement.2.units=1 ∧ published x.procurement=some v.prices ∧
 examineFamily (applicant x v.prices)=some v.income ∧ price143 (x.cost,v.income.highCost)=some v.acquisitionCost ∧
 assembleOffer x v.prices v.income v.acquisitionCost=v := by
 by_cases u:x.procurement.2.units=1 <;> simp [offer,u]
 cases p:published x.procurement with
 | none => simp
 | some a =>
   cases i:examineFamily (applicant x a) with
   | none => simp;grind
   | some k =>
     cases c:price143 (x.cost,k.highCost) <;> simp [i,c,assembleOffer] <;>grind
def exampleOffer (old : Bool) : HouseOffer :=
 -- Constructed medians, unrelated to HUD/area facts.
 ⟨bay old,120000,100000,80000,1,120000,false,⟨1200000,0,0,0,false,0,⟨false,false,false,false,0⟩⟩⟩
-- Issue a certificate only upon passing both computed tests.
-- Full-year California, sole earner/owner, age 35, no other
-- deductions, no other credits, no transfer, no pre-2025 MCC.
structure ConditionalPurchase where
 facts : HouseOffer
 wages : Nat
 fullAcquisitionLoan : Nat
 rateBps : Nat
 interestDuringCoveredPeriod : Nat
 federalItemize : Bool
 californiaItemize : Bool
 otherProgramVolumeBorrowerAndInterestFactsConfirmed : Bool
 certificateIssuedExactlyWhenBothTestsAreMet : Bool
 deriving Repr,ToJson,FromJson
def singleCertificate (x : ConditionalPurchase) (t : OfferTest) : Certificate :=
 ⟨t.withinPrice && t.withinIncome,x.rateBps,10000,x.interestDuringCoveredPeriod⟩
def applyCertificate (x : ConditionalPurchase) (t : OfferTest) (room : Nat) : MortgageCredit :=
 ⟨some (singleCertificate x t),room,0,0,0⟩
def returnBefore25 (x : ConditionalPurchase) (t : OfferTest) : Personal.Input :=
 let gross:=x.interestDuringCoveredPeriod
 let net:=gross-entitlement (singleCertificate x t)
 let a:=Loss.simpleReturn {Loss.zero with wagesOneEarner:=x.wages,age:=35} 0 0 0 0
 let h:={a.base.household with mortgageInterest:=(net:Int)}
 let c:=a.base.california
 {a with base:={a.base with
      household:=h, federalItemize:=some x.federalItemize,
      californiaItemize:=some x.californiaItemize,
      california:={c with items:={c.items with mortgageDifference:=(gross:Int)-net}}}}
structure Applied25 where
 conditions : OfferTest
 credit : MortgageUsed
 deductibleBeforeItemizationUS : Nat
 deductibleBeforeItemizationCA : Nat
 owner : Personal.Output
 deriving Repr,ToJson
def acceptPurchase (x : ConditionalPurchase) :=
 x.otherProgramVolumeBorrowerAndInterestFactsConfirmed && x.certificateIssuedExactlyWhenBothTestsAreMet &&
 x.wages≥60000 && x.facts.procurement.1.committed.year==2025 && x.facts.familySize==1 &&
 x.fullAcquisitionLoan>0 && x.fullAcquisitionLoan≤750000 &&
 x.rateBps≥1000 && x.rateBps≤5000
def assignTax (x : ConditionalPurchase) (a : OfferTest) (base : Personal.Output) : Applied25 :=
 let m:=useMCC (applyCertificate x a base.federal.line.incomeTaxAfterCredits.toNat)
 let paid:=x.interestDuringCoveredPeriod
 ⟨a,m,paid-m.creditBeforeTaxLimit,paid,useFederal base m.uses⟩
def buyHome (x : ConditionalPurchase) : Except String Applied25 :=
 if !acceptPurchase x then .error "Check the conditional issuance facts, qualifying principal, certified interest and return scope"
 else match offer x.facts with
 | none => .error "Check safe-harbor dates, locality, purchase cost and certified income medians"
 | some t => (Personal.calculate (returnBefore25 x t)).map (assignTax x t)
def offerReturn (old : Bool) (rate : Nat := 2000) : ConditionalPurchase :=
 ⟨exampleOffer old,120000,600000,rate,20000,true,true,true,true⟩
end TaxLaw.FinancingLaw
