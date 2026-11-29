import TaxLaw.IssueDiscount
import TaxLaw.AlienPresence
namespace TaxLaw.International
open Lean SourceReading Markets

-- Positive receipts, rounded once. Keep the foreign tax credit
-- source distinct from the general source of a foreign dividend.
structure Divided where
  domestic : Nat
  foreign : Nat
  deriving DecidableEq, Repr, ToJson
def divide (gross domestic : Nat) : Divided :=
  ⟨min gross domestic,gross-domestic⟩
def wholly (us : Bool) (gross : Nat) := divide gross (if us then gross else 0)
def weight (amount : Nat) (r : Fraction) := min amount (scaled amount r.owned r.total)
theorem allocated_income (a f : Nat) :
    (divide a f).domestic+(divide a f).foreign = a := by dsimp [divide]; omega

structure Service where
  nonresidentTemporary : Bool
  calendarDays : Nat
  totalForLaborInUS : Nat
  eligibleForeignPayerOrForeignOffice : Bool
  crewWithEligibleForeignVessel : Bool
  deriving Repr, ToJson, FromJson
def shortService (v : Service) :=
  v.nonresidentTemporary && v.calendarDays ≤ 90 && v.totalForLaborInUS ≤ 3000 &&
  v.eligibleForeignPayerOrForeignOffice
def foreignServices (v : Service) :=
  shortService v || (v.nonresidentTemporary && v.crewWithEligibleForeignVessel)
theorem labor_exception (q : Service) (n : q.nonresidentTemporary)
    (f : q.eligibleForeignPayerOrForeignOffice) (a : q.crewWithEligibleForeignVessel = false) :
    foreignServices q = true ↔ q.calendarDays ≤ 90 ∧ q.totalForLaborInUS ≤ 3000 := by
  simp [foreignServices,shortService,n,f,a]

structure ForeignDividend where
  usRatioOfPriorThreeYears : Fraction
  treatedDomestic243e : Nat
  eligible245b : Bool
  deducted245Other : Nat
  owned20 : Bool
  deriving Repr, ToJson, FromJson
def ratioDividend (v : ForeignDividend) (other : Nat) :=
  let p := v.usRatioOfPriorThreeYears
  if 4*p.owned ≥ p.total then weight other p else 0
def classifiedDividend (v : ForeignDividend) (gross : Nat) (credit : Bool) :=
  let other := gross-v.treatedDomestic243e
  let us := if credit && !v.eligible245b then
      scaled v.deducted245Other 100 (if v.owned20 then 65 else 50)
    else ratioDividend v other
  divide gross (v.treatedDomestic243e+us)
theorem foreign_dividend_quarter :
    ratioDividend ⟨⟨25,100⟩,0,false,0,false⟩ 20000 = 5000 ∧
    ratioDividend ⟨⟨24,100⟩,0,false,0,false⟩ 20000 = 0 ∧
    (classifiedDividend ⟨⟨25,100⟩,0,false,0,false⟩ 20000 true).foreign = 20000 :=
  by decide +kernel

inductive Receipt where
  | interest (domesticObligor branchTreatedDomestic884 foreignBranchException foreignPartnershipException : Bool)
  | residentDividend
  | foreignDividend (v : ForeignDividend)
  | discDividend (exportExceptInterestAndGains : Nat)
  | wages (inUS : Bool) (annualFacts : Service)
  | rentOrRoyalty (propertyOrUseUS : Bool)
  | realty (interest897 virginIslands : Bool)
  | inventoryPurchased (soldUS : Bool)
  | underwriting (domesticRisk reciprocalArrangement : Bool)
  | socialSecurity
  | debtGuarantee (domesticObligor foreignAndConnected : Bool)
  | railStock (qualifyingDomesticCarrier expectedUSUse groupException : Bool)
  deriving Repr, ToJson, FromJson
structure Inflow where
  gross : Nat
  item : Receipt
  deriving Repr, ToJson, FromJson
def generalSource (v : Inflow) (credit : Bool) : Option Divided :=
  let a := v.gross
  let whole := fun h => some (wholly h a)
  match v.item with
  | .interest us b ex f => whole ((us || b) && !(ex || f))
  | .residentDividend | .socialSecurity => whole true
  | .foreignDividend d => if d.usRatioOfPriorThreeYears.valid && d.treatedDomestic243e ≤ a
                               then some (classifiedDividend d a credit) else none
  | .discDividend n => if n ≤ a then some (divide a (a-n)) else none
  | .wages us employee =>
      if us && (employee.totalForLaborInUS < a || employee.calendarDays == 0 || employee.calendarDays > 365)
      then none else whole (us && !foreignServices employee)
  | .rentOrRoyalty us | .inventoryPurchased us => whole us
  | .realty us vi => whole (us && !vi)
  | .underwriting a b | .debtGuarantee a b => whole (a || b)
  | .railStock carrier domestic groupException =>
    if carrier && domestic && !groupException then whole true else none
def railsBarCredit (x : Inflow) :=
  match x.item with
  | .railStock a b c => a && b && !c
  | _ => false
def withinUS : Article "US:861" :=
  ⟨direct (fun x => (generalSource x false).isSome)
     (fun x => ((generalSource x false).map (·.domestic),(generalSource x true).map (·.domestic),railsBarCredit x))⟩
def withoutUS : Article "US:862" :=
  ⟨direct (fun x => (generalSource x false).isSome)
      (fun x => ((generalSource x false).map (·.foreign),(generalSource x true).map (·.foreign)))⟩
end TaxLaw.International
