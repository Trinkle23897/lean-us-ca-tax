import TaxLaw.HealthEmployerOffers
import TaxLaw.ResearchFee

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open Insurers (PlanFee)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def pcoriRateRows (x : PlanFee) (covered : Bool) : TradeRows :=
  let rate := Insurers.pcRate x.yearEnd
  let before := if rate==347 then 322 else 347
  [[ratioIf covered rate 100],[ratioIf covered before 100],
   [checkIf covered "Use published medical expenditure adjustment"],
   [traceIf (x.yearEnd.valid && x.yearEnd.stamp>20290930) "After fee sunset"]]

def insuranceFeeRows (x : PlanFee) : TradeRows :=
  let v := (Insurers.calculatePlanFee x).toOption
  let covered := Insurers.issued x && v.isSome && Insurers.healthFee x
  let issued := traceIf covered (Insurers.payerPCOR x.kind)
  let lives := ratioIf covered x.averageLivesNumerator x.averageLivesDenominator
  [[ratioIf covered ((v.map (·.feeCents)).getD 0) 100],[issued],[lives],[lives],
   [traceIf x.substantiallyAllExceptedBenefits "Excepted benefits"],[issued],
   [checkIf covered "Include qualifying fixed-payment care arrangements"]] ++ pcoriRateRows x covered

def selfPCORRows (x : PlanFee) : TradeRows :=
  let v := (Insurers.calculatePlanFee x).toOption
  let covered := !Insurers.issued x && v.isSome && Insurers.healthFee x
  let atKind := fun k : Insurers.Covering => traceIf (covered && x.kind==k) (Insurers.payerPCOR k)
  let employer := atKind .employer
  let union := atKind .employeeOrganization
  let joint := atKind .multiEmployerJointMEWAorVEBA
  let rural := atKind .ruralCooperative
  let sponsor := traceIf covered (Insurers.payerPCOR x.kind)
  [[ratioIf covered ((v.map (·.feeCents)).getD 0) 100],[sponsor],[sponsor],[employer],[union],
   [joint],[joint],[joint],[joint],[rural],[ratioIf covered x.averageLivesNumerator x.averageLivesDenominator],
   [traceIf covered "At least partly self-insured"],[sponsor],[employer],[union],[joint],[joint],
   [atKind .s501c6],[rural]] ++ pcoriRateRows x covered

def feeProgramRows (x : PlanFee) : TradeRows :=
  let q := x.program
  let bill := (Insurers.calculatePlanFee x).toOption
  let fee := ratioIf bill.isSome ((bill.map (·.feeCents)).getD 0) 100
  let exempt := traceIf (Insurers.excludedProgram q) "Exempt governmental program"
  let govt := traceIf (q==.otherPublic) "Governmental issuer or sponsor"
  let noFee := fun k : Insurers.Program => valueIf (q==k) 0
  [[fee],[traceIf x.coveredAccidentOrHealthIncludingResidentOrPossession "Covered accident or health"],
   [traceIf (Insurers.issued x) "Insurance instrument"],[traceIf true "Include possessions"],
   [govt],[govt],[govt],[exempt],[exempt],[noFee .medicare],[noFee .medicaidOrCHIP],
   [noFee .armedForcesVeteransFederalNonPolicy],[noFee .federalTribalNonPolicy],
   [fee,traceIf bill.isSome "Subtitle F treats fee as tax"],[traceIf bill.isSome "No territorial cover-over"]]

structure EmployerHealth where
  offers : Option EmployerOffers
  coordination : NonconformingPlans
  plans : List PlanFee
  deriving Repr, ToJson, FromJson

structure HealthBill where
  shared : Option ChargeToEmployer
  nonconformityCents : Nat
  planFees : List Insurers.ResearchBill
  directlySponsoredFeeCents : Nat
  issuerFeeCents : Nat
  deriving Repr, DecidableEq, ToJson

def employerHealthBill (x : EmployerHealth) : Option HealthBill := do
  let offers ← x.offers.mapM assessOffers
  let tax ← groupHealthExcise x.coordination
  let rates ← x.plans.mapM (fun a => (Insurers.calculatePlanFee a).toOption)
  let total := (rates.map (·.feeCents)).sum
  let issuer := ((rates.zip x.plans).map (fun (bill,p) => if Insurers.issued p then bill.feeCents else 0)).sum
  return ⟨offers,tax,rates,total-issuer,issuer⟩

def healthCase : EmployerHealth :=
  ⟨some offerExample,twoGroupPlans 99,[Insurers.trustFee false false false,Insurers.trustFee true true false]⟩

theorem issuer_fees_separate :
    (employerHealthBill healthCase).map (fun b => (b.issuerFeeCents,b.directlySponsoredFeeCents)) =
      some (347000,384000) := by decide +kernel

def healthLeviesRule (k : String) (x : EmployerHealth) : Option (Resolution HealthBill) := do
  guard (["US:4375","US:4376","US:4377","US:4980H","US:5000"].contains k)
  let r ← employerHealthBill x
  return .onlyWhen true r r

theorem healthLevies_exact (k : String) (x : EmployerHealth) (r : HealthBill) :
    resolve (healthLeviesRule k) x = some r ↔ permits (healthLeviesRule k) x r :=
  prescribed_effect _ _ _

inductive HealthOfferQuestion where
  | policy (facts : Insurers.PlanFee)
  | plan (facts : Insurers.PlanFee)
  | exclusion (facts : Insurers.PlanFee)
  | offer (facts : EmployerOffers)
  | coordination (facts : NonconformingPlans)
  deriving Repr, ToJson, FromJson

def healthOffersPlan : HealthOfferQuestion → Plan TradeEffect
  | .policy x => ⟨"US:4375",insuranceFeeRows x⟩
  | .plan x => ⟨"US:4376",selfPCORRows x⟩
  | .exclusion x => ⟨"US:4377",feeProgramRows x⟩
  | .offer x => ⟨"US:4980H",offersRows x⟩
  | .coordination x => ⟨"US:5000",groupHealthRows x⟩

abbrev healthOffersRule := readPlan healthOffersPlan
theorem healthOffers_cases (k : String) (x : HealthOfferQuestion) (v : Judgments TradeEffect) :
    resolve (healthOffersRule k) x = some v ↔ permits (healthOffersRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
