import TaxLaw.RailPayPeriods

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def railDefinitionRows (x : RailPeriod) : TradeRows :=
  let a := railroadPay x
  let s := x.service
  let fraction := (coveredServiceFraction s).getD (0,1)
  let on := a.isSome && fraction.1>0
  let rep := s.representative3211
  let lodge := s.employer==.localLodge
  let committee := s.employer==.generalCommittee
  let base := (a.map (·.employeeBase)).getD ⟨0,0,0⟩
  let item := fun k => valueIf (railItems x k>0) (railItems x k)
  let tip := (a.map (·.taxableCashTips)).getD 0
  [[traceIf (s.employer != .excluded && !rep) "Covered employer"],
   [traceIf (on && !rep) "Employee"],[traceIf (on && rep) "Employee representative"],
   [ratioIf on fraction.1 fraction.2],[traceIf s.directedOrIntegratedForRemuneration "Directed or integrated service"],
   [valueIf on base.hi],[traceIf (on && (s.inUS || s.businessOrMembersPrincipallyDomestic)) "Domestic nexus"],
   [traceIf (lodge && s.businessOrMembersPrincipallyDomestic) "Membership"],[traceIf (lodge && s.officeInUS) "Headquarters"],
   [traceIf (on && committee) "General committee"],[traceIf (committee && s.qualifiedLocalBodyRepresented) "Lodge represented"],
   [traceIf (committee && s.businessOrMembersPrincipallyDomestic) "Employees represented"],
   [ratioIf (committee && s.chairRepresentingUSWorkers) fraction.1 fraction.2],
   [traceIf (s.foreignLocalHiringLawApplied && !s.inUS) "Excluded local service"],
   [traceIf on "Compensation"],[valueIf on base.hi,item .otherExcluded],[valueIf on base.firstTier],
   [traceIf on "Apply limits after exclusions"],[valueIf on base.hi],[valueIf (on && !rep) base.hi],
   [valueIf (on && rep) base.hi],[valueIf on 176100],[traceIf on "Separate old-law base"],
   [valueIf on base.secondTier],[traceIf on "Average monthly compensation rule"],[valueIf on 130800],
   [traceIf s.successor "Count eligible predecessor"],
   [traceIf s.successor "Rail service"],[valueIf s.successor x.employeePrior.firstUncapped],
   [traceIf s.successor "Use RRTA definitions"],[valueIf (tip>0) tip],
   [item .sickPay],[item .workersComp],[item .retirementBenefit],[item .unemploymentSickPayOffJob],
   [item .excludedAfterSixMonths],[traceIf x.thirdPartyPaidSickness "Third party as employer"],
   [item .exemptFringe],[item .education127],[traceIf false "Repealed"],[item .mandatoryDeferral],
   [item .nonqualifiedFirstVesting,item .nonqualifiedAlreadyTaxed],[item .meals],[item .exemptMSA],[item .exemptHSA],
   [item .optionExercise,item .optionSale],[item .optionExercise],[item .optionSale],
   [traceIf (s.employer==.controlledService) "Company"],[traceIf (s.employer==.carrier) "Carrier"],
   [dateIf (tip>0 && x.tipsReported>0) (x.tipStatement.getD x.paid),
    dateIf (tip>x.tipsReported) x.paid],[traceIf s.commonPaymaster "Actual disbursements only"]]

structure DistrictOrder where
  attorneyGeneral : Bool
  forSecretary : Bool
  orderAgainstEmployer : Bool
  resident : Bool
  serviceOfProcess : Bool
  deriving Repr, ToJson, FromJson

def railEnforceRows (q : DistrictOrder) : TradeRows :=
  [[traceIf (q.attorneyGeneral && q.forSecretary && (if q.orderAgainstEmployer then q.serviceOfProcess else q.resident))
     "District court has nonexclusive jurisdiction"]]

def railNameRows (chapter : Nat) : TradeRows :=
  [[traceIf (chapter==22) "Railroad Retirement Tax Act"]]

def railMeanTenths (years : List (Nat × Nat)) : Option Nat := do
  guard (years.length==10 && years.all (fun pair => pair.2>0))
  -- Multiply the arithmetic mean by ten before taking the ceiling.
  let total := years.foldl (fun (v : Nat × Nat) (year : Nat × Nat) =>
    (v.1*year.2+year.1*v.2,v.2*year.2)) (0,1)
  return (total.1+total.2-1)/total.2

def railAccountRows (years : List (Nat × Nat)) : TradeRows :=
  let mean := railMeanTenths years
  let rates := Payroll.secondTier (mean.getD 0)
  [[ratioIf true 1310 10000,ratioIf true 490 10000,traceIf true "2025 published rates"],
   [ratioIf mean.isSome rates.1 10000,ratioIf mean.isSome rates.2 10000],
   [ratioIf mean.isSome (mean.getD 0) 10, checkIf mean.isNone "Supply ten consecutive account ratios"],
   traceIf mean.isSome "Included assets divided by benefits and expenses" ::
      years.map (fun p => ratioIf (p.2>0) p.1 p.2),
   [dateIf true ⟨2024,12,1⟩]]

namespace RailroadInstances
deriving instance Repr, ToJson, FromJson for Payroll.RailDebt
end RailroadInstances

structure MonthlyRailAdvance where
  history : Payroll.RailDebt
  representative : Bool
  deemedPaidDeductionsInsideWages : Nat := 0
  deriving Repr, ToJson, FromJson

def oldRailLevy (q : MonthlyRailAdvance) :=
  if Payroll.collectDebt q.history then 4*q.history.paidSubject8aMonthly else 0

def railAdvanceRows (q : MonthlyRailAdvance) : TradeRows :=
  let h := q.history
  let active := Payroll.collectDebt h
  let rep := q.representative
  [[ratioIf (active && !rep) (oldRailLevy q) 100],[ratioIf (active && rep) (oldRailLevy q) 100],
   [valueIf (active && rep) h.paidSubject8aMonthly],
   [traceIf (h.railEmployerOrRep && !active) "Terminated"],[valueIf true h.principalOfPreOct1985TransferFirstOfMonth],
   [valueIf true h.interestRemainingFirstOfMonth]]

def monthlyRailRows (q : MonthlyRailAdvance) : TradeRows :=
  [[traceIf (q.history.railEmployerOrRep && !q.representative) "RUIA employer"],
   [valueIf q.history.railEmployerOrRep q.history.paidSubject8aMonthly],
   [traceIf (q.history.railEmployerOrRep && q.representative) "RUIA representative"],
   [valueIf (q.deemedPaidDeductionsInsideWages>0) q.deemedPaidDeductionsInsideWages,
    traceIf q.history.railEmployerOrRep "Require specific immunity"]]

def railMonthlyRule (k : String) (q : RailPeriod) : Option (Resolution RailTaxes) := do
  guard (["US:3201","US:3202","US:3211","US:3212","US:3221","US:3231","US:3241"].contains k)
  let r ← railroadPay q
  return .onlyWhen true r r

theorem railMonthly_exact (k : String) (q : RailPeriod) (r : RailTaxes) :
    resolve (railMonthlyRule k) q = some r ↔ permits (railMonthlyRule k) q r :=
  prescribed_effect _ _ _

def simpleRail (rep : Bool) : RailPeriod := {
  service := {employer := .carrier,representative3211 := rep,directedOrIntegratedForRemuneration := true},
  paid := ⟨2025,3,31⟩,filing := .single,pay := [(.ordinary,250000)]}

def railGratuities : RailPeriod :=
  {(simpleRail false) with
    pay := [(.ordinary,5000),(.sickPay,800)],receivedCashTipsThisMonth := 100,tipsReported := 90,
    employerFundsAvailableForTipsCents := 1000,tipStatement := some ⟨2025,3,31⟩}

def oldRailTransfer : MonthlyRailAdvance := ⟨⟨true,5000,0,0,true⟩,false,200⟩

def committeeChair (miles : Nat) : RailService := {
  employer := .generalCommittee,directedOrIntegratedForRemuneration := true,
  businessOrMembersPrincipallyDomestic := false,officeInUS := false,chairRepresentingUSWorkers := true,
  mileageOrBoardRatio := some (miles,100)}

theorem tiers_match_previous_annual_computation :
    (railroadPay (simpleRail false)).map (·.withheldCents) =
      (Payroll.tickets (Payroll.ride 250000 0)).toOption.map (·.employerWithholdsCents) ∧
    (railroadPay (simpleRail true)).map (fun v => v.employeeTierOne+v.employeeTierTwo+v.additionalDue) =
      (Payroll.tickets (Payroll.ride 250000 0 true)).toOption.map (·.employeeTaxOnRailCents) := by decide +kernel

def formerRailEmployee : RailPeriod :=
  {(simpleRail false) with
    pay := [(.ordinary,200000),(.formerTermLife,2000)]}

theorem former_life_excludes_extra_from_W2_N :
    (railroadPay formerRailEmployee).map (fun r =>
      (r.formerLifeCollectedOnReturn,r.netEmployeeDueAfterWithholding)) = some (2900,4700) := by decide +kernel

theorem tips_are_employee_only :
    (railroadPay railGratuities).map (fun v =>
      (v.employeeBase.hi,v.employerBase.hi,v.employeeBase.secondTier,v.collectibleTipsCents)) =
      some (5900,5800,5100,1000) := by decide +kernel

theorem partial_mileage_threshold :
    coveredServiceFraction (committeeChair 9) = some (0,1) ∧
    coveredServiceFraction (committeeChair 10) = some (10,100) := by decide +kernel

theorem round_mean_up :
    (railMeanTenths ((5,2)::List.replicate 9 (24,10))).map Payroll.secondTier = some (1810,490) :=
  by decide +kernel

theorem old_rail_levy_terminates_permanently (w p i : Nat) :
    oldRailLevy ⟨⟨true,w,p,i,true⟩,false,0⟩ = 0 := by
  simp [oldRailLevy,Payroll.collectDebt]

inductive RailQuestions where
  | employee (facts : RailPeriod)
  | collection (facts : RailPeriod)
  | official (facts : RailPeriod)
  | unionEarnings (facts : RailPeriod)
  | carrier (facts : RailPeriod)
  | scope (facts : RailPeriod)
  | compulsion (facts : DistrictOrder)
  | name (facts : Nat)
  | account (facts : (List (Nat × Nat)))
  | recovery (facts : MonthlyRailAdvance)
  | coverage (facts : MonthlyRailAdvance)
  deriving Repr, ToJson, FromJson

def railLeviesPlan : RailQuestions → Plan TradeEffect
  | .employee x => ⟨"US:3201",employeeRailRows x⟩
  | .collection x => ⟨"US:3202",railDeductRows x⟩
  | .official x => ⟨"US:3211",representativeRailRows x⟩
  | .unionEarnings x => ⟨"US:3212",representativeWages x⟩
  | .carrier x => ⟨"US:3221",employerRailRows x⟩
  | .scope x => ⟨"US:3231",railDefinitionRows x⟩
  | .compulsion x => ⟨"US:3232",railEnforceRows x⟩
  | .name x => ⟨"US:3233",railNameRows x⟩
  | .account x => ⟨"US:3241",railAccountRows x⟩
  | .recovery x => ⟨"US:3321",railAdvanceRows x⟩
  | .coverage x => ⟨"US:3322",monthlyRailRows x⟩

abbrev railLeviesRule := readPlan railLeviesPlan
theorem railLevies_cases (k : String) (x : RailQuestions) (v : Judgments TradeEffect) :
    resolve (railLeviesRule k) x = some v ↔ permits (railLeviesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
