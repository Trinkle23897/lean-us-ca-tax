import TaxLaw.HistoricVenue
namespace TaxLaw.TraderRights
open SourceReading Merchants

def retailFund : Article "CA:7101" :=
  ⟨direct (fun coveredReceipts_notSpecial6452_1 : Nat × Bool => coveredReceipts_notSpecial6452_1.2)
     (fun q => (q.1,"Board to Treasurer to Retail Sales Tax Fund subject to statutory overrides"))⟩
def recoveryFund : Article "CA:7101.3" :=
  ⟨onFacts (fun tax6051_5or6201_5AndRefunds : Nat × Nat =>
    (tax6051_5or6201_5AndRefunds.1-tax6051_5or6201_5AndRefunds.2,"Fiscal Recovery Fund"))⟩
structure Allocation where
  fiscalStartYear : Nat
  fundAvailableLessRefunds : Nat
  specialFuelExcessEstimate : Nat
  post1989IncreasePlusUseAndDieselRevenues : Nat
  localRevenue : Nat
  safetyRevenue : Nat
def transportAll (y : Nat) := 2009 ≤ y && y ≤ 2012
def dedicated (x : Allocation) :=
  x.specialFuelExcessEstimate+x.post1989IncreasePlusUseAndDieselRevenues+x.localRevenue+x.safetyRevenue
def accounts (x : Allocation) :=
  let mass := if transportAll x.fiscalStartYear then x.specialFuelExcessEstimate else x.specialFuelExcessEstimate/2
  (mass,x.specialFuelExcessEstimate-mass+x.post1989IncreasePlusUseAndDieselRevenues,x.localRevenue,x.safetyRevenue,
    x.fundAvailableLessRefunds-dedicated x)
def destinations : Article "CA:7102" :=
  ⟨direct (fun x => x.fiscalStartYear ≥ 2009 && dedicated x ≤ x.fundAvailableLessRefunds) accounts⟩
def lostDiesel : Article "CA:7102.1" :=
  ⟨direct (fun transfer_transaction_netWouldBeWithout6357_4 : Date × Date × Nat =>
    20230401 ≤ transfer_transaction_netWouldBeWithout6357_4.1.stamp &&
    transfer_transaction_netWouldBeWithout6357_4.1.stamp < 20240401 &&
    20221001 ≤ transfer_transaction_netWouldBeWithout6357_4.2.1.stamp &&
    transfer_transaction_netWouldBeWithout6357_4.2.1.stamp ≤ 20230930)
    (fun p => (p.2.2,"Quarterly DOF-concurred estimate excluding Local Revenue 2011. Transfer to Public Transportation."))⟩
theorem balanced (x : Allocation) (valid : dedicated x ≤ x.fundAvailableLessRefunds) :
    let a := accounts x
    a.1+a.2.1+a.2.2.1+a.2.2.2.1+a.2.2.2.2 = x.fundAvailableLessRefunds := by
  simp only [accounts,dedicated] at *; split <;> omega

def congest : Article "CA:7104" :=
  ⟨direct (fun d : Date => 20030701 ≤ d.stamp && d.stamp ≤ 20080630)
    (fun d => (if d.stamp ≥ 20080401 then 93400000 else 169500000,"Quarterly Traffic Congestion Relief before residual split"))⟩
def delayed : Article "CA:7104.1" :=
  ⟨direct (fun suspendedXIXB_andNoAllocations : Bool × Bool =>
    suspendedXIXB_andNoAllocations.1 && suspendedXIXB_andNoAllocations.2)
    (fun _ => "No §7104(f) city and county requirement for year")⟩
def quarterlyWeights : Article "CA:7104.2" :=
  ⟨direct (fun fiscalYear : Nat => fiscalYear ≥ 2008)
    (fun y => ("99315, 99314, 99313, capital, county, city per thousand",
       if transportAll y then [200,0,0,400,200,200] else [50,75,75,400,200,200]))⟩
def budgetOnly : Article "CA:7104.3" :=
  ⟨direct (fun financeOrdered_budgetYear_advance : Bool × Nat × Nat =>
    financeOrdered_budgetYear_advance.1 && financeOrdered_budgetYear_advance.2.1 ≥ 2013)
    (fun x => (x.2.2,"Advance available as cash for budgeting. Exclude unliquidated accruals from balance."))⟩
def highway (byDay : Nat) := onFacts (fun assets_liabilities : Nat × Nat =>
   ("Move both to State Highway Account by",byDay,assets_liabilities))
def investAll : Article "CA:7104.4" := ⟨highway 20160630⟩
def deferredAll : Article "CA:7105.1" := ⟨highway 20200101⟩
def distribute (amount unit : Nat) := direct (fun ordinaryInterestSum : Nat => 5*unit+ordinaryInterestSum ≤ amount)
    (fun interest => (2*unit,unit,unit,unit,interest,amount-5*unit-interest,
      "Principal retained, cities, counties, public transport, allocated interest and traffic relief"))
def splitFunds03 : Article "CA:7105" := ⟨distribute 495000000 96000000⟩
def splitFunds04 : Article "CA:7106" := ⟨distribute 920000000 116000000⟩
def appropriation : Article "CA:7107" :=
  ⟨direct (fun generalTransfersStartingYear : Nat => 2005 ≤ generalTransfersStartingYear && generalTransfersStartingYear ≤ 2007)
    (fun _ => "Continuous appropriation for §7104 as of 2002-03-06")⟩
end TaxLaw.TraderRights
