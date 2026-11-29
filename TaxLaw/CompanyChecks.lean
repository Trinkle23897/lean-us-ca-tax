import TaxLaw.Company

namespace TaxLaw.Cases
open Corp

def regularCA : Activities :=
  ⟨true,true,true,true,⟨280000,280000⟩,⟨9000,9000⟩,⟨40000,40000⟩,false,false,365,false⟩
def regularUS : Federal :=
  { group := ⟨2020, List.replicate 5 ⟨12,100000,100000,280000⟩,false,none⟩,
    losses := [], adjustedFinancialIncome := 100000, eligibleBookLoss := 0,
    regularFTC := 0, camtFTC := 0, erosion := ⟨false,0,180000,0⟩ }
def company : Corporation2025 :=
  ⟨100000,0,0,0,0,.currentLiabilityDeductible, regularUS,
    {activities := regularCA, apportionment := .allHere}⟩

def interstate : Corporation2025 := {company with
  state := {activities := ⟨false,false,false,false,⟨810000,2800000⟩,⟨0,9000⟩,⟨0,40000⟩,
                            false,false,365,false⟩,
            apportionment := .singleSales, solicitation := some ⟨true,true,true,true⟩} }

def lossYear (n : Nat) : Corporation2025 := {company with
  operatingProfit := n, us := {regularUS with losses := [⟨2017,100000⟩,⟨2018,800000⟩]},
  state := {company.state with
    ordinaryNOL := 900000, eligibleAMTNOL := 900000, eligibleDisaster := 5000, eligibleAMTDisaster := 5000} }

def largeCo : Corporation2025 := {company with
  operatingProfit := 200000000, stateDeduction := .paidOrAccrued 0,
  us := {regularUS with
    group := ⟨2020, List.replicate 5 ⟨12,1000000001,1000000001,1500000000⟩,false,none⟩,
    adjustedFinancialIncome := 1000000000, erosion := ⟨false,300000000,1300000000,0⟩},
  state := { company.state with
    activities := {regularCA with sales := ⟨1500000000,1500000000⟩}} }

def newCorp := {company with
  operatingProfit := 0,
  us := {regularUS with group := ⟨2025,[],false,none⟩, adjustedFinancialIncome := 0},
  state := {company.state with activities := {regularCA with firstTaxableYearAfterSOS := true}} }

def retainedCompany (stake : Nat) : Corporation2025 :=
  {company with us := {regularUS with retained := some {
    category := .ordinary, adjustedOrdinaryGross := 280000, holdingIncome := 168000,
    maxFiveValue := stake, outstandingThen := 10000, merelyHolding := false, personalService := false,
    beyondReasonableNeeds := true, preponderanceToContrary := false, establishedAvoidance := none,
    priorAccumulatedEP := 240000, reasonableRetainedEP := 15000, capitalGainDeduction535 := 0,
    other535 := 0, other545 := 0, allowablePrecedingLoss545 := 0,
    dividendsPaid535 := 30000, dividendsPaid545 := 30000,
    verifiedIndependentCompanyAdjustmentsAttributionAndAccruals := true }}}

def firms : List (String × Corporation2025) :=
  [("company",company), ("protected",interstate), ("new-company",newCorp),
   ("accumulated",retainedCompany 5000), ("personal-holding",retainedCompany 5001),
   ("nol-below",lossYear 999999), ("nol-at",lossYear 1000000), ("large-company",largeCo)]

def entity (c : Corporation2025) := (Corp.calculate c).toOption

theorem ordinary_company :
    (entity company).map (fun s => (s.federal.beforeLoss,s.federal.netTax,s.california.tax,s.netTax)) =
    some (91160,19144,8840,27984) := by decide +kernel

theorem minimum_exception :
    (entity interstate).map (fun s => (s.protectedTrade,s.california.tax)) = some (true,800) ∧
    (entity newCorp).map (·.california.tax) = some 0 := by decide +kernel

theorem ca_nol_boundary :
    (entity (lossYear 999999)).map (·.california.taxable) = some 94999 ∧
    (entity (lossYear 1000000)).map (·.california.taxable) = some 995000 := by decide +kernel

theorem three_taxes :
    (entity largeCo).map (fun s =>
      (s.federal.regular,s.federal.beat,s.federal.addedCAMT,s.federal.netTax)) =
      some (42000000,8000000,100000000,150000000) := by decide +kernel
end TaxLaw.Cases
