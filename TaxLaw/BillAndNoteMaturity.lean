import TaxLaw.BillPeriods

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Interest.Registration

structure RegistrationSale where
  facts : Interest.Registration
  issuerTax4701 : Bool
  profit : Int
  deriving Repr, ToJson, FromJson

def bearerGain (x : RegistrationSale) :=
  if Markets.unregistered x.facts x.issuerTax4701 then x.profit.toNat else 0

def registrationRows (x : RegistrationSale) : TradeRows :=
  let required := Interest.needsRegistration x.facts
  [[valueIf required (bearerGain x),traceIf x.issuerTax4701 "Issuance-tax exception"],
   [traceIf required "Apply §163(f) definitions"],[traceIf required "Registration required"],
   [traceIf x.facts.registeredIncludingBookEntry "Registered, including qualifying book entry"]]

structure DebtRetirement where
  issued : California.Date
  bought : California.Date
  ended : California.Date
  naturalPersonIssuer : Bool := false
  independentPurchase : Bool := true
  retirement : Bool := true
  proceeds : Nat
  adjustedBeforeCurrent : Nat
  intentionalCallAtIssue : Bool := false
  exempt : Bool := false
  premium : Bool := false
  totalOID : Nat := 0
  previousInclusionsIgnoringAcquisitionPremium : Nat := 0
  short : Option BillDetails := none
  registration : Option Interest.Registration := none
  issuerTax4701 : Bool := false
  capitalClassificationNoMarketDiscountOrOtherRecaptureVerified : Bool
  deriving Repr, ToJson, FromJson

structure MaturityIncome where
  annualInclusion : Nat
  adjusted : Nat
  accruedBill : Nat
  calledOrShortOrdinary : Nat
  registrationOrdinary : Nat
  total : Markets.Entry
  deriving DecidableEq, Repr, ToJson

def naturalExclusion (x : DebtRetirement) :=
  x.naturalPersonIssuer && x.issued.stamp<19970609 && !(x.independentPurchase && x.bought.stamp>19970608)

def settleRetirement (x : DebtRetirement) : Option MaturityIncome := do
  guard (x.capitalClassificationNoMarketDiscountOrOtherRecaptureVerified && !naturalExclusion x &&
    Markets.possible x.issued x.bought && Markets.possible x.bought x.ended && x.ended.valid2025 &&
    x.previousInclusionsIgnoringAcquisitionPremium ≤ x.totalOID &&
    x.short.all (fun q => q.bill.issued==x.issued && q.bill.bought==x.bought &&
      q.bill.examined==x.ended && q.currentBasis==x.adjustedBeforeCurrent && !x.exempt && !x.intentionalCallAtIssue))
  let short ← x.short.mapM billForYear
  let accrued := (short.map (·.newIncome)).getD 0
  let adjusted := x.adjustedBeforeCurrent+accrued
  let gain := x.proceeds-adjusted
  let intended := x.intentionalCallAtIssue && !x.exempt && !x.premium
  let c := Markets.Maturity.mk false true x.retirement gain intended
    (x.totalOID-x.previousInclusionsIgnoringAcquisitionPremium) (x.short.map holdingBill)
  let portion ← match x.short with
    | none => pure 0
    | some q =>
      if Markets.accruesShort (holdingBill q) then pure 0
      else (billThrough q false x.ended).map (fun amount => amount-q.bill.discountAlreadyIncludible)
  let ordinary := if x.short.any (·.dailyYield.isSome) then min gain portion else Markets.gain1271 c
  let bearer := if x.registration.any (fun r => Markets.unregistered r x.issuerTax4701) then gain-ordinary else 0
  let capital := (x.proceeds:Int)-adjusted-ordinary-bearer
  let e := {Markets.categorized (Markets.laterYear x.bought x.ended) capital with
    ordinary := ordinary+bearer,interest := accrued}
  return ⟨accrued,adjusted,portion,ordinary,bearer,e⟩

def maturityRows (x : DebtRetirement) : TradeRows :=
  let result := settleRetirement x
  let r := result.getD ⟨0,0,0,0,0,{}⟩
  let ok := result.isSome
  let short := x.short.getD (yearCrossingBill false)
  let b := short.bill
  let recoup := ok && x.short.isSome && !Markets.accruesShort (holdingBill short)
  let gov := recoup && b.government
  let privateBond := recoup && !b.government
  let call := ok && x.intentionalCallAtIssue
  let compound := short.dailyYield.isSome
  let held := civilDay x.ended-civilDay x.bought
  let bought := civilDay b.maturity-civilDay x.bought
  let issued := civilDay b.maturity-civilDay x.issued
  let (n,d) := short.dailyYield.getD (0,1)
  [[impactIf ok r.total,checkIf (!ok && !naturalExclusion x) "Verify dates, basis, prior amounts and call status"],
   [valueIf (ok && x.retirement) x.proceeds],
   [valueIf call r.calledOrShortOrdinary],[valueIf call x.totalOID],
   [valueIf call x.previousInclusionsIgnoringAcquisitionPremium],[valueIf call r.calledOrShortOrdinary],
   [traceIf (call && (x.exempt || x.premium)) "Intended call exception"],[traceIf x.exempt "Exempt obligation"],
   [traceIf x.premium "Bought at premium"],
   [valueIf gov r.calledOrShortOrdinary],[traceIf gov "Taxable short government debt"],
   [valueIf gov (b.redemption-b.purchasePrice)],[ratioIf (gov && !compound) held bought],
   [countIf gov held],[countIf gov bought],[valueIf (gov && compound) r.accruedBill],
   [valueIf (gov && compound) b.purchasePrice],[ratioIf (gov && compound) n d],
   [traceIf (gov && compound) "Irrevocable daily yield"],
   [valueIf privateBond r.calledOrShortOrdinary],[traceIf privateBond "Nongovernment short obligation"],
   [dateIf privateBond b.maturity],[traceIf privateBond "Exclude government issuers"],
   [ratioIf (privateBond && !compound) held issued],[countIf privateBond held],[countIf privateBond issued],
   [valueIf (privateBond && compound) r.accruedBill],[valueIf (privateBond && compound) b.issuePrice],
   [ratioIf (privateBond && compound) n d],[traceIf (privateBond && compound) "Irrevocable daily yield"],
   [traceIf (naturalExclusion x) "Excluded pre-June 9, 1997 natural person debt"],
   [dateIf (x.naturalPersonIssuer && x.independentPurchase && x.bought.stamp>19970608) x.bought],
   [valueIf ok r.adjusted,traceIf ok "Do not duplicate previously includible amounts"]]

def billRedemption (current : Bool) : DebtRetirement :=
  let q := yearCrossingBill current
  {issued := q.bill.issued,bought := q.bill.bought,ended := q.bill.examined,
   proceeds := q.bill.redemption,adjustedBeforeCurrent := q.currentBasis,short := some q,
   capitalClassificationNoMarketDiscountOrOtherRecaptureVerified := true}

def compoundingBill : BillDetails :=
  let q := yearCrossingBill true
  let bill := {q.bill with
    issued := ⟨2025,3,20⟩,bought := ⟨2025,3,20⟩,maturity := ⟨2025,3,22⟩,examined := ⟨2025,3,21⟩,
    redemption := 100020,discountAlreadyIncludible := 0}
  {q with bill,dailyYield := some (1,10000),currentBasis := 100000}

def unregisteredNote (excise : Bool) : RegistrationSale :=
  ⟨⟨false,true,true,false,false⟩,excise,6000⟩

theorem maturity_avoids_double_tax :
    (settleRetirement (billRedemption true)).map (fun p => (p.annualInclusion,p.calledOrShortOrdinary)) =
      some (1350,0) ∧
    (settleRetirement (billRedemption false)).map (fun p => (p.annualInclusion,p.calledOrShortOrdinary)) =
      some (0,2700) := by decide +kernel

theorem yield_and_registration_conditions :
    (billForYear compoundingBill).map (·.newIncome) = some 10 ∧
    bearerGain (unregisteredNote false) = 6000 ∧ bearerGain (unregisteredNote true) = 0 :=
  by decide +kernel

inductive ObligationPeriods where
  | redemption (facts : DebtRetirement)
  | shortCoupon (facts : BillDetails)
  | billExpense (facts : BillDetails)
  | billBasis (facts : BillDetails)
  | registeredDebt (facts : RegistrationSale)
  deriving Repr, ToJson, FromJson

def billIncomePlan : ObligationPeriods → Plan TradeEffect
  | .redemption x => ⟨"US:1271",maturityRows x⟩
  | .shortCoupon x => ⟨"US:1281",shortIncomeRows x⟩
  | .billExpense x => ⟨"US:1282",shortExpenseRows x⟩
  | .billBasis x => ⟨"US:1283",shortBasisRows x⟩
  | .registeredDebt x => ⟨"US:1287",registrationRows x⟩

abbrev billIncomeRule := readPlan billIncomePlan
theorem billIncome_cases (k : String) (x : ObligationPeriods) (v : Judgments TradeEffect) :
    resolve (billIncomeRule k) x = some v ↔ permits (billIncomeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
