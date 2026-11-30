import TaxLaw.ForeignMinimumCreditsByYear
import TaxLaw.CreditExceptionsUnderBEAT

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive ForeignPayment where
  | deductible | depreciable | reinsure803 | reinsure832 | inversion
  | costOfService | derivative | excluded172or245Aor250
  deriving DecidableEq, ToJson, FromJson, Repr

inductive Underlying59A where
  | share | debt | tradedCommodity | currency | rateOrIndex | depositaryReceipt | other
  deriving DecidableEq, ToJson, FromJson, Repr

structure RelatedPayment where
  foreignRecipient : Bool
  companyReturn : Bool := true
  payment : ForeignPayment
  deducted : Nat
  withheldBps : Nat := 0
  voteAfter318 : Nat := 0
  valueAfter318 : Nat := 0
  related267or707ToCompanyOrOwner : Bool := false
  related482 : Bool := false
  relatedSurrogateAfter7874 : Bool := false
  domesticUnder7874b : Bool := false
  firstSurrogateDate : Nat := 0
  sameExpandedGroupAsEligibleSurrogate : Bool := false
  serviceMethodWithoutSignificanceTest : Bool := false
  chargeEqualsServiceCost : Bool := false
  reference : Underlying59A := .other
  underlyingItself : Bool := false
  insuranceContract : Bool := false
  markedToMarket : Bool := false
  gainOrdinary : Bool := false
  itemsOrdinary : Bool := false
  reported6038A : Bool := false
  independentlyErodes : Bool := false
  nonDerivativePart : Bool := false
  deriving ToJson, FromJson, Repr

def related59A (p : RelatedPayment) :=
  Alt.related25 p.voteAfter318 p.valueAfter318 p.related267or707ToCompanyOrOwner p.related482

def lateSurrogate (p : RelatedPayment) :=
  p.relatedSurrogateAfter7874 && !p.domesticUnder7874b && !Alt.excludeSurrogateBefore p.firstSurrogateDate

def serviceExempt59A (p : RelatedPayment) :=
  p.payment == .costOfService && p.serviceMethodWithoutSignificanceTest && p.chargeEqualsServiceCost

def derivativeTests (p : RelatedPayment) : Alt.Derivative :=
  ⟨p.payment == .derivative && p.reference != .other && !p.underlyingItself && !p.insuranceContract,
   p.markedToMarket,p.gainOrdinary && p.itemsOrdinary,p.reported6038A,p.independentlyErodes,p.nonDerivativePart⟩

def relatedLine (p : RelatedPayment) : Alt.BenefitLine :=
  let kind := match p.payment with
    | .deductible => Alt.ErosionKind.ordinaryDeduction
    | .costOfService => if serviceExempt59A p then .serviceCostException else .ordinaryDeduction
    | .derivative => .derivative (derivativeTests p)
    | .depreciable => .depreciation
    | .reinsure803 | .reinsure832 => .reinsurance
    | .inversion => .surrogate
    | .excluded172or245Aor250 => .excluded172_245A_250
  let party := if p.payment == .inversion then lateSurrogate p || p.sameExpandedGroupAsEligibleSurrogate
               else related59A p
  ⟨kind,p.companyReturn,p.foreignRecipient && party,p.deducted,p.withheldBps⟩

/-- Aggregate income used for the three preceding annualized years under §52(a). -/
structure GrossYear59A where
  months : Nat
  domestic : Nat
  foreignEffectivelyConnected : Nat
  otherForeign : Nat
  deriving ToJson, FromJson, Repr

def annualGross59A (rows : List GrossYear59A) :=
  (rows.map (fun x => Corp.scale x.months * (x.domestic+x.foreignEffectivelyConnected))).sum

def receiptsMet59A (rows : List GrossYear59A) :=
  !rows.isEmpty && rows.length≤3 && rows.all (fun a => 0<a.months && a.months≤12) &&
    annualGross59A rows ≥ 500000000*27720*rows.length

structure PaymentSurvey where
  began : Nat := 2025
  preceding : List GrossYear59A
  companyAndPredecessorYears : Nat := 3
  eligibleCorporation : Bool := true
  bank : Bool := false
  registeredDealer : Bool := false
  exceptionToDealerRule : Bool := false
  selected : RelatedPayment
  remainder : List RelatedPayment := []
  otherDeductions : Nat := 0
  related163j : Nat := 0
  other163j : Nat := 0
  suspendedInterest : Nat := 0
  lossesWithOriginRate : List (Nat × Nat × Nat) := []
  taxableBeforeAdjustments : Int
  regular26 : Nat
  creditsNetOf33_37_53 : Nat := 0
  research41 : Nat := 0
  housing42 : Nat := 0
  generation45 : Nat := 0
  investment48 : Nat := 0
  reviewedGroupAttributionAndCredits : Bool
  deriving ToJson, FromJson, Repr

def relevantNOL59A (q : PaymentSurvey) :=
  (q.lossesWithOriginRate.map (fun (y,bps,amount) => Alt.addback172 y bps amount)).sum

def groupPayments59A (q : PaymentSurvey) : Alt.ErosionCase :=
  ⟨q.eligibleCorporation,receiptsMet59A q.preceding,
   (q.bank || q.registeredDealer) && !q.exceptionToDealerRule,
   (q.selected::q.remainder).map relatedLine, q.otherDeductions,
   q.taxableBeforeAdjustments+relevantNOL59A q,q.regular26,q.creditsNetOf33_37_53,
   q.research41,q.housing42+q.generation45+q.investment48,q.reviewedGroupAttributionAndCredits⟩

def paymentScope (q : PaymentSurvey) :=
  (q.began==2025 || q.began==2026) && Alt.erosionCase (groupPayments59A q) &&
    q.preceding.length==min 3 q.companyAndPredecessorYears && !q.preceding.isEmpty &&
    q.preceding.all (fun x => 1≤x.months && x.months≤12) &&
    q.lossesWithOriginRate.all (fun (year,bps,_) => year<q.began && bps≤10000) &&
    (q.selected::q.remainder).all (fun p => p.voteAfter318≤10000 && p.valueAfter318≤10000)

def yearAmount59A (q : PaymentSurvey) : Alt.ErosionResult :=
  let x := groupPayments59A q
  let r := Alt.eroding x
  let rate := Alt.rate59A q.began x.bankDealerRulesAfterExceptions
  let target := if r.subject then (rate*r.modified+5000)/10000 else 0
  let first := target-(x.regular26-(x.allowedChapterCredits-x.research41))
  let shield := Corp.eighty (min first x.applicable42_45_48)
  {r with rateBps := rate,minimum := target,without42_45_48 := first,
          protected42_45_48 := shield,tax := first-shield}

def paymentsAtLimit (year : Nat) : PaymentSurvey :=
  let p : RelatedPayment :=
    {foreignRecipient := true,payment := .deductible,deducted := 20000000,voteAfter318 := 2500}
  {began := year,preceding := List.replicate 3 ⟨12,499999999,1,80000⟩,selected := p,
   remainder := [{p with payment := .depreciable,companyReturn := false,deducted := 10000000}],
   otherDeductions := 970000000,taxableBeforeAdjustments := 10000000,regular26 := 2100000,
   creditsNetOf33_37_53 := 1000000,research41 := 100000,housing42 := 200000,
   reviewedGroupAttributionAndCredits := true}

theorem group_ratio_and_company_bill :
    let q := paymentsAtLimit 2025
    let r := yearAmount59A q
    r.tax = (Alt.eroding (Alt.bill 0 false)).tax ∧
    (r.groupAmount,r.companyAmount,r.tax,(yearAmount59A (paymentsAtLimit 2026)).tax) =
      (30000000,20000000,1640000,1790000) := by decide +kernel

theorem one_vote_point59A :
    let q := paymentsAtLimit 2025
    ¬(yearAmount59A {q with selected := {q.selected with voteAfter318 := 2499}}).subject := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
