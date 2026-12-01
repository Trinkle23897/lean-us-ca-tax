import TaxLaw.ReviewEvidence
import TaxLaw.AbroadPartner
import TaxLaw.Options

namespace TaxLaw.PartnershipEvidence
open Lean CodeConstructionLaw ReviewEvidence
open Withheld (EffectivelyConnected Partner owing)

/-- One §704 share, in dollars. Use allowed ECI items after the
    partnership-level netting rules. This worksheet allocates its optional
    §1.1446-6 reductions to the ordinary bucket. -/
structure Allocation where
  foreignPartner : Bool
  kind : Partner
  netOrdinaryBeforeAdjustments : Int
  separateOrdinaryItems : List Int
  oilGasCostDepletion : Nat
  net28 : Nat
  net25 : Nat
  net20 : Nat
  documentedPreferentialRates : Bool
  partnerStateLocalWithheldAndRemitted : Nat
  allowedLossesOn8804C : Nat
  soleECIActivityCertified : Bool
  mayRelyOn8804C : Bool
  deriving Repr, ToJson, FromJson

def ordinary (x : Allocation) : Int :=
  x.netOrdinaryBeforeAdjustments + x.separateOrdinaryItems.sum - x.oilGasCostDepletion

def reductionTenths (x : Allocation) :=
  9*x.partnerStateLocalWithheldAndRemitted +
    if x.mayRelyOn8804C then 10*x.allowedLossesOn8804C else 0

def bucket (x : Allocation) (after : Bool) : EffectivelyConnected :=
  ⟨10*(ordinary x).toNat - (if after then reductionTenths x else 0),
    10*x.net28,10*x.net25,10*x.net20,x.documentedPreferentialRates,0⟩

/-- The $1,000 comparison is annual and precedes both optional reductions.
    Owing on tenths of dollars returns tenths of cents. -/
def small (x : Allocation) :=
  x.mayRelyOn8804C && x.soleECIActivityCertified && owing x.kind (bucket x false) < 1000000

def allocation (x : Allocation) : List (Norm Effect) :=
  let mixed := x.net28+x.net25+x.net20 > 0 && 10*ordinary x < (reductionTenths x : Int)
  let usable := x.foreignPartner && !mixed
  let tax := if small x then 0 else (owing x.kind (bucket x true)+5)/10
  [clause True (!x.foreignPartner) (.duty "Include separately stated ECI and use cost depletion."),
   clause (x.foreignPartner && mixed) False (.missing "Apply netting and allocate excess reductions among the gain categories."),
   clause usable False (.units "cents of annual ECTI after ordinary reductions"
     (10*Withheld.cashECI (bucket x true))),
   clause usable False (.finding "Single activity certificate and unreduced tax below $1,000" (small x)),
   clause usable False (.cents tax)]

def income : Allocation :=
  ⟨true,.individual,6100,[350,-150],100,1000,1000,2000,true,100,110,false,true⟩

theorem reduces_to_partner_worksheet :
    (bucket income true).ordinaryAfterReductions = 60000 ∧
    owing .individual (bucket income true) / 10 =
      owing .individual ⟨6000,1000,1000,2000,true,5000⟩ ∧
    (allocation {income with foreignPartner := false}).map judge =
      [.excepted,.unmet,.unmet,.unmet,.unmet] := by decide +kernel

theorem small_test_before_reductions :
    let x : Allocation := ⟨true,.individual,0,[],0,0,0,5000,true,0,0,true,true⟩
    !small x ∧ small {x with net20 := 4999} ∧
      !small {x with net20 := 4999, mayRelyOn8804C := false} := by decide +kernel

inductive PublicEvent where
  | incomeDistribution (ectiCents : Nat) (foreign corporate : Bool)
  | brokerTransfer (adjustedRealizedCents : Nat)
      (reliableNonforeign treatyExempt qualifyingDealer qualifiedNoticeOrOtherException : Bool)
  deriving Repr, ToJson, FromJson

structure PublicInterest where
  publiclyTraded : Bool
  corporation7704 : Bool
  event : PublicEvent
  deriving Repr, ToJson, FromJson

/-- Taxable distribution component and broker amount realized after
    the ordering, qualified notice and look-through rules. -/
def traded (x : PublicInterest) : List (Norm Effect) :=
  let ptp := x.publiclyTraded && !x.corporation7704
  [clause True False (.duty "Treasury issues §1446 transfer and publicly traded partnership guidance.")] ++
    match x.event with
    | .incomeDistribution c foreign corporate =>
      [clause ptp (!foreign) (.cents ((c*(if corporate then 21 else 37)+50)/100 : Nat)),
       clause (ptp && foreign && c > 0) False (.duty "PTP or nominee reports on Forms 1042 and 1042-S.")]
    | .brokerTransfer c a b d e =>
      [clause ptp (a || b || d || e) (.cents ((c+5)/10 : Nat))]

theorem ptp_exceptions (c : Nat) :
    ((traded ⟨true,false,.brokerTransfer c false true false false⟩).map judge)[1]? = some .excepted ∧
    ((traded ⟨true,true,.incomeDistribution c true true⟩).map judge)[1]? = some .unmet := ⟨rfl,rfl⟩

structure Prior where
  twelveMonths : Bool
  incomeReturnAndCurrent8804Timely : Bool
  priorECTI : Nat
  currentExpectedECTI : Nat
  priorUnreducedTaxCents : Nat
  deriving Repr, ToJson, FromJson

def eligible (p : Prior) :=
  p.twelveMonths && p.incomeReturnAndCurrent8804Timely && 2*p.priorECTI ≥ p.currentExpectedECTI

/-- Form 8804-W regular method, constant estimate, full tax year.
    The prior-year line is optional. Schedule A penalty relief separately
    depends on amounts and dates actually paid. -/
structure Estimates where
  nonpublicFullYearRegularMethod : Bool
  yearStart : California.Date
  applicableHolidays : List California.Date
  aggregateLine7Cents : Nat
  useLine8 : Option Prior
  deriving Repr, ToJson, FromJson

def estimateBase (x : Estimates) :=
  match x.useLine8 with
  | none => x.aggregateLine7Cents
  | some p => if eligible p then min x.aggregateLine7Cents p.priorUnreducedTaxCents
              else x.aggregateLine7Cents

def due (x : Estimates) (m : Nat) :=
  Returns.following {ISO.afterMonths x.yearStart (m-1) with day := 15} x.applicableHolidays

def installments (x : Estimates) : List (Norm Effect) :=
  let ok := x.nonpublicFullYearRegularMethod && x.yearStart.valid && x.yearStart.day == 1 &&
    x.applicableHolidays.all (·.valid)
  let payable := ok && x.aggregateLine7Cents ≥ 50000
  [clause True False (.duty "For §6655 treat the withholding as §11 tax and the partnership as a corporation, with regulatory adjustments."),
   clause (!ok) False (.missing "Full regular year, first day and applicable legal holidays."),
   clause ok (x.aggregateLine7Cents < 50000) (.ratio (estimateBase x) 4),
   clause (payable && x.useLine8.isSome) False (.finding "Regular installments use the prior-year safe-harbor amount"
      (x.useLine8.any fun y => eligible y && estimateBase x == y.priorUnreducedTaxCents))] ++
    [4,6,9,12].map fun m => clause payable False
      (match due x m with
       | some day => .date day
       | none => .missing "Open installment date.")

def forecast : Estimates := ⟨true,⟨2025,1,1⟩,[],315000,none⟩

theorem installment_limits :
    due forecast 6 = some ⟨2025,6,16⟩ ∧
    ((installments {forecast with aggregateLine7Cents := 49999}).map judge)[2]? = some .excepted ∧
    ((installments {forecast with aggregateLine7Cents := 50000}).map judge)[2]? =
      some (.enacted (.ratio 50000 4)) ∧
    eligible ⟨true,true,50,100,100⟩ ∧ !eligible ⟨true,true,49,100,100⟩ := by decide +kernel

end TaxLaw.PartnershipEvidence
