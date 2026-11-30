import TaxLaw.FeeAccount
import TaxLaw.AdministrativeRefundAppeals
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive DishonoredMethod where
  | check | moneyOrder | creditCard | eft19011 | otherCommercialInstrument | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure UnhonoredTender where
  yearBegins : Date
  received : Date
  method : DishonoredMethod
  commerciallyAcceptableUnder6657 : Bool
  tenderedCents : Nat
  dulyPaid : Bool
  goodFaith : Bool
  reasonableCauseToBelievePaid : Bool
  deriving Repr, ToJson, FromJson
def unhonoredTaxPayment (x : UnhonoredTender) :=
  x.received.valid && (x.received.year ≥ 1993 || (x.yearBegins.valid && x.yearBegins.year ≥ 1990)) &&
    (x.method != .other && (x.method != .otherCommercialInstrument || x.commerciallyAcceptableUnder6657)) &&
    !x.dulyPaid && !(x.goodFaith && x.reasonableCauseToBelievePaid)
def returnedItemCents (x : UnhonoredTender) :=
  let later := decide (x.received.stamp > 20110101)
  let floor := if later then 2500 else 1500
  if !unhonoredTaxPayment x then 0
  else if x.tenderedCents < 50*floor then min floor x.tenderedCents
  else (x.tenderedCents+25)/50
def returnedTaxPaymentRows (src : String) (x : UnhonoredTender) : Plan Effect :=
  let charged := unhonoredTaxPayment x
  let v := x.received.valid
  ⟨src,[
    [clause charged False (.cents (returnedItemCents x)),
     clause charged False (.instruction "The tenderer pays the dishonor penalty in addition to other penalties upon notice and demand as a tax."),
     clause (!x.dulyPaid && x.goodFaith && x.reasonableCauseToBelievePaid) False
       (.instruction "Exclude a good-faith tender backed by reasonable cause to expect payment."),
     clause (!v || (x.received.year < 1993 && !x.yearBegins.valid)) False (.review "Check receipt and tax-year dates.")],
    directRow (x.method == .creditCard || x.method == .eft19011)
      "Include credit-card remittance and electronic funds transfer.",
    directRow (v && x.received.year < 1993) "Before 1993 require a taxable year beginning in 1990 or later.",
    directRow (v && x.received.year ≥ 1993) "Apply regardless of taxable year.",
    [clause (charged && x.received.stamp > 20110101) False
       (.instruction "Use 2% at $1,250 or above. Otherwise use the lesser of $25 and the instrument amount."),
     clause (charged && x.received.stamp ≤ 20110101) False
       (.instruction "Use the earlier $750 and $15 thresholds under the prior federal rule.")]]⟩
def bouncedDebit : UnhonoredTender :=
  ⟨⟨2025,1,1⟩,⟨2026,4,15⟩,.eft19011,true,125000,false,true,false⟩
theorem dishonor_thresholds :
    let q := bouncedDebit
    returnedItemCents q = 2500 ∧
    returnedItemCents {q with reasonableCauseToBelievePaid := true} = 0 ∧
    returnedItemCents {q with tenderedCents := 887} = 887 ∧
    returnedItemCents {q with tenderedCents := 85000,received := ⟨2011,1,1⟩} = 1700 ∧
    returnedItemCents {q with tenderedCents := 85000,received := ⟨2011,1,2⟩} = 2500 :=
    by decide +kernel

structure CostFeeDocket where
  events : EnforcementFee.Incidents
  -- If supplied for a filing demand, compute at least this calendar
  -- extension. A later legally established deadline still controls.
  closures : Option (List Date)
  -- Unique fee obligations, dated at first accrual or collection.
  historicalFeesCents : List (Date × Nat)
  deriving Repr, ToJson, FromJson
def feeDemand (q : CostFeeDocket) (d : EnforcementFee.Demand) : EnforcementFee.Demand :=
  match q.closures with
  | none => d
  | some c =>
    let last := withClosures (EnforcementFee.nominal d) (some c)
    {d with legalDeadline := last.map (fun day => Remedy.withConsent day d.legalDeadline)}
def recoveryFeeAmount (group : EnforcementFee.Class) (imposition : Date) :=
  if imposition.valid && EnforcementFee.fiscal imposition == 1992 then
    (EnforcementFee.group group).map EnforcementFee.printed
  else EnforcementFee.applicable group imposition
def stateCostTargets (x : CostFeeDocket) (filing practical : Bool) : Option Nat := do
  let s := x.events
  if s.exempt23701 then return 0
  if filing then
    let some given := s.demand | return 0
    guard (given.mailed.valid && given.imposition.valid && given.mailed.stamp ≤ given.imposition.stamp &&
      given.legalDeadline.all Date.valid)
    let d := feeDemand x given
    return ← EnforcementFee.cost (EnforcementFee.expired d) (recoveryFeeAmount s.kind d.imposition) true
  let some n := s.debt | return 0
  guard (n.mailed.valid && n.imposition.valid && n.mailed.stamp ≤ n.imposition.stamp)
  let trigger := if !EnforcementFee.warned n then some false else
    if practical then s.processing.bind EnforcementFee.authorized else some true
  EnforcementFee.cost trigger (recoveryFeeAmount s.kind n.imposition) false
def feeRecoveryRows (src : String) (q : CostFeeDocket) : Plan Effect :=
  let s := q.events
  let filing := stateCostTargets q true false
  let collect := stateCostTargets q false false
  let practical := stateCostTargets q false true
  let imposed := collect.any (· > 0) || filing.any (· > 0)
  let column := EnforcementFee.group s.kind
  let dates := [s.demand.map (·.imposition),s.debt.map (·.imposition)].filterMap id
  let mailed := [s.demand.map (·.mailed),s.debt.map (·.mailed)].filterMap id
  let amount (type : EnforcementFee.Column) (fee : Option Nat) :=
    [clause (column == some type && fee.any (· > 0)) False (Effect.cents (100 * fee.getD 0))]
  let d := s.demand.map (feeDemand q)
  let last := d.bind (·.legalDeadline)
  let covered := !s.exempt23701 && d.any EnforcementFee.demanded
  let hist := q.historicalFeesCents.filter (fun (day,_) => day.valid && day.stamp ≥ 19920915)
  ⟨src,[
    [clause (collect.any (· > 0)) False (.instruction "The statutory collection fee follows continued delinquency and the mailed warning of collection and a fee."),
     clause (collect.any (· > 0) && practical.isSome) False (.cents (100 * practical.getD 0)),
     clause (collect.isNone || practical.isNone) False (.review "Check the warning, classification, Budget Act and additional FTB collection processing criteria."),
     clause s.exempt23701 False (.instruction "Exempt §23701 organization.")],
    amount .a collect, amount .b collect,
    [clause covered False (.deadline ((d.map EnforcementFee.nominal).getD ⟨1992,9,15⟩)),
     clause (covered && last.isSome) False (.deadline (last.getD ⟨1992,9,15⟩)),
     clause (filing.any (· > 0)) False (.instruction "Assess filing enforcement costs after failure to file a required return within the 25-day demand period."),
     clause filing.isNone False (.review "Verify the demand, filing history, final deadline, classification and fiscal year.")],
    amount .a filing, amount .b filing,
    directRow (dates.any EnforcementFee.periodRequiresBudget)
      "From FY 1993–94 use actual costs in the Budget Act for the year of imposition.",
    directRow imposed "Exclude interest on these fees.",
    directRow imposed "Collect the obligations by any means available to collect a tax under this part.",
    directRow (mailed.any EnforcementFee.operativeMail) "Mailing within the operative period beginning September 15, 1992.",
    [clause (!hist.isEmpty) False (.cents (EnforcementFee.reimbursement hist)),
     clause (!hist.isEmpty) False (.instruction "Notify the Controller of fees collected or accrued through June 30, 1993. Transfer and appropriate the total to FTB for FY 1992–93 enforcement costs.")]]⟩
def filingFeeYear : CostFeeDocket := ⟨EnforcementFee.sample 2026 true,some [],[]⟩
theorem imposed_year_and_unverified_trigger :
    stateCostTargets filingFeeYear true false = some 122 ∧
    stateCostTargets filingFeeYear false true = some 292 ∧
    stateCostTargets {filingFeeYear with events := EnforcementFee.unestablished} false true = none ∧
    stateCostTargets {filingFeeYear with events := EnforcementFee.organization} true false = some 0 :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
