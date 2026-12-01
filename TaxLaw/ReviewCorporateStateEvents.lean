import TaxLaw.ReviewEvidence
import TaxLaw.NatureOfConversion
import TaxLaw.FederalCutoff
import TaxLaw.CorporateSituations
import TaxLaw.TemporaryMunicipalContributions

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open ReplacementLaw (Program voluntary)

-- Both letters of IRC section 1033 are incorporated by RTC 24949.5(c)-(d).
-- The change of lettering did not remove the hazard mitigation rule.
inductive ConversionSubject where
  | mitigation | relocation | crossReferences
  deriving DecidableEq, Repr

def subjectsFor (vintage : Date) : ConversionSubject × ConversionSubject :=
  if vintage.stamp < 20141219 then (.relocation,.mitigation)
  else (.mitigation,.crossReferences)

theorem renumbering_preserves_mitigation (v : Date) :
    (subjectsFor v).1 = .mitigation ∨ (subjectsFor v).2 = .mitigation := by
  unfold subjectsFor
  split <;> simp

structure GovernmentPurchase where
  taxYearBegins : Date
  program : Program
  -- Difference carried from the old transaction, property or item into
  -- liability for this period, before application of the 2014 repeal.
  laterLiabilityDifferenceCents : Option Int
  deriving Repr, ToJson, FromJson

def governmentVintage (x : GovernmentPurchase) : Option Date := do
  guard (x.taxYearBegins.valid && x.taxYearBegins.year >= 2010)
  California.Construction.specifiedDate x.taxYearBegins.year

def specialGovernmentConversion (x : GovernmentPurchase) : Option Bool := do
  let vintage ← governmentVintage x
  match x.program with
  | .hazard .. => voluntary false x.program
  | .microwave .. =>
    let qualifying ← voluntary false x.program
    if !qualifying || (subjectsFor vintage).1 == .relocation then return qualifying
    let change ← x.laterLiabilityDifferenceCents
    return change != 0
  | _ => return false

def deemedCaliforniaEvent (x : GovernmentPurchase) : List (Norm Effect) :=
  let vintage := governmentVintage x
  let current := vintage.any (fun v => (subjectsFor v).1 == .mitigation)
  let result := specialGovernmentConversion x
  let hazard := match x.program with | .hazard .. => true | _ => false
  let historical := match x.program with | .microwave .. => true | _ => false
  [clause vintage.isSome False (.date (vintage.getD x.taxYearBegins)),
   clause (vintage.isSome && hazard) False
     (.reference (if current then "US:1033/j" else "former IRC 1033(k), 2009 vintage")),
   clause (vintage.isSome && historical) False
     (.reference "former IRC 1033(j), PL 104-7 section 3(b) and PL 113-295 section 221(b)"),
   clause result.isNone False (.missing "Valid dates, pre-2010 state adoption where relevant, or continuing effect on later liability for a historical FCC sale."),
   clause result.isSome False (.finding "Deemed involuntary under RTC 24949.5(c)-(d)" (result == some true)),
   clause (result == some true) False (.reference "CA:24943"),
   clause (result == some true) False (.reference "CA:24944"),
   clause (result == some true) False (.duty "Separately test replacement, election, gain and assessment rules in RTC 24943 through 24946.")]

def statePurchase (government : ReplacementLaw.Government) : GovernmentPurchase :=
  ⟨⟨2025,1,1⟩,.hazard government true,none⟩

def deemedTransfer : Rule := rule deemedCaliforniaEvent (statePurchase .state)

theorem specified_dates_and_saved_sales :
    specialGovernmentConversion (statePurchase .state) = some true ∧
    specialGovernmentConversion (statePurchase .other) = some false ∧
    specialGovernmentConversion ⟨⟨2014,1,1⟩,.hazard .tribal true,none⟩ = some true ∧
    specialGovernmentConversion ⟨⟨2025,1,1⟩,.microwave ⟨1999,12,31⟩ true,some 5⟩ = some true ∧
    specialGovernmentConversion ⟨⟨2025,1,1⟩,.microwave ⟨1999,12,31⟩ true,none⟩ = none ∧
    specialGovernmentConversion ⟨⟨2025,1,1⟩,.microwave ⟨2000,1,1⟩ true,some 5⟩ = some false :=
  by decide +kernel

inductive FinanceClosing where
  | cessation (facts : EnterpriseLaw.MeasureCase)
  | dissolutionOrWithdrawal (facts : EnterpriseLaw.Withdrawal)
  deriving Repr, ToJson, FromJson

def financeAmount : FinanceClosing → Option (Option Nat)
  | .cessation x =>
    if x.calendar.endsHere then (EnterpriseLaw.annualDecision .financing false x).map
      (fun charge => charge.map (·.regularIncludingMinimum))
    else some none
  | .dissolutionOrWithdrawal x => EnterpriseLaw.onDeparture .financing x

def financeTerms (x : FinanceClosing) : List (Norm Effect) :=
  let anAnnual := match x with | .cessation _ => true | _ => false
  let v := financeAmount x
  let due := v.join
  [clause v.isNone False (.missing "Period, closing dates and applicable historical rate."),
   clause v.isSome False (.finding "Financial company subject to closing measure." due.isSome),
   clause due.isSome False (.reference (if anAnnual then "CA:23183.1" else "CA:23183.2")),
   clause due.isSome False (.reference "CA:23183"),
   clause due.isSome False (.units (if anAnnual then "annual franchise tax dollars" else "withdrawal measure dollars") (due.getD 0)),
   clause (due.isSome && !anAnnual) False (.reference "CA:23153")]

def closingFinance : Rule :=
  rule financeTerms (.cessation (EnterpriseLaw.measureAt .financing 2025 false))

theorem financial_dissolution_uses_income_once :
    financeAmount (.cessation (EnterpriseLaw.measureAt .financing 2025 false)) = some (some 800) ∧
    financeAmount (.dissolutionOrWithdrawal (EnterpriseLaw.closed .financing true)) = some (some 0) ∧
    financeAmount (.dissolutionOrWithdrawal (EnterpriseLaw.closed .financing false)) = some (some 4336) :=
  by decide +kernel

open CorporateEarningsLaw (MunicipalContribution contributionForCityOrCounty municipalDirectCheck)

def scheduledCountyTotal := (Allot.allocations.map Prod.snd).sum

def statewideAccount (x : MunicipalContribution) : List (Norm Effect) :=
  let active := Allot.temporary x.vehicle.sales.fiscalStart
  let county := active && (!x.vehicle.thisCity || x.consolidated)
  let single := Allot.allocations.lookup x.county
  let localDue := contributionForCityOrCounty x
  let (num,den) := localDue.getD (0,1)
  [clause active False (.units "stated county aggregate dollars" 350000000),
   clause active False (.units "sum of 58 county entries, dollars" scheduledCountyTotal),
   clause (active && scheduledCountyTotal != 350000000) False
     (.conflict "Section 97.71(a)(1) county amounts exceed (a)(2) by two dollars. The text supplies no balancing allocation."),
   clause (county && single.isSome) False (.units "county schedule dollars" (single.getD 0)),
   clause (active && localDue.isNone) False (.missing "County name or fee and revenue weights."),
   clause (active && localDue.isSome) False (.ratio num den),
   clause (active && CorporateEarningsLaw.timelyInLieuTransfer x) False (.units "city dollars paid instead" x.paidAmount)]

def distributionAudit : Rule := rule statewideAccount (municipalDirectCheck 1)

theorem uniform_total_cannot_match_counties (amounts : List Nat)
    (exactlyScheduled : amounts = Allot.allocations.map Prod.snd) :
    amounts.sum ≠ 350000000 := by
  rw [exactlyScheduled, Allot.discrepancy]
  decide
end TaxLaw.ReviewCorporate
