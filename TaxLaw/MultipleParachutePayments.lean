import TaxLaw.PaymentsUponControlChange
import TaxLaw.CompanyAnnualizedPeriods

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

structure ParachutePackage where
  change : Change280G
  firm : ChangedFirm
  payee : PayeeStatus
  compensation : BaseHistory
  awards : List ChangeAward
  -- One payee and event. Covers the entire affiliated group,
  -- the last five tax years, adjusted attribution, actual or
  -- potential change date, the right to payment after any vote,
  -- all contingent amounts, actuarial values and nonoverlapping
  -- proved service amounts. Apply Q/A-33 again after changes.
  periodAffiliationAndAllAwardFactsVerified : Bool
  deriving Repr, FromJson, ToJson
structure PricedParachute where
  award : ChangeAward
  presumed : Nat
  contingent : Bool
  ordinary : ContingentValue
  securities : Nat
  discount : Rat
  deriving Repr
def priceParachute (s : ParachutePackage) (x : ChangeAward) : Option PricedParachute := do
  let c := s.change
  guard (validAward c x)
  let n := if excessSubjectToTest c s.firm s.payee x then grossAward x-approvedAward c s.firm x else 0
  let eligible := n > 0 && realizedChange c && x.contract.preChange
  let presumed := if eligible then presumedAward c.day x.contract n else 0
  let connected := eligible && (materiallyConnected c.day x.contract || determinesVesting x)
  let contingent := connected || presumed > 0
  let violation := if x.violation.any violationEstablished then n else 0
  -- Report distinct securities and ordinary components
  -- separately if the presumption covers only part of the right.
  guard (violation == 0 || !contingent || connected || presumed == n)
  let pv ← if !contingent && violation == 0 then some (1:Rat)
            else discount280G x.terms c.day x.received (dueWithoutAcceleration x)
  let ordinary ← contingentValue c.day x n presumed pv connected
  return ⟨x,presumed,contingent,ordinary,violation,pv⟩

def useSecuritiesTreatment (alternate : Bool) (p : PricedParachute) :=
  p.securities > 0 && (!p.contingent || alternate)
def thresholdValue (alternate : Bool) (p : PricedParachute) : Rat :=
  if useSecuritiesTreatment alternate p then 0 else p.ordinary.present
def qualifyingPayment (alternate passes : Bool) (p : PricedParachute) : ContingentValue :=
  if useSecuritiesTreatment alternate p then ⟨p.securities,p.securities*p.discount,0,0⟩
  else if passes then p.ordinary else ⟨0,0,p.ordinary.futureExcluded,0⟩
structure AllocatedParachute where
  payment : PricedParachute
  asSecuritiesViolation : Bool
  qualified : ContingentValue
  assignedBase : Rat
  excess : Rat
  deriving Repr
def allocateBase280G (alternate passes : Bool) (base pool : Rat) (x : PricedParachute) :=
  let q := qualifyingPayment alternate passes x
  let assigned := if pool == 0 then 0 else base*q.present/pool
  let excess := max 0 (q.nominal-max assigned (q.eligiblePast:Rat))
  AllocatedParachute.mk x (useSecuritiesTreatment alternate x) q assigned excess

structure ParachuteAccount where
  base : Rat
  contingentPresent : Rat
  cliffReached : Bool
  aggregatePresent : Rat
  rows : List AllocatedParachute
  deriving Repr
def costParachute (base : Rat) (ps : List PricedParachute) (alternate : Bool) : ParachuteAccount :=
  let subject := (ps.map (thresholdValue alternate)).sum
  let qualifies := subject > 0 && subject ≥ 3*base
  let pool := (ps.map (fun p => (qualifyingPayment alternate qualifies p).present)).sum
  ⟨base,subject,qualifies,pool,ps.map (allocateBase280G alternate qualifies base pool)⟩
def totalExcess280G (a : ParachuteAccount) := (a.rows.map (·.excess)).sum
def maximumExcess280G (ordinary violation : ParachuteAccount) :=
  if totalExcess280G violation > totalExcess280G ordinary then violation else ordinary
theorem equal_excess_prefers_contingent (o v : ParachuteAccount) (h : totalExcess280G o = totalExcess280G v) :
    maximumExcess280G o v = o := by simp [maximumExcess280G,h]
def parachuteAccount (s : ParachutePackage) : Option ParachuteAccount := do
  let ids := s.awards.map (·.id)
  guard (s.periodAffiliationAndAllAwardFactsVerified && validChange280G s.change && validChangedFirm s.firm &&
    s.payee.sharesByValueIncluding318.valid && ids.length == ids.eraseDups.length)
  let base ← annualBase280G s.change.day s.compensation
  let ps ← s.awards.mapM (priceParachute s)
  let ordinary := costParachute base ps false
  -- Compare both treatments for an overlapping violation under
  -- Q/A-37(d). Multiple overlapping agreements require review.
  let disputes := ps.filter (fun p => p.securities > 0 && p.contingent)
  if disputes.isEmpty then return ordinary
  guard (disputes.length == 1)
  return maximumExcess280G ordinary (costParachute base ps true)

def deductionDeniedIn (year : Nat) (a : ParachuteAccount) : Rat :=
  let rows := a.rows.filter (fun p => p.payment.award.received.year == year)
  (rows.map (·.excess)).sum
def exciseYear (p : AllocatedParachute) :=
  if p.payment.award.prepayExciseOnChange then 2025 else p.payment.award.received.year
def assessed4999Cents (p : AllocatedParachute) :=
  let factor := if p.payment.award.prepayExciseOnChange then p.payment.discount else 1
  Severance.extra (roundDollars (100*p.excess*factor))
def additionalWithholding (p : AllocatedParachute) :=
  if p.payment.award.asWages3401 then assessed4999Cents p else 0
def exciseOnCalendar (year : Nat) (a : ParachuteAccount) :=
  let rows := a.rows.filter (fun p => exciseYear p == year)
  ((rows.map assessed4999Cents).sum,(rows.map additionalWithholding).sum)
theorem wage_withholding_matches_excise (p : AllocatedParachute) :
    (p.payment.award.asWages3401 → additionalWithholding p = assessed4999Cents p) ∧
    (p.payment.award.asWages3401 = false → additionalWithholding p = 0) := by
  simp only [additionalWithholding]; cases p.payment.award.asWages3401 <;> simp
end TaxLaw.CorporateEarningsLaw
