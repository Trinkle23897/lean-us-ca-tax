import TaxLaw.RefundResources
import TaxLaw.FamilyWorksheet

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw TaxCode.Individual
open FilingCredit (Worksheet)

/-- When supplied, recalculate the no-child test for the actual period.
    Foreign-duty days are disjoint from domestic coverage days, include
    only extended active duty, and use the relevant calls or orders. -/
structure AbodeFacts where
  taxDays : Nat
  domestic : Nat
  stationedAbroad : Nat
  indefiniteOrder : Bool
  orderDays : Nat
  yearEndAge : Nat
  deriving Repr, ToJson, FromJson

def extendedDuty (a : AbodeFacts) := a.indefiniteOrder || a.orderDays > 90
def residenceDays (a : AbodeFacts) := a.domestic + if extendedDuty a then a.stationedAbroad else 0
def principalHome (a : AbodeFacts) := decide (2*residenceDays a > a.taxDays)
def eligibleOwnAge (a : AbodeFacts) := 25 ≤ a.yearEndAge && a.yearEndAge < 65
def validAbode (a : AbodeFacts) :=
  0 < a.taxDays && a.taxDays ≤ 365 && a.domestic + a.stationedAbroad ≤ a.taxDays

structure IncomeCreditFiling where
  returnFacts : Worksheet
  filerAbode : Option AbodeFacts
  jointAbode : Option AbodeFacts
  refundForBenefits : Option BenefitRefund
  deriving Repr, ToJson, FromJson

def testedFamily (f : IncomeCreditFiling) : Worksheet :=
  match f.filerAbode with
  | none => f.returnFacts
  | some a =>
    let age := eligibleOwnAge a || f.jointAbode.any eligibleOwnAge
    let home := principalHome a && f.jointAbode.all principalHome
    {f.returnFacts with ageAndResidenceWithoutChild := (age,home)}
def familyRecordKnown (f : IncomeCreditFiling) :=
  let x := testedFamily f
  let valid := fun a => validAbode a && (x.period != .full || a.taxDays == 365)
  FilingCredit.coherent x && f.filerAbode.all valid && f.jointAbode.all valid &&
    (f.jointAbode.isSome == (f.filerAbode.isSome && x.spouse.isSome))
def postedEic (f : IncomeCreditFiling) : Option Int :=
  if familyRecordKnown f then some (FilingCredit.result32 (testedFamily f)) else none

theorem posted_eic_uses_published_table (f : IncomeCreditFiling)
    (k : familyRecordKnown f) (eligible : FilingCredit.clearFor32 (testedFamily f)) :
    let x := testedFamily f
    postedEic f = FilingCredit.worksheetA (FilingCredit.counted (FilingCredit.members x) (·.countsInFederalTable))
      (x.filing == .mfj) (FilingCredit.qualifyingIncome x FilingCredit.ExcludedPay.eic) x.agi := by
  dsimp only
  rw [FilingCredit.public_worksheet]
  simp [postedEic,k,FilingCredit.result32,eligible,FilingCredit.raw32]

def workingParent : IncomeCreditFiling :=
  ⟨FilingCredit.worksheetSample true,none,none,some (refundReview 1)⟩
def deployedWorker (days : Nat) : IncomeCreditFiling :=
  let x := {(FilingCredit.worksheetSample true) with filing := .single,members := []}
  ⟨x,some ⟨365,100,83,false,days,25⟩,none,none⟩

set_option maxRecDepth 100000 in
theorem domestic_service_threshold :
    postedEic (deployedWorker 90) = some 0 ∧ postedEic (deployedWorker 91) = some 649 ∧
    postedEic workingParent = some 3409 := by decide +kernel

def incomeCreditMainRows (f : IncomeCreditFiling) : CreditRows :=
  let x := testedFamily f
  let k := familyRecordKnown f
  let g := FilingCredit.gateway x
  let yes := k && FilingCredit.clearFor32 x
  let roles := FilingCredit.members x
  let n := FilingCredit.counted roles (·.countsInFederalTable)
  let p := D.eicParams n
  let start := if g.joint then p.thrJoint else p.thrSingle
  let earnings := FilingCredit.qualifyingIncome x FilingCredit.ExcludedPay.eic
  let amount := (FilingCredit.result32 x).toNat
  let noChild := g.qcBeforeIdentification == 0
  let apart := FilingCredit.separated g
  let pay := x.receipts
  let kids := x.members.map Prod.snd
  let text := fun (condition : Bool) (message : String) => [note (k && condition) message]
  -- Allowance, indexed percentages and individual eligibility.
  [[money k amount,requireReview (!k) "Verify tax period, timeliness, dependency, custody, residence, identification and net earnings."],
   [money yes amount],
   [money yes p.maxCredit.toNat],
   [money yes ((max x.agi earnings)-start).toNat,rateWhen yes p.pp.toNat],
   [countWhen k n],
   [rateWhen k p.cp.toNat,rateWhen k p.pp.toNat],
   [money k p.eia.toNat,money k p.thrSingle.toNat],
   [money (k && g.joint) p.thrJoint.toNat],
   text k "Individual eligibility before table count.",
   text (FilingCredit.basicEligible g) "Qualifying child or independent childless test.",
   [countWhen (k && !noChild) g.qcBeforeIdentification],
   text (noChild && FilingCredit.basicEligible g) "No qualifying child.",
   text (noChild && g.requiredPrincipalAbodeTest) "Principal US home more than half the tax year.",
   text (noChild && g.filerOrJointSpouseAgeTest) "Filer or joint spouse is 25 through 64.",
   [money (k && noChild && g.claimableDependent) 0],
   [money (k && g.taxpayerChildOfAnother) 0],
   [money (k && g.election911) 0],
   [clause (k && g.nraAnyPartOfYear) g.treatedResident6013gOrH (.dollars 0)],
   [money (k && !g.allFilerNumbersReported32) 0],
   text x.head.id.work "Timely qualifying filer SSN.",
   text (x.spouse.any (fun s => s.id.work)) "Timely qualifying joint spouse SSN.",
   -- Earnings before the published table lookup.
   [money k earnings.toNat],
   [money k ((pay.map (fun v => match v with | .taxableEmployee n s _ => n-s | _ => 0)).sum)],
   text k "Include net §1402(a) earnings after §164(f), including losses.",
   text k "Apply earned income adjustments.",
   text k "Disregard community allocations.",text k "Exclude pensions and annuities.",
   text k "Exclude §871(a) income.",text k "Exclude services while an inmate.",
   [money k ((pay.map (fun v => match v with | .taxableEmployee _ s _ => s | _ => 0)).sum)],
   [money (k && x.head.pay.combatFederalEIC) x.head.pay.combat112,
    money (k && x.spouse.any (fun s => s.pay.combatFederalEIC)) ((x.spouse.map (fun s => s.pay.combat112)).getD 0)],
   [countWhen k g.qcBeforeIdentification],
   [countWhen k (kids.filter (fun c => c.marriedAtYearEnd && !c.dependent152 && !c.wouldBeDependentButForRelease)).length],
   [countWhen k (kids.filter (·.cohabitationTestInUS)).length],
   [countWhen k n],
   [countWhen k (kids.filter (fun c => c.nameAgeIdentification32 == .approvedEICAlternative)).length],
   [note k "US abode includes qualifying foreign station on indefinite or longer-than-90-day active-duty orders."],
   -- Marriage, death and table lookup.
   [clause (k && g.married7703a && !g.joint) apart (.dollars 0)],
   text k "Apply special marital status rule.",
   text g.married7703a "Married under §7703(a).",
   text apart "Separated spouse eligible under §32(d).",
   text (g.married7703a && !g.joint) "Married filing separately.",
   [countWhen apart g.qcBeforeIdentification],
   text (apart && g.apart == .lastSixMonths) "Separate principal homes throughout last six months.",
   text (apart && g.apart == .qualifyingAgreementAndSeparateAtYearEnd) "Qualifying instrument and separate households at year end.",
   [money (k && g.period == .otherShort) 0,note (k && g.period == .closedOnDeath) "Death exception."],
   [money yes amount],
   [countWhen k 50],
   [money (yes && earnings > 0 && earnings < p.co g.joint) (D.eicTable n g.joint earnings).toNat],
   [money (yes && x.agi ≥ start && x.agi < p.co g.joint) (D.eicTable n g.joint x.agi).toNat],
   text k "Subsection (g) repealed.",text k "Subsection (h) repealed."]

end TaxLaw.BusinessCreditsLaw
