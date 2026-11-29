import TaxLaw.AdoptionReturn

namespace TaxLaw.PersonalCredit
open SourceReading TaxCode.Individual

-- Section 26(b)(2). Inputs in the excluded categories have no
-- influence on the regular-tax base. Restore §55(a) exactly once.
inductive OtherCharge where
  | beat59A | distribution72 | subsidy143m | coverdell530 | accumulated531 | holding541
  | recovery1351 | builtIn1374 | passive1375 | fund7518 | foreign871a881 | residual860Ee
  | branch884 | deferred453 | medical220 | advantage138 | health106_223_408
  | fractional170o | hsa223 | deferred409A | homebuyer36 | compensation457A | able529A | advance24
  deriving DecidableEq
structure Charges where
  chapterOneOtherThanExcluded : Nat
  additional55a : Nat
  credit27 : Nat
  tentative55b1 : Nat
  other : List (OtherCharge × Nat)
def ceiling (q : Charges) := q.chapterOneOtherThanExcluded + q.additional55a - q.credit27
def limit : Article "US:26" := ⟨direct (fun _ : Charges => true) fun q => (ceiling q,q.tentative55b1)⟩
theorem no_extra_room (q : Charges) (others : List (OtherCharge × Nat)) :
    ceiling {q with other := others} = ceiling q := rfl

-- Schedule R. Disability finding and countable (including untaxed)
-- benefits are not inferred from a diagnostic label.
structure ClaimantR where
  age65 : Bool
  retiredPermanentlyTotallyDisabledWithProof : Bool
  taxableDisabilityIncome : Nat
def qualifiesR (p : ClaimantR) := p.age65 || p.retiredPermanentlyTotallyDisabledWithProof
def limitR (p : ClaimantR) :=
  if p.age65 then 5000 else if qualifiesR p then p.taxableDisabilityIncome else 0

structure ScheduleR where
  first : ClaimantR
  spouse : ClaimantR
  status : Filing
  separateApartAllYear : Bool
  nonresidentAlien : Bool
  benefitsNetOf104a4 : Nat
  agi : Int
  availableTax : Nat

def amountR (x : ScheduleR) :=
  if x.nonresidentAlien || (x.status == .mfs && !x.separateApartAllYear) then 0 else
  let joint := x.status == .mfj
  let both := joint && qualifiesR x.first && qualifiesR x.spouse
  let limitAmount := if both then 7500 else if x.status == .mfs then 3750 else 5000
  let amount := min limitAmount (limitR x.first + if joint then limitR x.spouse else 0)
  let threshold := if joint then 10000 else if x.status == .mfs then 5000 else 7500
  let twiceBase := 2*(amount-x.benefitsNetOf104a4)-(x.agi.toNat-threshold)
  min x.availableTax ((15*twiceBase+100)/200)
def elderly : Article "US:22" := ⟨direct (fun _ => true) amountR⟩

theorem cannot_exceed_room (x : ScheduleR) : amountR x ≤ x.availableTax := by
  unfold amountR; split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

structure Certificate where
  qualifiedProgramNoticeVolumeAndResidenceMet : Bool
  rateBps : Nat
  shareInHomeBps : Nat
  interestOnRemainingCertifiedAmount : Nat

def permitted (x : Certificate) :=
  x.qualifiedProgramNoticeVolumeAndResidenceMet && 1000 ≤ x.rateBps && x.rateBps ≤ 5000 &&
    x.shareInHomeBps > 0 && x.shareInHomeBps ≤ 10000
def certifiedInterest (x : Certificate) :=
  let gross := x.rateBps*x.interestOnRemainingCertifiedAmount
  let net := if x.rateBps > 2000 then min gross (2000*x.shareInHomeBps) else gross
  (net+5000)/10000

structure MortgageCredit where
  mcc : Option Certificate
  limitAfterOtherThan23And25D : Nat
  from2022 : Nat
  from2023 : Nat
  from2024 : Nat
structure MortgageUsed where
  creditBeforeTaxLimit : Nat
  uses : Nat
  expires : Nat
  remaining2023To25 : List Nat

-- §25(e): use CURRENT credit first, then old credits in order.
-- §163(g): reduce the otherwise deductible interest by the
-- current credit without regard to this tax limit.
def useMCC (x : MortgageCredit) : MortgageUsed :=
  let amount := (x.mcc.filter permitted |>.map certifiedInterest).getD 0
  let prior := [x.from2022,x.from2023,x.from2024]
  let room := x.limitAfterOtherThan23And25D
  let left := unspent (room-amount) prior
  ⟨amount,min room (amount+prior.sum),left.headD 0,left.tail ++ [amount-room]⟩

def mortgage : Article "US:25" := ⟨direct (fun _ => true) useMCC⟩

theorem above_twenty :
    certifiedInterest ⟨true,2000,10000,20000⟩ = 4000 ∧
    certifiedInterest ⟨true,2001,10000,20000⟩ = 2000 := by decide +kernel

-- P.L. 119-21 §70411(c)(1). Not a 2025 credit.
def scholarshipsEffective (close : Nat) : Bool := close > 20261231
def schoolGifts : Article "US:25F" :=
  ⟨direct (fun endDate : Nat => !scholarshipsEffective endDate) (fun _ => (0:Nat))⟩
theorem school_gift_not_yet (close : Nat) (in2025 : close ≤ 20251231) :
    scholarshipsEffective close = false := by simp [scholarshipsEffective]; omega

end TaxLaw.PersonalCredit
