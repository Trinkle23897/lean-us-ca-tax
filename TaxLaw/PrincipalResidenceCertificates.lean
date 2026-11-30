import TaxLaw.LenderReports
import TaxLaw.CertifiedPurchase
import TaxLaw.PersonalLimitAccount

namespace TaxLaw.BusinessCreditsLaw
open Lean
open FinancingLaw (Borrower CertificatePlan CappedProgram Allocated Duties Reissued)
open PersonalCredit (Certificate MortgageCredit MortgageUsed)

inductive CertifiedPurpose where
  | purchase | improvement | rehabilitation | other
  deriving Repr, ToJson, FromJson, DecidableEq

/-- One original certificate, or a full year on its replacement. Amount
    and rate belong to the original issuance program. The interest is
    the taxpayer's share in the covered period on the original loan, or
    its hypothetical scheduled interest after a replacement. -/
structure QualifiedMortgageIssue where
  plan : CertificatePlan
  volume : CappedProgram
  mix : Allocated
  borrower : Borrower
  purpose : CertifiedPurpose
  manufacturedHome? : Option (Nat × Nat × Bool) := none
  lender : Duties
  issued : California.Date
  revoked? : Option California.Date := none
  changedResidence? : Option California.Date := none
  totalPrincipal : Nat
  certified : Nat
  rateBps : Nat
  shareInHomeBps : Nat
  shareOfInterest : Nat
  /-- Other private financing under §143 and admissibility of any
      certification under §25(e)(2) are resolved before this input. -/
  ledgerAnd143FindingsVerified : Bool
  replacement : Option Reissued := none
  /-- Required when §25(f) supplies no automatic remedy. -/
  volumeTreatment : Option Bool := none
  deriving Repr, ToJson, FromJson

def coverageEnd (x : QualifiedMortgageIssue) :=
  let days := x.revoked?.toList++x.changedResidence?.toList
  (days.map (·.stamp)).foldl min 20251231

def mortgageFactsReady (x : QualifiedMortgageIssue) :=
  x.ledgerAnd143FindingsVerified && x.totalPrincipal > 0 && x.certified > 0 &&
    x.shareInHomeBps > 0 && x.shareInHomeBps ≤ 10000 &&
    x.issued.valid && x.borrower.electionYear ≤ x.issued.year &&
    x.revoked?.all (fun d => d.valid && d.stamp ≥ x.issued.stamp) &&
    x.changedResidence?.all (fun d => d.valid && d.stamp ≥ x.issued.stamp) &&
    x.mix.weightedTotal == FinancingLaw.weightedCertificates x.volume &&
    x.volume.certifiedAmountsAndRatesBps.contains (x.certified,x.rateBps)

def certainVolume (x : QualifiedMortgageIssue) :=
  match FinancingLaw.relief25 x.volume with
  | .noAutomaticCure => x.volumeTreatment
  | _ => some true

def originalInterest (x : QualifiedMortgageIssue) :=
  (min x.certified x.totalPrincipal*x.shareOfInterest+x.totalPrincipal/2)/x.totalPrincipal

def originalMCC (x : QualifiedMortgageIssue) : Option Certificate := do
  guard (mortgageFactsReady x)
  let within ← certainVolume x
  let accepted := within && FinancingLaw.announcedPlan x.plan && FinancingLaw.programShares x.mix &&
    x.purpose != .other && FinancingLaw.usable x.borrower && x.borrower.incurredYear ≤ 2025 &&
    x.issued.stamp ≤ 20251231 && coverageEnd x ≥ 20250101 &&
    x.manufacturedHome?.all FinancingLaw.manufactured
  return ⟨accepted,x.rateBps,x.shareInHomeBps,originalInterest x⟩

def mortgageAward (x : QualifiedMortgageIssue) : Option Nat := do
  let c ← originalMCC x
  if !PersonalCredit.permitted c then return 0
  match x.replacement with
  | none => return PersonalCredit.certifiedInterest c
  | some p =>
    guard (p.oldOutstanding ≤ x.certified && p.newCertified > 0 &&
      p.counterfactualScheduledOld.rateBps == c.rateBps &&
      p.counterfactualScheduledOld.shareInHomeBps == c.shareInHomeBps &&
      p.counterfactualScheduledOld.interestOnRemainingCertifiedAmount == c.interestOnRemainingCertifiedAmount &&
      p.actualDuringYear.shareInHomeBps == c.shareInHomeBps)
    FinancingLaw.issueAgain p

structure EarlierMortgage where
  from2022 : Nat := 0
  from2023 : Nat := 0
  from2024 : Nat := 0
  deriving Repr, ToJson, FromJson

/-- Form 8396 lines 3, 9 and 14–17. Compute the annual amount before
    applying the §26 limit, including any replacement ceiling. -/
def applyMortgageRoom (current : Nat) (earlier : EarlierMortgage) (limit : Nat) : MortgageUsed :=
  let amount := min current limit
  let old := PersonalCredit.useMCC ⟨none,limit-amount,earlier.from2022,earlier.from2023,earlier.from2024⟩
  ⟨current,amount+old.uses,old.expires,old.remaining2023To25.take 2 ++ [current-amount]⟩

theorem annual_mortgage_balance (c limit : Nat) (old : EarlierMortgage) :
    let m := applyMortgageRoom c old limit
    m.uses ≤ limit ∧
    m.uses+m.expires+m.remaining2023To25.sum = c+old.from2022+old.from2023+old.from2024 := by
  simp [applyMortgageRoom,PersonalCredit.useMCC,PersonalCredit.unspent]
  omega

theorem original_room_agrees (x : MortgageCredit) :
    applyMortgageRoom (FinancingLaw.currentCredit x) ⟨x.from2022,x.from2023,x.from2024⟩
      x.limitAfterOtherThan23And25D = PersonalCredit.useMCC x := by
  apply Eq.symm
  apply Option.some.inj
  apply (FinancingLaw.spend_before_carry x _).mpr
  simp [FinancingLaw.oldestFirst,applyMortgageRoom,PersonalCredit.useMCC,PersonalCredit.unspent]
  omega

def residenceMCC (rate : Nat) : QualifiedMortgageIssue :=
  let v : CappedProgram := ⟨500000,[(100000,rate)],true,false,false,2025,none⟩
  let n := FinancingLaw.weightedCertificates v
  {plan := ⟨true,true,true,true,true,false,false,90⟩,volume := v,mix := ⟨n,n,n,0,false⟩,
   borrower := ⟨true,true,false,2020,2022,true,false⟩,purpose := .purchase,
   lender := ⟨true,true,true,true,false,false⟩,issued := ⟨2022,2,15⟩,totalPrincipal := 125000,
   certified := 100000,rateBps := rate,shareInHomeBps := 10000,shareOfInterest := 7500,
   ledgerAnd143FindingsVerified := true}

def reissuedAfterPurchase : QualifiedMortgageIssue :=
  let q := residenceMCC 2000
  let m := {FinancingLaw.refinanced 1900 with oldOutstanding := 95000,newCertified := 95000}
  {q with replacement := some m}

theorem mcc_ratio_and_reissue :
    originalInterest (residenceMCC 2000) = 6000 ∧
    mortgageAward reissuedAfterPurchase = some 1200 ∧
    mortgageAward {residenceMCC 2000 with shareOfInterest := 25000} = some 4000 ∧
    mortgageAward {residenceMCC 2001 with shareOfInterest := 25000,shareInHomeBps := 4000} = some 800 ∧
    mortgageAward {residenceMCC 2000 with changedResidence? := some ⟨2024,12,31⟩} = some 0 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
