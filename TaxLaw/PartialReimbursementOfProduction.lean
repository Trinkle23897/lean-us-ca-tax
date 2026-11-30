import TaxLaw.PublicationOfFilmAllocations

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

/-- 2025 FTB 3541 Part IV and revised §23698.1(k). A 2026 transition
    election uses its verified edition; later years keep that election. -/
def applicableFilmRefund (x : LightAndCamera) : RefundEdition :=
  if x.certificateYear == 2025 || (x.certificateYear == 2026 && x.priorFormRefundTerms)
  then .form2025 else .statutes2026

def installmentsOnFilm (corp : Bool) (x : LightAndCamera) : Option Stream := do
  let n ← screenOwnership corp .fourth x
  let v ← x.election
  guard (x.certificateYear == v.certificateYear && n == v.shareAssignedOrDistributed &&
     x.alreadyUsed == 0 && x.owner != .unrelatedBuyer && voteOK v)
  guard (x.creditYear != x.certificateYear || x.taxLiability == v.firstYearNetLiability)
  return payments (applicableFilmRefund x) (n-v.firstYearNetLiability)

structure CurrentScreenPayment where
  usedAgainstTax : Nat
  netOfTax : Nat
  otherDue : Nat
  repaid : Nat
  futureScheduled : Nat
  limitedInYear : Nat
  deriving Repr, ToJson, DecidableEq

/-- Cent amounts. Limit the final installment to the remaining total,
    including the odd-cent case. Return cap denials for the separate
    §17039.4/§23036.4 election instead of reusing the same credit. -/
def payFilmingInstallment (corp : Bool) (x : LightAndCamera) : Option CurrentScreenPayment := do
  let s ← installmentsOnFilm corp x
  guard (x.certificateYear ≤ x.creditYear && x.creditYear < x.certificateYear+s.years)
  let elapsed := x.creditYear-x.certificateYear
  let unposted := s.aggregateCents-s.annualCents*elapsed
  let due := min unposted s.annualCents
  let net := x.taxLiability*100
  let scheduled := (if elapsed == 0 then net else 0)+due
  let allowed := min scheduled x.annualBusinessCreditRoomCents
  let tax := min net allowed
  let remaining := allowed-tax
  let debts := min x.arrearsCents remaining
  return ⟨tax,remaining,debts,remaining-debts,unposted-due,scheduled-allowed⟩

def limitedRefundRows (corp : Bool) (x : LightAndCamera) : List Finding :=
  let chosen := x.election.isSome
  let status := installmentsOnFilm corp x
  let s := status.getD (payments .form2025 0)
  let allowed := status.isSome
  let r := payFilmingInstallment corp x
  let v := r.getD ⟨0,0,0,0,0,0⟩
  let initial := r.isSome && x.creditYear == x.certificateYear
  let later := r.isSome && !initial
  let own := screenOwnership corp .fourth x
  let dollars := fun (b : Bool) => optionalAmount (own.filter fun _ => b)
  [instructionIf allowed "One irrevocable election for annual refunds." ++
     reviewIf (chosen && !allowed) "Confirm edition, timely original return, first-year tax, unused piece and conflicting elections.",
   instructionIf allowed (if s.years == 5 then "FTB 3541 for 2025." else "SB 186 refund terms."),
   centsIf allowed s.annualCents,
   dollars (x.owner == .sole),dollars (x.owner == .ownerShare),dollars (x.owner == .affiliatedBuyer),
   countIf allowed x.certificateYear ++ countIf allowed s.years,
   centsIf allowed s.aggregateCents ++ centsIf allowed s.forfeitedCents,
   centsIf r.isSome v.limitedInYear ++ reviewIf (r.isSome && v.limitedInYear > 0) "Reconcile denied amounts under the joint business credit limit.",
   centsIf initial v.usedAgainstTax,centsIf initial v.netOfTax,
   centsIf later v.usedAgainstTax ++ centsIf later v.netOfTax,
   centsIf (later && x.taxLiability*100>s.annualCents) v.usedAgainstTax,
   centsIf initial v.futureScheduled,centsIf later v.futureScheduled,
   amountIf (allowed && x.creditYear ≥ x.certificateYear+s.years) 0,
   centsIf r.isSome v.otherDue ++ centsIf r.isSome v.repaid,
   countIf allowed x.certificateYear ++ instructionIf chosen "Original timely certificate-year election is irrevocable.",
   instructionIf (x.owner == .unrelatedBuyer) "Purchased credits ineligible for election."]

def reimbursePicture (year : Nat) : LightAndCamera :=
  let q := ordinaryFilmProject .fourth
  let v : RefundVote := ⟨2800000,450000,year,some year,false,true⟩
  {q with
    certificateYear := year, creditYear := year, certificateDate := ⟨year,12,1⟩,election := some v,
    grantRound := {q.grantRound with fiscalYear := year},priorFormRefundTerms := year == 2025}

theorem refund_schedule_tied_to_certificate :
    (payFilmingInstallment true (reimbursePicture 2025)).map (·.repaid) = some 42300000 ∧
    (payFilmingInstallment true (reimbursePicture 2027)).map (·.repaid) = some 111625000 ∧
    (payFilmingInstallment false {(reimbursePicture 2025) with creditYear := 2029}).map (·.futureScheduled) = some 0 ∧
    payFilmingInstallment false {(reimbursePicture 2027) with creditYear := 2029} = none := by decide +kernel

theorem no_competing_use_after_film_election :
    filmUseAfterSales false .fourth (reimbursePicture 2025) = none ∧
    installmentsOnFilm true {(reimbursePicture 2027) with owner := .unrelatedBuyer} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
