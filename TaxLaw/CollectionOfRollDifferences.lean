import TaxLaw.CompanyBusinessTests
import TaxLaw.SupplementalDefault
import TaxLaw.EnrollmentAndSmallBills

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)

def supplementalBillContent (x : Date × Bool × Nat) : List Finding :=
  let ok := x.1.valid
  let rule := instructionIf ok
  let special := ok && x.2.1
  [rule "Collector mails or transmits electronically. Give information on the bill or accompanying statement.",
   rule "Include assessment data under section 75.40.",
   centsIf ok x.2.2,
   dateIf ok x.1,
   rule "Give actual delinquency dates and penalties.",
   rule "State Article XIII A authority.",
   rule "Identify rates or taxes by revenue district and agency.",
   rule "Give all review and filing information.",
   rule "Explain informal review by assessor on disagreement.",
   instructionIf (ok && !special) "Explain right and filing period for next-year reduction if agreement fails.",
   dateIf special (plusDays 60 x.1) ++ instructionIf special "Give section 1605(c) appeal deadline for mailing or transmission outside regular period.",
   rule "Give equalization or appeals clerk address for forms."]

structure SupplementalCollection where
  installment : RealEstateLaw.Installment
  lateAmendedOrCorrectedSent : Option Date
  deriving Repr, ToJson, FromJson

def withinCorrectionDays (q : SupplementalCollection) :=
  q.lateAmendedOrCorrectedSent.any fun d =>
    d.valid && d.stamp <= q.installment.paidOn.stamp &&
      q.installment.paidOn.stamp <= (plusDays 30 d).stamp

def penaltyAfterCorrection (q : SupplementalCollection) : Option Nat :=
  (RealEstateLaw.billTimes q.installment).map
    (fun b => if withinCorrectionDays q then 0 else b.penaltyCents)

def billDelinquency (q : SupplementalCollection) : List Finding :=
  let x := q.installment
  let times := RealEstateLaw.billTimes x
  let ok := times.isSome && q.lateAmendedOrCorrectedSent.all Date.valid
  let z := times.getD ⟨x.billMailed,x.billMailed,x.billMailed,1020,0,0⟩
  let summer := 7 ≤ x.billMailed.month && x.billMailed.month ≤ 10
  [dateIf ok z.due ++ reviewIf (!ok) "Verify dates, installment, county closures and time of payment.",
   dateIf (ok && summer) z.nominal ++ countIf (ok && summer) 1020,
   dateIf (ok && !summer) z.nominal ++ countIf (ok && !summer) 1020,
   centsIf ok ((penaltyAfterCorrection q).getD 0),
   centsIf (ok && x.second) z.maximumCostCents,
   dateIf ok z.openThrough ++ countIf ok z.minute ++ instructionIf ok "Skip weekends, holidays and early county closures by ordinance or resolution. Shift to later of 5 p.m. or business close.",
   instructionIf (ok && x.collectorAddressFailureProved) "Cancel penalty for proved address failure causing delinquency." ++ instructionIf (ok && x.localCancellationDulyGranted) "Apply authorized local waiver. Post-lien secured failure-to-notify procedure requires recommendation, resolution, proof and payment of taxes by applicable June 30.",
   instructionIf (ok && withinCorrectionDays q) "Cancel penalty after payment within grace period of late, amended or corrected transmission.",
   dateIf ok (plusDays 30 x.billMailed) ++ instructionIf ok "At least thirty penalty-free days to pay."]

def beforeBillLien (q : Supp.Lien × Bool) : List Finding :=
  let x := q.1
  let z := Supp.unsecured x
  let ok := x.initial.valid && x.subsequentBeforeBill.all (fun d => d.valid && x.initial.stamp <= d.stamp)
  let land := ok && !x.noRealPropertyLien
  let change := land && x.subsequentBeforeBill.isSome
  [dateIf land x.initial ++ centsIf (land && !change) x.initialAmount ++ reviewIf (!ok) "Check initial and intervening transfer dates.",
   centsIf (ok && x.noRealPropertyLien) z.unsecuredCents ++ instructionIf (ok && x.noRealPropertyLien && q.2) "May collect as unsecured." ++ instructionIf (ok && z.transferDefaultToUnsecured) "Transfer unpaid tax, penalties and costs at default after second delinquency.",
   instructionIf change "Release original lien. Former taxpayer owes unsecured share." ++
     centsIf change z.unsecuredCents ++
     instructionIf change (if z.securedBalance < 0 then "Remaining net credit." else "Net amount on new lien.") ++
     centsIf change z.securedBalance.natAbs ++ optionalDate (if change then z.lienFrom else none),
   dateIf (change && x.countyNextMonth) z.personalFrom]

def inexpensiveSupplement (q : RealEstateLaw.SmallBill) : List Finding :=
  let authority := Supp.lowCost q.ordinanceForBills q.ordinanceForAssessment q.taxCents q.costToAssessAndCollectCents
  [centsIf (authority.isSome && q.ordinanceForBills) q.taxCents ++
     instructionIf (authority.isSome && q.ordinanceForBills) "Ordinance permits bill cancellation.",
   centsIf (authority.isSome && !q.ordinanceForBills) q.taxCents ++
     instructionIf (authority.isSome && !q.ordinanceForBills) "Assessment cancellation by assessor.",
   instructionIf true "Ordinary section 2192 lien-date taxes apply unless independently exempt."]

def changedSuppBill (day : Nat) : SupplementalCollection :=
  ⟨RealEstateLaw.firstSaturday 1090, some ⟨2025,5,day⟩⟩

theorem repaired_bill_receives_new_thirty_days :
    penaltyAfterCorrection (changedSuppBill 3) = some 1750 ∧
    penaltyAfterCorrection (changedSuppBill 4) = some 0 := by decide +kernel

def sellSupplement (afterMonth : Bool) : Supp.Lien :=
  ⟨false,⟨2025,9,2⟩,some ⟨2025,9,20⟩,afterMonth,170000,9382,-30000,false⟩

theorem allocation_to_former_moves_to_unsecured :
    (Supp.unsecured (sellSupplement true)).securedBalance = 140000 ∧
    (Supp.unsecured (sellSupplement false)).securedBalance = 130618 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
