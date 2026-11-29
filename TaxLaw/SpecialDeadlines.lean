import TaxLaw.SecurityRelease
namespace TaxLaw.ExciseReimbursement
open SourceReading Procedure Merchants Lean
inductive Anchor where
 | cigarette | liquor | due | next | second | rail
 deriving DecidableEq
structure RefundFacts where
 periodEndOrYearOfAssessment : Date
 due : Date
 latestQualifyingDeterminationFinal : Option Date
 overpaid : Date
 writtenClaimStatingGrounds : Option Date
 approval : Date
 waiverExpiry : Option Date
 creditCoveredByWaiver : Bool
 deriving Repr,ToJson,FromJson
def normal (p : Anchor) (s : RefundFacts) : Date :=
 let d := s.periodEndOrYearOfAssessment
 match p with
 | .cigarette => months (California.Statute.plusDays 25 d) 36
 | .liquor => months (following d 15) 36
 | .due => months s.due 36
 | .next => months (monthEndAfter d 1) 36
 | .second => months (monthEndAfter d 2) 36
 | .rail => ⟨d.year+4,12,10⟩
def ordinary (p : Anchor) (s : RefundFacts) :=
 let earlierTest := later (normal p s) (if p = .rail then none else
   s.latestQualifyingDeterminationFinal.map (months · 6))
 later earlierTest (some (months s.overpaid 6))
structure Stops where
 ordinaryEnd : Date
 claimWithin : Bool
 approvalNotBarredByRefundClock : Bool
 approvalNotBarredByCreditClock : Bool
 deriving DecidableEq,Repr,ToJson
def timeTest (p : Anchor) (waiverRefund waiverCredit : Bool) (s : RefundFacts) : Stops :=
 let d := ordinary p s
 let filed := s.writtenClaimStatingGrounds.any (fun a => a.stamp ≤ d.stamp && a.stamp ≤ s.approval.stamp)
 let onTime := filed || s.approval.stamp ≤ d.stamp
 let extended := waiverRefund && s.waiverExpiry.any (fun e =>
   s.writtenClaimStatingGrounds.any (fun a => a.stamp < e.stamp && a.stamp ≤ s.approval.stamp))
 ⟨d,filed,onTime || extended,onTime || (waiverCredit && s.creditCoveredByWaiver)⟩
theorem second_le_later (a b : Date) : b.stamp ≤ (later a (some b)).stamp := by
 by_cases h : b.stamp > a.stamp
 · simp only [later, ite_eq_left h, Nat.le_refl]
 · simp only [later, ite_eq_right h]; exact Nat.le_of_not_gt h
theorem six_month_floor (p : Anchor) (s : RefundFacts) :
 (ordinary p s).stamp ≥ (months s.overpaid 6).stamp := by
 exact second_le_later _ _
theorem preserves_both (p : Anchor) (r c : Bool) (s : RefundFacts)
 (h : (timeTest p r c s).claimWithin) :
 (timeTest p r c s).approvalNotBarredByRefundClock ∧ (timeTest p r c s).approvalNotBarredByCreditClock := by
 simp only [timeTest] at *
 simp only [h,Bool.true_or,and_self]
structure ThreeClocks where
 alcohol : Stops
 tobacco : Stops
 telephone : Stops
 deriving Repr,ToJson,DecidableEq
def filing (s : RefundFacts) : Except String ThreeClocks := do
 let d := s.periodEndOrYearOfAssessment
 if !d.valid || d != monthEndAfter d 0 || !s.due.valid || !s.overpaid.valid ||
    !s.approval.valid || s.approval.stamp < s.overpaid.stamp ||
    [s.latestQualifyingDeterminationFinal,s.waiverExpiry,s.writtenClaimStatingGrounds].any
      (fun m => m.any fun t => !t.valid) then
   throw "Verify dates and periods. Apply suspension, holiday rules and special refund grounds separately."
 return ⟨timeTest .liquor true true s,timeTest .cigarette true true s,timeTest .second false false s⟩
def claimDay (day : Nat) (recent : Bool) : RefundFacts :=
 ⟨⟨2022,8,31⟩,⟨2022,9,30⟩,none,if recent then ⟨2025,5,13⟩ else ⟨2022,9,8⟩,
  some ⟨2025,9,day⟩,⟨2025,12,19⟩,none,false⟩
def period_30362 : Article "CA:30362" :=
  ⟨onFacts (timeTest .cigarette true true)⟩
def period_32402 : Article "CA:32402" :=
  ⟨onFacts (timeTest .liquor true true)⟩
def period_38602 : Article "CA:38602" :=
  ⟨onFacts (timeTest .next true true)⟩
def period_40112 : Article "CA:40112" :=
  ⟨onFacts (timeTest .next true false)⟩
def period_45652 : Article "CA:45652" :=
  ⟨onFacts (timeTest .due true true)⟩
def period_46502 : Article "CA:46502" :=
  ⟨period_45652.rule⟩
def period_55222 : Article "CA:55222" :=
  ⟨period_45652.rule⟩
def period_60522 : Article "CA:60522" :=
  ⟨period_38602.rule⟩
def period_8128 : Article "CA:8128" :=
  ⟨period_38602.rule⟩
def period_9152 : Article "CA:9152" :=
  ⟨period_38602.rule⟩
def period_11553 : Article "CA:11553" :=
  ⟨onFacts (timeTest .rail false false)⟩
def period_41101 : Article "CA:41101" :=
  ⟨onFacts (timeTest .second false false)⟩
def period_43452 : Article "CA:43452" :=
  ⟨period_45652.rule⟩
def period_50140 : Article "CA:50140" :=
  ⟨onFacts (timeTest .due true false)⟩
def disability_32402_1 : Article "CA:32402.1" :=
  ⟨asRule (suspend "32402")⟩
def disability_41101_1 : Article "CA:41101.1" :=
  ⟨asRule (suspend "41101")⟩
def disability_46502_1 : Article "CA:46502.1" :=
  ⟨asRule (suspend "46502")⟩
def disability_50140_1 : Article "CA:50140.1" :=
  ⟨asRule (suspend "50140")⟩
def disability_55222_1 : Article "CA:55222.1" :=
  ⟨asRule (suspend "55222")⟩
def subsequent_32402_3 : Article "CA:32402.3" :=
  ⟨asRule (laterPaid ["32402"] ["32271","32291","32311"])⟩
def subsequent_40112_3 : Article "CA:40112.3" :=
  ⟨asRule (laterPaid ["40112","40113"] ["40071","40081"])⟩
def subsequent_41101_3 : Article "CA:41101.3" :=
  ⟨asRule (laterPaid ["41101","41102"] ["41070","41080"])⟩
def specificGrounds_30363 : Article "CA:30363" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (inWriting,grounds) := q
    inWriting && grounds)⟩
def specificGrounds_46503 : Article "CA:46503" :=
  ⟨specificGrounds_30363.rule⟩
def waived_30364 : Article "CA:30364" :=
  ⟨asRule lostDemands⟩
def waived_32403 : Article "CA:32403" :=
  ⟨waived_30364.rule⟩
def waived_50141 : Article "CA:50141" :=
  ⟨waived_30364.rule⟩
end TaxLaw.ExciseReimbursement
