import TaxLaw.PaidAssets
import TaxLaw.CollectionDamages
import TaxLaw.AgencyCosts
namespace TaxLaw.SharedRemedies
open SourceReading Procedure Merchants Lean
def hearings (tobacco : Bool) := if tobacco then 2 else 1
def goals (receivablesExcepted : Bool) (e : TraderRights.Evaluation) : Bool :=
 TraderRights.barred e || (e==.accountsReceivableGoal && !receivablesExcepted)
theorem special_quota : goals true .accountsReceivableGoal=false ∧
 goals false .accountsReceivableGoal=true := by decide
theorem no_revenue_grading (b : Bool) : goals b .individualByRevenue=true := by simp [goals,TraderRights.barred]
def reviewLag (elapsed standard : Nat) := decide (elapsed>standard)
def costs (first : Nat) (e : TraderRights.StaffFees) : Option Nat :=
 if e.filed.stamp≥first && TraderRights.eligibleFees false e then
   e.awardDecided.map (min (e.items.map (TraderRights.supported false)).sum) else none
theorem hearing_cost_limit (d n : Nat) (e : TraderRights.StaffFees)
 (h : costs d e=some n) : n≤(e.items.map (TraderRights.supported false)).sum := by
 unfold costs at h
 cases he : e.awardDecided <;> simp_all; omega
def inquiry_30459 : Article "CA:30459" :=
  ⟨TraderRights.discipline.rule⟩
def inquiry_32470 : Article "CA:32470" :=
  ⟨inquiry_30459.rule⟩
def inquiry_40210 : Article "CA:40210" :=
  ⟨inquiry_30459.rule⟩
def inquiry_41170 : Article "CA:41170" :=
  ⟨inquiry_30459.rule⟩
def inquiry_43521 : Article "CA:43521" :=
  ⟨inquiry_30459.rule⟩
def inquiry_45866 : Article "CA:45866" :=
  ⟨inquiry_30459.rule⟩
def inquiry_46621 : Article "CA:46621" :=
  ⟨inquiry_30459.rule⟩
def inquiry_50156_10 : Article "CA:50156.10" :=
  ⟨inquiry_30459.rule⟩
def inquiry_55331 : Article "CA:55331" :=
  ⟨inquiry_30459.rule⟩
def inquiry_60631 : Article "CA:60631" :=
  ⟨inquiry_30459.rule⟩
def inquiry_8270 : Article "CA:8270" :=
  ⟨inquiry_30459.rule⟩
def inquiry_9270 : Article "CA:9270" :=
  ⟨inquiry_30459.rule⟩
def stay_41161 : Article "CA:41161" :=
  ⟨TraderRights.rightsOffice.rule⟩
def stay_45857 : Article "CA:45857" :=
  ⟨stay_41161.rule⟩
def stay_46612 : Article "CA:46612" :=
  ⟨stay_41161.rule⟩
def stay_50156_1 : Article "CA:50156.1" :=
  ⟨stay_41161.rule⟩
def education_40202 : Article "CA:40202" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (new,audit,electedMedia) := q
    (new || audit, true && electedMedia))⟩
def education_41162 : Article "CA:41162" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (new,audit,electedMedia) := q
    (new || audit, false && electedMedia))⟩
def education_43513 : Article "CA:43513" :=
  ⟨education_40202.rule⟩
def education_45858 : Article "CA:45858" :=
  ⟨education_40202.rule⟩
def education_46613 : Article "CA:46613" :=
  ⟨education_40202.rule⟩
def education_50156_2 : Article "CA:50156.2" :=
  ⟨education_40202.rule⟩
def education_55323 : Article "CA:55323" :=
  ⟨education_40202.rule⟩
def public_32463 : Article "CA:32463" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (events,allowsProposals) := q
    allowsProposals && events≥hearings false)⟩
def public_40203 : Article "CA:40203" :=
  ⟨public_32463.rule⟩
def public_41163 : Article "CA:41163" :=
  ⟨public_32463.rule⟩
def public_43514 : Article "CA:43514" :=
  ⟨public_32463.rule⟩
def public_45859 : Article "CA:45859" :=
  ⟨public_32463.rule⟩
def public_46614 : Article "CA:46614" :=
  ⟨public_32463.rule⟩
def public_50156_3 : Article "CA:50156.3" :=
  ⟨public_32463.rule⟩
def public_55324 : Article "CA:55324" :=
  ⟨public_32463.rule⟩
def public_60624 : Article "CA:60624" :=
  ⟨public_32463.rule⟩
def public_8263 : Article "CA:8263" :=
  ⟨public_32463.rule⟩
def public_9263 : Article "CA:9263" :=
  ⟨public_32463.rule⟩
def public_30458_3 : Article "CA:30458.3" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (events,allowsProposals) := q
    allowsProposals && events≥hearings true)⟩
def conference_40208 : Article "CA:40208" :=
  ⟨TraderRights.protest.rule⟩
def conference_41168 : Article "CA:41168" :=
  ⟨conference_40208.rule⟩
def conference_45864 : Article "CA:45864" :=
  ⟨conference_40208.rule⟩
def conference_46619 : Article "CA:46619" :=
  ⟨conference_40208.rule⟩
def conference_50156_8 : Article "CA:50156.8" :=
  ⟨conference_40208.rule⟩
def plain_43515 : Article "CA:43515" :=
  ⟨TraderRights.simple.rule⟩
def plain_45860 : Article "CA:45860" :=
  ⟨plain_43515.rule⟩
def plain_46615 : Article "CA:46615" :=
  ⟨plain_43515.rule⟩
def plain_50156_4 : Article "CA:50156.4" :=
  ⟨plain_43515.rule⟩
def plain_55325 : Article "CA:55325" :=
  ⟨plain_43515.rule⟩
def staff_41166 : Article "CA:41166" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (contactEvaluated,coordinated) := q
    contactEvaluated && coordinated)⟩
def staff_45862 : Article "CA:45862" :=
  ⟨staff_41166.rule⟩
def staff_46617 : Article "CA:46617" :=
  ⟨staff_41166.rule⟩
def staff_50156_6 : Article "CA:50156.6" :=
  ⟨staff_41166.rule⟩
def specialReview_43518 : Article "CA:43518" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (times,standard) := q
    ("Toxic Substances",reviewLag times standard))⟩
def specialReview_45863 : Article "CA:45863" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (times,standard) := q
    ("Recycling",reviewLag times standard))⟩
def specialReview_46618 : Article "CA:46618" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (times,standard) := q
    ("Fish and Game",reviewLag times standard))⟩
def specialReview_50156_7 : Article "CA:50156.7" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (times,standard) := q
    ("Water Resources",reviewLag times standard))⟩
def quota_41165 : Article "CA:41165" :=
  ⟨onFacts (goals true)⟩
def quota_46616 : Article "CA:46616" :=
  ⟨onFacts (goals false)⟩
def quota_55326 : Article "CA:55326" :=
  ⟨quota_46616.rule⟩
def expense_11657 : Article "CA:11657" :=
  ⟨onFacts (costs 20010101)⟩
def expense_30458_9 : Article "CA:30458.9" :=
  ⟨onFacts (costs 20000101)⟩
def expense_38708 : Article "CA:38708" :=
  ⟨expense_11657.rule⟩
def expense_45865 : Article "CA:45865" :=
  ⟨expense_30458_9.rule⟩
def expense_46620 : Article "CA:46620" :=
  ⟨expense_30458_9.rule⟩
def expense_50156_9 : Article "CA:50156.9" :=
  ⟨expense_30458_9.rule⟩
def expense_55330 : Article "CA:55330" :=
  ⟨expense_30458_9.rule⟩
def expense_60630 : Article "CA:60630" :=
  ⟨expense_30458_9.rule⟩
def cigaretteReport_30459_8 : Article "CA:30459.8" :=
  ⟨onFacts (fun quarter : Nat => if quarter=0 then none else some (quarter-1))⟩
end TaxLaw.SharedRemedies
