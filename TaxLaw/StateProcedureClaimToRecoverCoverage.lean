import TaxLaw.StateProcedureClaimToRecoverRules
namespace TaxLaw.StateProcedureClaimToRecoverLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def claimToRecoverCode : ClaimToRecoverQuestion → Code
  | .ca11554 .. => .ca11554
  | .ca60523 .. => .ca60523
  | .ca8129 .. => .ca8129
  | .ca9153 .. => .ca9153
  | .ca11572 .. => .ca11572
  | .ca32412 .. => .ca32412
  | .ca43472 .. => .ca43472
  | .ca45702 .. => .ca45702
  | .ca46522 .. => .ca46522
  | .ca55242 .. => .ca55242
  | .ca60542 .. => .ca60542
  | .ca9172 .. => .ca9172
  | .ca12979 .. => .ca12979
  | .ca13102 .. => .ca13102
  | .ca30402 .. => .ca30402
  | .ca38603 .. => .ca38603
  | .ca40113 .. => .ca40113
  | .ca41102 .. => .ca41102
  | .ca38612 .. => .ca38612
  | .ca40126 .. => .ca40126
  | .ca41109 .. => .ca41109
  | .ca50144 .. => .ca50144
  | .ca8147 .. => .ca8147

theorem claimToRecover_every_paragraph (x : ClaimToRecoverQuestion) :
    coveredRows (claimToRecoverPlan x) (claimToRecoverCode x).words ∧
    consequence ⟨claimToRecoverCode x,some true,.claimToRecover x⟩ = .effect (.claimToRecover (decidePlan (claimToRecoverPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseNoticeActionsCode : ExciseNoticeActionsQuestion → Code
  | .ca11573 .. => .ca11573
  | .ca11574 .. => .ca11574
  | .ca32414 .. => .ca32414
  | .ca43474 .. => .ca43474
  | .ca45704 .. => .ca45704
  | .ca46524 .. => .ca46524
  | .ca55244 .. => .ca55244
  | .ca9173x5 .. => .ca9173x5
  | .ca30403 .. => .ca30403
  | .ca32413 .. => .ca32413
  | .ca43473 .. => .ca43473
  | .ca45703 .. => .ca45703
  | .ca46523 .. => .ca46523
  | .ca55243 .. => .ca55243
  | .ca60543 .. => .ca60543
  | .ca9173 .. => .ca9173
  | .ca38613 .. => .ca38613
  | .ca40127 .. => .ca40127
  | .ca41110 .. => .ca41110
  | .ca41111 .. => .ca41111
  | .ca50145 .. => .ca50145
  | .ca60544 .. => .ca60544
  | .ca8148 .. => .ca8148

theorem exciseNoticeActions_every_paragraph (x : ExciseNoticeActionsQuestion) :
    coveredRows (exciseNoticeActionsPlan x) (exciseNoticeActionsCode x).words ∧
    consequence ⟨exciseNoticeActionsCode x,some true,.exciseNoticeActions x⟩ = .effect (.exciseNoticeActions (decidePlan (exciseNoticeActionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundAwardsCode : RefundAwardsQuestion → Code
  | .ca11575 .. => .ca11575
  | .ca13106 .. => .ca13106
  | .ca32416 .. => .ca32416
  | .ca43476 .. => .ca43476
  | .ca32417 .. => .ca32417
  | .ca40130 .. => .ca40130
  | .ca38615 .. => .ca38615
  | .ca38616 .. => .ca38616
  | .ca40129 .. => .ca40129
  | .ca41112 .. => .ca41112
  | .ca41113 .. => .ca41113
  | .ca43477 .. => .ca43477
  | .ca45707 .. => .ca45707
  | .ca46527 .. => .ca46527
  | .ca50148x1 .. => .ca50148x1
  | .ca45706 .. => .ca45706
  | .ca46526 .. => .ca46526
  | .ca55246 .. => .ca55246
  | .ca55247 .. => .ca55247
  | .ca60547 .. => .ca60547
  | .ca8151 .. => .ca8151

theorem refundAwards_every_paragraph (x : RefundAwardsQuestion) :
    coveredRows (refundAwardsPlan x) (refundAwardsCode x).words ∧
    consequence ⟨refundAwardsCode x,some true,.refundAwards x⟩ = .effect (.refundAwards (decidePlan (refundAwardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def processAndPartiesCode : ProcessAndPartiesQuestion → Code
  | .ca41114 .. => .ca41114
  | .ca43471 .. => .ca43471
  | .ca45701 .. => .ca45701
  | .ca46521 .. => .ca46521
  | .ca50143 .. => .ca50143
  | .ca60548 .. => .ca60548

theorem processAndParties_every_paragraph (x : ProcessAndPartiesQuestion) :
    coveredRows (processAndPartiesPlan x) (processAndPartiesCode x).words ∧
    consequence ⟨processAndPartiesCode x,some true,.processAndParties x⟩ = .effect (.processAndParties (decidePlan (processAndPartiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def waiverAndRecoveryFeesCode : WaiverAndRecoveryFeesQuestion → Code
  | .ca19132x5 .. => .ca19132x5
  | .ca19134 .. => .ca19134
  | .ca19254 .. => .ca19254

theorem waiverAndRecoveryFees_every_paragraph (x : WaiverAndRecoveryFeesQuestion) :
    coveredRows (waiverAndRecoveryFeesPlan x) (waiverAndRecoveryFeesCode x).words ∧
    consequence ⟨waiverAndRecoveryFeesCode x,some true,.waiverAndRecoveryFees x⟩ = .effect (.waiverAndRecoveryFees (decidePlan (waiverAndRecoveryFeesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def corporateAssessmentExtrasCode : CorporateAssessmentExtrasQuestion → Code
  | .ca19138 .. => .ca19138
  | .ca19131x5 .. => .ca19131x5

theorem corporateAssessmentExtras_every_paragraph (x : CorporateAssessmentExtrasQuestion) :
    coveredRows (corporateAssessmentExtrasPlan x) (corporateAssessmentExtrasCode x).words ∧
    consequence ⟨corporateAssessmentExtrasCode x,some true,.corporateAssessmentExtras x⟩ = .effect (.corporateAssessmentExtras (decidePlan (corporateAssessmentExtrasPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca11554 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca11554 ⟨true,true,false,none,false,true⟩)
  | .ca60523 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca60523 ⟨true,true,false,none,false,true⟩)
  | .ca8129 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca8129 ⟨true,true,false,none,false,true⟩)
  | .ca9153 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca9153 ⟨true,true,false,none,false,true⟩)
  | .ca11572 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca11572 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca32412 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca32412 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca43472 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca43472 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca45702 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca45702 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca46522 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca46522 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca55242 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca55242 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca60542 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca60542 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca9172 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca9172 ⟨true,false,false,false,true,true,[.general]⟩)
  | .ca12979 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca12979 ⟨true,true,false,none,false,true⟩)
  | .ca13102 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca13102 ⟨true,false,false,false,true,true,[.insurance]⟩)
  | .ca30402 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca30402 ⟨true,false,false,true,false,true,[.general]⟩)
  | .ca38603 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca38603 ⟨true,true,false,none,false,true⟩)
  | .ca40113 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca40113 ⟨true,true,false,none,false,true⟩)
  | .ca41102 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca41102 ⟨true,true,false,none,false,true⟩)
  | .ca38612 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca38612 ⟨true,false,false,true,false,true,[.articleAt 38601]⟩)
  | .ca40126 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca40126 ⟨true,false,false,true,false,true,[.articleOne]⟩)
  | .ca41109 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca41109 ⟨true,false,false,true,false,true,[.articleOne]⟩)
  | .ca50144 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca50144 ⟨true,false,false,false,true,true,[.chapter]⟩)
  | .ca8147 => interpretationOf library claimToRecoverCode claimToRecoverPlan
      .claimToRecover .claimToRecover claimToRecover_every_paragraph (.ca8147 ⟨true,true,false,false,false,true,[.eitherArticle]⟩)
  | .ca11573 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca11573 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca11574 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca11574 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca32414 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca32414 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca43474 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca43474 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca45704 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca45704 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca46524 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca46524 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca55244 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca55244 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca9173x5 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca9173x5 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca30403 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca30403 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca32413 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca32413 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca43473 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca43473 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca45703 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca45703 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca46523 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca46523 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca55243 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca55243 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca60543 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca60543 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca9173 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca9173 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca38613 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca38613 ⟨true,true,true,.board,[.articleAt 38601],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca40127 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca40127 ⟨true,true,true,.board,[.articleAt 40111],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca41110 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca41110 ⟨true,true,true,.department,[.articleOne],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca41111 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca41111 ⟨true,true,true,.department,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca50145 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca50145 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca60544 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca60544 ⟨true,true,true,.board,[.general],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,none,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca8148 => interpretationOf library exciseNoticeActionsCode exciseNoticeActionsPlan
      .exciseNoticeActions .exciseNoticeActions exciseNoticeActions_every_paragraph (.ca8148 ⟨true,true,true,.controller,[.eitherArticle],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca11575 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca11575 ⟨true,100000,6,[⟨.otherTax,6,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca13106 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca13106 ⟨true,100000,0,[⟨.otherTax,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca32416 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca32416 ⟨true,100000,0,[⟨.otherTax,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca43476 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca43476 ⟨true,100000,0,[⟨.otherTax,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca32417 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca32417 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca40130 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca40130 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca38615 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca38615 ⟨true,100000,0,[⟨.timberYield,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca38616 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca38616 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .department⟩,ordinaryObservations⟩)
  | .ca40129 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca40129 ⟨true,100000,0,[⟨.surcharge,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca41112 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca41112 ⟨true,100000,0,[⟨.surcharge,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca41113 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca41113 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .department⟩,ordinaryObservations⟩)
  | .ca43477 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca43477 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca45707 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca45707 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca46527 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca46527 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca50148x1 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca50148x1 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca45706 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca45706 ⟨true,100000,0,[⟨.fee,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca46526 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca46526 ⟨true,100000,0,[⟨.fee,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca55246 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca55246 ⟨true,100000,0,[⟨.fee,0,true,true,24000⟩,⟨.other,1,true,true,11000⟩]⟩)
  | .ca55247 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca55247 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca60547 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca60547 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca8151 => interpretationOf library refundAwardsCode refundAwardsPlan
      .refundAwards .refundAwards refundAwards_every_paragraph (.ca8151 ⟨⟨true,365000,⟨2025,2,28⟩,.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .board⟩,ordinaryObservations⟩)
  | .ca41114 => interpretationOf library processAndPartiesCode processAndPartiesPlan
      .processAndParties .processAndParties processAndParties_every_paragraph (.ca41114 ⟨true,true,.department,true,false,false,true,true⟩)
  | .ca43471 => interpretationOf library processAndPartiesCode processAndPartiesPlan
      .processAndParties .processAndParties processAndParties_every_paragraph (.ca43471 ⟨true,.stateOffice,.collect,.otherTax,true,true,false,false⟩)
  | .ca45701 => interpretationOf library processAndPartiesCode processAndPartiesPlan
      .processAndParties .processAndParties processAndParties_every_paragraph (.ca45701 ⟨true,.stateOffice,.collect,.fee,true,true,false,false⟩)
  | .ca46521 => interpretationOf library processAndPartiesCode processAndPartiesPlan
      .processAndParties .processAndParties processAndParties_every_paragraph (.ca46521 ⟨true,.stateOffice,.collect,.fee,true,true,false,false⟩)
  | .ca50143 => interpretationOf library processAndPartiesCode processAndPartiesPlan
      .processAndParties .processAndParties processAndParties_every_paragraph (.ca50143 ⟨true,.stateOffice,.collect,.fee,true,true,false,false⟩)
  | .ca60548 => interpretationOf library processAndPartiesCode processAndPartiesPlan
      .processAndParties .processAndParties processAndParties_every_paragraph (.ca60548 ⟨true,true,.board,true,false,false,true,true⟩)
  | .ca19132x5 => interpretationOf library waiverAndRecoveryFeesCode waiverAndRecoveryFeesPlan
      .waiverAndRecoveryFees .waiverAndRecoveryFees waiverAndRecoveryFees_every_paragraph (.ca19132x5 waiverWithPlan)
  | .ca19134 => interpretationOf library waiverAndRecoveryFeesCode waiverAndRecoveryFeesPlan
      .waiverAndRecoveryFees .waiverAndRecoveryFees waiverAndRecoveryFees_every_paragraph (.ca19134 bouncedDebit)
  | .ca19254 => interpretationOf library waiverAndRecoveryFeesCode waiverAndRecoveryFeesPlan
      .waiverAndRecoveryFees .waiverAndRecoveryFees waiverAndRecoveryFees_every_paragraph (.ca19254 filingFeeYear)
  | .ca19138 => interpretationOf library corporateAssessmentExtrasCode corporateAssessmentExtrasPlan
      .corporateAssessmentExtras .corporateAssessmentExtras corporateAssessmentExtras_every_paragraph (.ca19138 corporateMarginExample)
  | .ca19131x5 => interpretationOf library corporateAssessmentExtrasCode corporateAssessmentExtrasPlan
      .corporateAssessmentExtras .corporateAssessmentExtras corporateAssessmentExtras_every_paragraph (.ca19131x5 expectedLossExtension)

def catalog : List Code := [
  .ca11554, .ca60523, .ca8129, .ca9153, .ca11572,
  .ca32412, .ca43472, .ca45702, .ca46522, .ca55242,
  .ca60542, .ca9172, .ca12979, .ca13102, .ca30402,
  .ca38603, .ca40113, .ca41102, .ca38612, .ca40126,
  .ca41109, .ca50144, .ca8147, .ca11573, .ca11574,
  .ca32414, .ca43474, .ca45704, .ca46524, .ca55244,
  .ca9173x5, .ca30403, .ca32413, .ca43473, .ca45703,
  .ca46523, .ca55243, .ca60543, .ca9173, .ca38613,
  .ca40127, .ca41110, .ca41111, .ca50145, .ca60544,
  .ca8148, .ca11575, .ca13106, .ca32416, .ca43476,
  .ca32417, .ca40130, .ca38615, .ca38616, .ca40129,
  .ca41112, .ca41113, .ca43477, .ca45707, .ca46527,
  .ca50148x1, .ca45706, .ca46526, .ca55246, .ca55247,
  .ca60547, .ca8151, .ca41114, .ca43471, .ca45701,
  .ca46521, .ca50143, .ca60548, .ca19132x5, .ca19134,
  .ca19254, .ca19138, .ca19131x5]
end TaxLaw.StateProcedureClaimToRecoverLaw
