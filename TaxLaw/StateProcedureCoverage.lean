import TaxLaw.StateProcedureRules
namespace TaxLaw.StateProcedureLaw
open Lean
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def exciseForcedClaimCode : ExciseForcedClaimQuestion → Code
  | .ca30178x3 .. => .ca30178x3
  | .ca32402x2 .. => .ca32402x2
  | .ca40112x2 .. => .ca40112x2
  | .ca41101x2 .. => .ca41101x2
  | .ca43452x2 .. => .ca43452x2
  | .ca45652x2 .. => .ca45652x2
  | .ca46502x2 .. => .ca46502x2
  | .ca50140x2 .. => .ca50140x2
  | .ca55222x2 .. => .ca55222x2
  | .ca60522x2 .. => .ca60522x2
  | .ca9152x2 .. => .ca9152x2

theorem exciseForcedClaim_every_paragraph (x : ExciseForcedClaimQuestion) :
    coveredRows (exciseForcedClaimPlan x) (exciseForcedClaimCode x).words ∧
    consequence ⟨exciseForcedClaimCode x,some true,.exciseForcedClaim x⟩ = .effect (.exciseForcedClaim (decidePlan (exciseForcedClaimPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseDelayCode : ExciseDelayQuestion → Code
  | .ca30367 .. => .ca30367
  | .ca32406 .. => .ca32406
  | .ca38607 .. => .ca38607
  | .ca40117 .. => .ca40117
  | .ca41106 .. => .ca41106
  | .ca43456 .. => .ca43456
  | .ca45656 .. => .ca45656
  | .ca50142x2 .. => .ca50142x2
  | .ca55226 .. => .ca55226
  | .ca60525 .. => .ca60525
  | .ca8131 .. => .ca8131
  | .ca9156 .. => .ca9156
  | .ca46507 .. => .ca46507

theorem exciseDelay_every_paragraph (x : ExciseDelayQuestion) :
    coveredRows (exciseDelayPlan x) (exciseDelayCode x).words ∧
    consequence ⟨exciseDelayCode x,some true,.exciseDelay x⟩ = .effect (.exciseDelay (decidePlan (exciseDelayPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseTollingCode : ExciseTollingQuestion → Code
  | .ca11553x5 .. => .ca11553x5
  | .ca30362x1 .. => .ca30362x1
  | .ca38602x5 .. => .ca38602x5
  | .ca40112x1 .. => .ca40112x1
  | .ca43452x1 .. => .ca43452x1
  | .ca45652x1 .. => .ca45652x1
  | .ca60522x1 .. => .ca60522x1
  | .ca8128x1 .. => .ca8128x1
  | .ca9152x1 .. => .ca9152x1
  | .ca32402x1 .. => .ca32402x1
  | .ca41101x1 .. => .ca41101x1
  | .ca46502x1 .. => .ca46502x1
  | .ca50140x1 .. => .ca50140x1
  | .ca55222x1 .. => .ca55222x1

theorem exciseTolling_every_paragraph (x : ExciseTollingQuestion) :
    coveredRows (exciseTollingPlan x) (exciseTollingCode x).words ∧
    consequence ⟨exciseTollingCode x,some true,.exciseTolling x⟩ = .effect (.exciseTolling (decidePlan (exciseTollingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def decedentNoticeCode : DecedentNoticeQuestion → Code
  | .ca30207x1 .. => .ca30207x1
  | .ca32272x1 .. => .ca32272x1
  | .ca38418 .. => .ca38418
  | .ca40078 .. => .ca40078
  | .ca41077 .. => .ca41077
  | .ca46204 .. => .ca46204
  | .ca55063 .. => .ca55063
  | .ca60316 .. => .ca60316
  | .ca7675x1 .. => .ca7675x1
  | .ca8782x1 .. => .ca8782x1
  | .ca43203 .. => .ca43203

theorem decedentNotice_every_paragraph (x : DecedentNoticeQuestion) :
    coveredRows (decedentNoticePlan x) (decedentNoticeCode x).words ∧
    consequence ⟨decedentNoticeCode x,some true,.decedentNotice x⟩ = .effect (.decedentNotice (decidePlan (decedentNoticePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseRecoveryCode : ExciseRecoveryQuestion → Code
  | .ca32431 .. => .ca32431
  | .ca43481 .. => .ca43481
  | .ca45751 .. => .ca45751
  | .ca46541 .. => .ca46541
  | .ca50150 .. => .ca50150
  | .ca55261 .. => .ca55261
  | .ca8171 .. => .ca8171
  | .ca40135 .. => .ca40135
  | .ca41114x1 .. => .ca41114x1
  | .ca60561 .. => .ca60561
  | .ca9181 .. => .ca9181
  | .ca30381 .. => .ca30381
  | .ca38621 .. => .ca38621

theorem exciseRecovery_every_paragraph (x : ExciseRecoveryQuestion) :
    coveredRows (exciseRecoveryPlan x) (exciseRecoveryCode x).words ∧
    consequence ⟨exciseRecoveryCode x,some true,.exciseRecovery x⟩ = .effect (.exciseRecovery (decidePlan (exciseRecoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def trialLocationCode : TrialLocationQuestion → Code
  | .ca30382 .. => .ca30382
  | .ca32432 .. => .ca32432
  | .ca40136 .. => .ca40136
  | .ca41114x2 .. => .ca41114x2
  | .ca43482 .. => .ca43482
  | .ca45754 .. => .ca45754
  | .ca46542 .. => .ca46542
  | .ca50150x1 .. => .ca50150x1
  | .ca55262 .. => .ca55262
  | .ca60562 .. => .ca60562
  | .ca8172 .. => .ca8172
  | .ca9182 .. => .ca9182

theorem trialLocation_every_paragraph (x : TrialLocationQuestion) :
    coveredRows (trialLocationPlan x) (trialLocationCode x).words ∧
    consequence ⟨trialLocationCode x,some true,.trialLocation x⟩ = .effect (.trialLocation (decidePlan (trialLocationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateProsecutionCode : StateProsecutionQuestion → Code
  | .ca32433 .. => .ca32433
  | .ca40137 .. => .ca40137
  | .ca41114x3 .. => .ca41114x3
  | .ca43483 .. => .ca43483
  | .ca45753 .. => .ca45753
  | .ca46543 .. => .ca46543
  | .ca50150x2 .. => .ca50150x2
  | .ca60563 .. => .ca60563
  | .ca30383 .. => .ca30383
  | .ca8173 .. => .ca8173
  | .ca9183 .. => .ca9183

theorem stateProsecution_every_paragraph (x : StateProsecutionQuestion) :
    coveredRows (stateProsecutionPlan x) (stateProsecutionCode x).words ∧
    consequence ⟨stateProsecutionCode x,some true,.stateProsecution x⟩ = .effect (.stateProsecution (decidePlan (stateProsecutionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundGraceCode : RefundGraceQuestion → Code
  | .ca30384 .. => .ca30384
  | .ca32432x5 .. => .ca32432x5
  | .ca38624 .. => .ca38624
  | .ca45752 .. => .ca45752
  | .ca46544 .. => .ca46544
  | .ca50150x5 .. => .ca50150x5
  | .ca55262x5 .. => .ca55262x5
  | .ca60564 .. => .ca60564
  | .ca8174 .. => .ca8174
  | .ca9184 .. => .ca9184
  | .ca43484 .. => .ca43484

theorem refundGrace_every_paragraph (x : RefundGraceQuestion) :
    coveredRows (refundGracePlan x) (refundGraceCode x).words ∧
    consequence ⟨refundGraceCode x,some true,.refundGrace x⟩ = .effect (.refundGrace (decidePlan (refundGracePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseAuditChoiceCode : ExciseAuditChoiceQuestion → Code
  | .ca30457 .. => .ca30457
  | .ca32458 .. => .ca32458
  | .ca43507 .. => .ca43507
  | .ca45855x6 .. => .ca45855x6
  | .ca46607 .. => .ca46607
  | .ca50155x6 .. => .ca50155x6
  | .ca55306 .. => .ca55306
  | .ca60611 .. => .ca60611
  | .ca8258 .. => .ca8258
  | .ca9259 .. => .ca9259
  | .ca41133 .. => .ca41133

theorem exciseAuditChoice_every_paragraph (x : ExciseAuditChoiceQuestion) :
    coveredRows (exciseAuditChoicePlan x) (exciseAuditChoiceCode x).words ∧
    consequence ⟨exciseAuditChoiceCode x,some true,.exciseAuditChoice x⟩ = .effect (.exciseAuditChoice (decidePlan (exciseAuditChoicePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseAuditEligibilityCode : ExciseAuditEligibilityQuestion → Code
  | .ca30457x1 .. => .ca30457x1
  | .ca32458x1 .. => .ca32458x1
  | .ca60611x1 .. => .ca60611x1
  | .ca8258x1 .. => .ca8258x1
  | .ca9259x1 .. => .ca9259x1
  | .ca41133x1 .. => .ca41133x1
  | .ca43507x1 .. => .ca43507x1
  | .ca45855x6x1 .. => .ca45855x6x1
  | .ca46607x1 .. => .ca46607x1
  | .ca50155x6x1 .. => .ca50155x6x1
  | .ca55306x1 .. => .ca55306x1

theorem exciseAuditEligibility_every_paragraph (x : ExciseAuditEligibilityQuestion) :
    coveredRows (exciseAuditEligibilityPlan x) (exciseAuditEligibilityCode x).words ∧
    consequence ⟨exciseAuditEligibilityCode x,some true,.exciseAuditEligibility x⟩ = .effect (.exciseAuditEligibility (decidePlan (exciseAuditEligibilityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30178x3 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca30178x3 (collectedInterestAlone 21))
  | .ca32402x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca32402x2 (collectedInterestAlone 21))
  | .ca40112x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca40112x2 (collectedInterestAlone 21))
  | .ca41101x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca41101x2 (collectedInterestAlone 21))
  | .ca43452x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca43452x2 (collectedInterestAlone 21))
  | .ca45652x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca45652x2 (collectedInterestAlone 21))
  | .ca46502x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca46502x2 (collectedInterestAlone 21))
  | .ca50140x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca50140x2 (collectedInterestAlone 21))
  | .ca55222x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca55222x2 (collectedInterestAlone 21))
  | .ca60522x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca60522x2 (collectedInterestAlone 21))
  | .ca9152x2 => interpretationOf library exciseForcedClaimCode exciseForcedClaimPlan
      .exciseForcedClaim .exciseForcedClaim exciseForcedClaim_every_paragraph (.ca9152x2 (collectedInterestAlone 21))
  | .ca30367 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca30367 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca32406 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca32406 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca38607 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca38607 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca40117 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca40117 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca41106 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca41106 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca43456 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca43456 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca45656 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca45656 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca50142x2 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca50142x2 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca55226 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca55226 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca60525 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca60525 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca8131 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca8131 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca9156 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca9156 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca46507 => interpretationOf library exciseDelayCode exciseDelayPlan
      .exciseDelay .exciseDelay exciseDelay_every_paragraph (.ca46507 ⟨201,false,false,true,some ⟨102,117⟩⟩)
  | .ca11553x5 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca11553x5 (interruptedPeriod "11553"))
  | .ca30362x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca30362x1 (interruptedPeriod "30362"))
  | .ca38602x5 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca38602x5 (interruptedPeriod "38602"))
  | .ca40112x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca40112x1 (interruptedPeriod "40112"))
  | .ca43452x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca43452x1 (interruptedPeriod "43452"))
  | .ca45652x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca45652x1 (interruptedPeriod "45652"))
  | .ca60522x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca60522x1 (interruptedPeriod "60522"))
  | .ca8128x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca8128x1 (interruptedPeriod "8128"))
  | .ca9152x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca9152x1 (interruptedPeriod "9152"))
  | .ca32402x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca32402x1 (interruptedPeriod "32402"))
  | .ca41101x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca41101x1 (interruptedPeriod "41101"))
  | .ca46502x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca46502x1 (interruptedPeriod "46502"))
  | .ca50140x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca50140x1 (interruptedPeriod "50140"))
  | .ca55222x1 => interpretationOf library exciseTollingCode exciseTollingPlan
      .exciseTolling .exciseTolling exciseTolling_every_paragraph (.ca55222x1 (interruptedPeriod "55222"))
  | .ca30207x1 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca30207x1 (liableRemainder 7))
  | .ca32272x1 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca32272x1 (liableRemainder 7))
  | .ca38418 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca38418 (liableRemainder 7))
  | .ca40078 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca40078 (liableRemainder 7))
  | .ca41077 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca41077 (liableRemainder 7))
  | .ca46204 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca46204 (liableRemainder 7))
  | .ca55063 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca55063 (liableRemainder 7))
  | .ca60316 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca60316 (liableRemainder 7))
  | .ca7675x1 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca7675x1 (liableRemainder 7))
  | .ca8782x1 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca8782x1 (liableRemainder 7))
  | .ca43203 => interpretationOf library decedentNoticeCode decedentNoticePlan
      .decedentNotice .decedentNotice decedentNotice_every_paragraph (.ca43203 (liableRemainder 7))
  | .ca32431 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca32431 (mistakenCredit "32271" 20))
  | .ca43481 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca43481 (mistakenCredit "43201" 20))
  | .ca45751 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca45751 (mistakenCredit "45201" 20))
  | .ca46541 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca46541 (mistakenCredit "46201" 20))
  | .ca50150 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca50150 (mistakenCredit "50113" 20))
  | .ca55261 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca55261 (mistakenCredit "55061" 20))
  | .ca8171 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca8171 (mistakenCredit "7670" 20))
  | .ca40135 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca40135 (mistakenCredit "40071" 20))
  | .ca41114x1 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca41114x1 (mistakenCredit "41070" 20))
  | .ca60561 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca60561 (mistakenCredit "60310" 20))
  | .ca9181 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca9181 (mistakenCredit "8776" 20))
  | .ca30381 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca30381 (mistakenCredit "30173" 20))
  | .ca38621 => interpretationOf library exciseRecoveryCode exciseRecoveryPlan
      .exciseRecovery .exciseRecovery exciseRecovery_every_paragraph (.ca38621 (mistakenCredit "38411" 20))
  | .ca30382 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca30382 ⟨"30381",true,true⟩)
  | .ca32432 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca32432 ⟨"32431",true,true⟩)
  | .ca40136 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca40136 ⟨"40135",true,true⟩)
  | .ca41114x2 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca41114x2 ⟨"41114.1",true,true⟩)
  | .ca43482 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca43482 ⟨"43481",true,true⟩)
  | .ca45754 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca45754 ⟨"45751",true,true⟩)
  | .ca46542 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca46542 ⟨"46541",true,true⟩)
  | .ca50150x1 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca50150x1 ⟨"50150",true,true⟩)
  | .ca55262 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca55262 ⟨"55261",true,true⟩)
  | .ca60562 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca60562 ⟨"60561",true,true⟩)
  | .ca8172 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca8172 ⟨"8171",true,true⟩)
  | .ca9182 => interpretationOf library trialLocationCode trialLocationPlan
      .trialLocation .trialLocation trialLocation_every_paragraph (.ca9182 ⟨"9181",true,true⟩)
  | .ca32433 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca32433 ⟨"32431",true,true⟩)
  | .ca40137 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca40137 ⟨"40135",true,true⟩)
  | .ca41114x3 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca41114x3 ⟨"41114.1",true,true⟩)
  | .ca43483 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca43483 ⟨"43481",true,true⟩)
  | .ca45753 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca45753 ⟨"45751",true,true⟩)
  | .ca46543 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca46543 ⟨"46541",true,true⟩)
  | .ca50150x2 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca50150x2 ⟨"50150",true,true⟩)
  | .ca60563 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca60563 ⟨"60561",true,true⟩)
  | .ca30383 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca30383 ⟨"30381",true,true⟩)
  | .ca8173 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca8173 ⟨"8171",true,true⟩)
  | .ca9183 => interpretationOf library stateProsecutionCode stateProsecutionPlan
      .stateProsecution .stateProsecution stateProsecution_every_paragraph (.ca9183 ⟨"9181",true,true⟩)
  | .ca30384 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca30384 (erroneousRefund "30381"))
  | .ca32432x5 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca32432x5 (erroneousRefund "32431"))
  | .ca38624 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca38624 (erroneousRefund "38621"))
  | .ca45752 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca45752 (erroneousRefund "45751"))
  | .ca46544 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca46544 (erroneousRefund "46541"))
  | .ca50150x5 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca50150x5 (erroneousRefund "50150"))
  | .ca55262x5 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca55262x5 (erroneousRefund "55261"))
  | .ca60564 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca60564 (erroneousRefund "60561"))
  | .ca8174 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca8174 (erroneousRefund "8171"))
  | .ca9184 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca9184 (erroneousRefund "9181"))
  | .ca43484 => interpretationOf library refundGraceCode refundGracePlan
      .refundGrace .refundGrace refundGrace_every_paragraph (.ca43484 (erroneousRefund "43481"))
  | .ca30457 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca30457 (exampleAudit scope30457))
  | .ca32458 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca32458 (exampleAudit scope32458))
  | .ca43507 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca43507 (exampleAudit scope43507))
  | .ca45855x6 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca45855x6 (exampleAudit scope45855x6))
  | .ca46607 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca46607 (exampleAudit scope46607))
  | .ca50155x6 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca50155x6 (exampleAudit scope50155x6))
  | .ca55306 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca55306 (exampleAudit scope55306))
  | .ca60611 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca60611 (exampleAudit scope60611))
  | .ca8258 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca8258 (exampleAudit scope8258))
  | .ca9259 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca9259 (exampleAudit scope9259))
  | .ca41133 => interpretationOf library exciseAuditChoiceCode exciseAuditChoicePlan
      .exciseAuditChoice .exciseAuditChoice exciseAuditChoice_every_paragraph (.ca41133 (exampleAudit scope41133))
  | .ca30457x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca30457x1 (exampleAudit scope30457))
  | .ca32458x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca32458x1 (exampleAudit scope32458))
  | .ca60611x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca60611x1 (exampleAudit scope60611))
  | .ca8258x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca8258x1 (exampleAudit scope8258))
  | .ca9259x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca9259x1 (exampleAudit scope9259))
  | .ca41133x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca41133x1 (exampleAudit scope41133))
  | .ca43507x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca43507x1 (exampleAudit scope43507))
  | .ca45855x6x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca45855x6x1 (exampleAudit scope45855x6))
  | .ca46607x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca46607x1 (exampleAudit scope46607))
  | .ca50155x6x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca50155x6x1 (exampleAudit scope50155x6))
  | .ca55306x1 => interpretationOf library exciseAuditEligibilityCode exciseAuditEligibilityPlan
      .exciseAuditEligibility .exciseAuditEligibility exciseAuditEligibility_every_paragraph (.ca55306x1 (exampleAudit scope55306))

def catalog : List Code := [
  .ca30178x3, .ca32402x2, .ca40112x2, .ca41101x2, .ca43452x2,
  .ca45652x2, .ca46502x2, .ca50140x2, .ca55222x2, .ca60522x2,
  .ca9152x2, .ca30367, .ca32406, .ca38607, .ca40117,
  .ca41106, .ca43456, .ca45656, .ca50142x2, .ca55226,
  .ca60525, .ca8131, .ca9156, .ca46507, .ca11553x5,
  .ca30362x1, .ca38602x5, .ca40112x1, .ca43452x1, .ca45652x1,
  .ca60522x1, .ca8128x1, .ca9152x1, .ca32402x1, .ca41101x1,
  .ca46502x1, .ca50140x1, .ca55222x1, .ca30207x1, .ca32272x1,
  .ca38418, .ca40078, .ca41077, .ca46204, .ca55063,
  .ca60316, .ca7675x1, .ca8782x1, .ca43203, .ca32431,
  .ca43481, .ca45751, .ca46541, .ca50150, .ca55261,
  .ca8171, .ca40135, .ca41114x1, .ca60561, .ca9181,
  .ca30381, .ca38621, .ca30382, .ca32432, .ca40136,
  .ca41114x2, .ca43482, .ca45754, .ca46542, .ca50150x1,
  .ca55262, .ca60562, .ca8172, .ca9182, .ca32433,
  .ca40137, .ca41114x3, .ca43483, .ca45753, .ca46543,
  .ca50150x2, .ca60563, .ca30383, .ca8173, .ca9183,
  .ca30384, .ca32432x5, .ca38624, .ca45752, .ca46544,
  .ca50150x5, .ca55262x5, .ca60564, .ca8174, .ca9184,
  .ca43484, .ca30457, .ca32458, .ca43507, .ca45855x6,
  .ca46607, .ca50155x6, .ca55306, .ca60611, .ca8258,
  .ca9259, .ca41133, .ca30457x1, .ca32458x1, .ca60611x1,
  .ca8258x1, .ca9259x1, .ca41133x1, .ca43507x1, .ca45855x6x1,
  .ca46607x1, .ca50155x6x1, .ca55306x1]
end TaxLaw.StateProcedureLaw
