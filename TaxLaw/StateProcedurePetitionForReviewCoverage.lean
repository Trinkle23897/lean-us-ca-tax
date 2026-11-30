import TaxLaw.StateProcedurePetitionForReviewRules
namespace TaxLaw.StateProcedurePetitionForReviewLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def petitionForReviewCode : PetitionForReviewQuestion → Code
  | .ca30261 .. => .ca30261
  | .ca32301 .. => .ca32301
  | .ca38441 .. => .ca38441
  | .ca40091 .. => .ca40091
  | .ca41085 .. => .ca41085
  | .ca43301 .. => .ca43301
  | .ca45301 .. => .ca45301
  | .ca46351 .. => .ca46351
  | .ca50114 .. => .ca50114
  | .ca55081 .. => .ca55081
  | .ca60350 .. => .ca60350
  | .ca7710 .. => .ca7710
  | .ca8851 .. => .ca8851
  | .ca6561 .. => .ca6561
  | .ca30261x5 .. => .ca30261x5
  | .ca32301x5 .. => .ca32301x5
  | .ca38442 .. => .ca38442
  | .ca40092 .. => .ca40092
  | .ca41086 .. => .ca41086
  | .ca43302 .. => .ca43302
  | .ca45302 .. => .ca45302
  | .ca46352 .. => .ca46352
  | .ca50115 .. => .ca50115
  | .ca55082 .. => .ca55082
  | .ca60351 .. => .ca60351
  | .ca7710x5 .. => .ca7710x5
  | .ca8851x5 .. => .ca8851x5
  | .ca6561x5 .. => .ca6561x5

theorem petitionForReview_every_paragraph (x : PetitionForReviewQuestion) :
    coveredRows (petitionForReviewPlan x) (petitionForReviewCode x).words ∧
    consequence ⟨petitionForReviewCode x,some true,.petitionForReview x⟩ = .effect (.petitionForReview (decidePlan (petitionForReviewPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def reconsiderWithHearingCode : ReconsiderWithHearingQuestion → Code
  | .ca30262 .. => .ca30262
  | .ca32302 .. => .ca32302
  | .ca38443 .. => .ca38443
  | .ca40093 .. => .ca40093
  | .ca41087 .. => .ca41087
  | .ca43303 .. => .ca43303
  | .ca45303 .. => .ca45303
  | .ca46353 .. => .ca46353
  | .ca50116 .. => .ca50116
  | .ca55083 .. => .ca55083
  | .ca60352 .. => .ca60352
  | .ca7711 .. => .ca7711
  | .ca8852 .. => .ca8852
  | .ca6562 .. => .ca6562
  | .ca30263 .. => .ca30263
  | .ca32304 .. => .ca32304
  | .ca38445 .. => .ca38445
  | .ca40095 .. => .ca40095
  | .ca41089 .. => .ca41089
  | .ca43305 .. => .ca43305
  | .ca45305 .. => .ca45305
  | .ca46355 .. => .ca46355
  | .ca50118 .. => .ca50118
  | .ca55085 .. => .ca55085
  | .ca60354 .. => .ca60354
  | .ca7712 .. => .ca7712
  | .ca8853 .. => .ca8853
  | .ca6564 .. => .ca6564

theorem reconsiderWithHearing_every_paragraph (x : ReconsiderWithHearingQuestion) :
    coveredRows (reconsiderWithHearingPlan x) (reconsiderWithHearingCode x).words ∧
    consequence ⟨reconsiderWithHearingCode x,some true,.reconsiderWithHearing x⟩ = .effect (.reconsiderWithHearing (decidePlan (reconsiderWithHearingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def modifyDeterminationCode : ModifyDeterminationQuestion → Code
  | .ca30266 .. => .ca30266
  | .ca32303 .. => .ca32303
  | .ca38444 .. => .ca38444
  | .ca40094 .. => .ca40094
  | .ca41088 .. => .ca41088
  | .ca43304 .. => .ca43304
  | .ca45304 .. => .ca45304
  | .ca46354 .. => .ca46354
  | .ca50117 .. => .ca50117
  | .ca55084 .. => .ca55084
  | .ca60353 .. => .ca60353
  | .ca7711x5 .. => .ca7711x5
  | .ca8852x5 .. => .ca8852x5
  | .ca6563 .. => .ca6563

theorem modifyDetermination_every_paragraph (x : ModifyDeterminationQuestion) :
    coveredRows (modifyDeterminationPlan x) (modifyDeterminationCode x).words ∧
    consequence ⟨modifyDeterminationCode x,some true,.modifyDetermination x⟩ = .effect (.modifyDetermination (decidePlan (modifyDeterminationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def balanceWhenFinalCode : BalanceWhenFinalQuestion → Code
  | .ca30264 .. => .ca30264
  | .ca32305 .. => .ca32305
  | .ca38446 .. => .ca38446
  | .ca40096 .. => .ca40096
  | .ca41090 .. => .ca41090
  | .ca43306 .. => .ca43306
  | .ca45306 .. => .ca45306
  | .ca46356 .. => .ca46356
  | .ca50119 .. => .ca50119
  | .ca55086 .. => .ca55086
  | .ca60355 .. => .ca60355
  | .ca7713 .. => .ca7713
  | .ca8854 .. => .ca8854
  | .ca6565 .. => .ca6565

theorem balanceWhenFinal_every_paragraph (x : BalanceWhenFinalQuestion) :
    coveredRows (balanceWhenFinalPlan x) (balanceWhenFinalCode x).words ∧
    consequence ⟨balanceWhenFinalCode x,some true,.balanceWhenFinal x⟩ = .effect (.balanceWhenFinal (decidePlan (balanceWhenFinalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelLedgerNoticeCode : FuelLedgerNoticeQuestion → Code
  | .ca7715 .. => .ca7715
  | .ca7716 .. => .ca7716

theorem fuelLedgerNotice_every_paragraph (x : FuelLedgerNoticeQuestion) :
    coveredRows (fuelLedgerNoticePlan x) (fuelLedgerNoticeCode x).words ∧
    consequence ⟨fuelLedgerNoticeCode x,some true,.fuelLedgerNotice x⟩ = .effect (.fuelLedgerNotice (decidePlan (fuelLedgerNoticePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def periodDelinquencyCode : PeriodDelinquencyQuestion → Code
  | .ca30281 .. => .ca30281
  | .ca32252 .. => .ca32252
  | .ca38451 .. => .ca38451
  | .ca40101 .. => .ca40101
  | .ca41095 .. => .ca41095
  | .ca43155 .. => .ca43155
  | .ca45153 .. => .ca45153
  | .ca46154 .. => .ca46154
  | .ca50112 .. => .ca50112
  | .ca55042 .. => .ca55042
  | .ca60207 .. => .ca60207
  | .ca7655 .. => .ca7655
  | .ca8876 .. => .ca8876
  | .ca6591 .. => .ca6591

theorem periodDelinquency_every_paragraph (x : PeriodDelinquencyQuestion) :
    coveredRows (periodDelinquencyPlan x) (periodDelinquencyCode x).words ∧
    consequence ⟨periodDelinquencyCode x,some true,.periodDelinquency x⟩ = .effect (.periodDelinquency (decidePlan (periodDelinquencyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def wasteInstallmentsCode : WasteInstallmentsQuestion → Code
  | .ca43152x7 .. => .ca43152x7
  | .ca43155x01 .. => .ca43155x01

theorem wasteInstallments_every_paragraph (x : WasteInstallmentsQuestion) :
    coveredRows (wasteInstallmentsPlan x) (wasteInstallmentsCode x).words ∧
    consequence ⟨wasteInstallmentsCode x,some true,.wasteInstallments x⟩ = .effect (.wasteInstallments (decidePlan (wasteInstallmentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30261 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca30261 (reviewExample "30201"))
  | .ca32301 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca32301 (reviewExample "32271"))
  | .ca38441 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca38441 (reviewExample "38411"))
  | .ca40091 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca40091 (reviewExample "40071"))
  | .ca41085 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca41085 (reviewExample "41070"))
  | .ca43301 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca43301 (reviewExample "43201"))
  | .ca45301 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca45301 (reviewExample "45201"))
  | .ca46351 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca46351 (reviewExample "46201"))
  | .ca50114 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca50114 (reviewExample "50113"))
  | .ca55081 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca55081 (reviewExample "55061"))
  | .ca60350 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca60350 (reviewExample "60310"))
  | .ca7710 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca7710 (reviewExample "7670"))
  | .ca8851 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca8851 (reviewExample "8776"))
  | .ca6561 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca6561 (reviewExample "6481"))
  | .ca30261x5 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca30261x5 (reviewExample "30201"))
  | .ca32301x5 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca32301x5 (reviewExample "32271"))
  | .ca38442 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca38442 (reviewExample "38411"))
  | .ca40092 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca40092 (reviewExample "40071"))
  | .ca41086 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca41086 (reviewExample "41070"))
  | .ca43302 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca43302 (reviewExample "43201"))
  | .ca45302 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca45302 (reviewExample "45201"))
  | .ca46352 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca46352 (reviewExample "46201"))
  | .ca50115 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca50115 (reviewExample "50113"))
  | .ca55082 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca55082 (reviewExample "55061"))
  | .ca60351 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca60351 (reviewExample "60310"))
  | .ca7710x5 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca7710x5 (reviewExample "7670"))
  | .ca8851x5 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca8851x5 (reviewExample "8776"))
  | .ca6561x5 => interpretationOf library petitionForReviewCode petitionForReviewPlan
      .petitionForReview .petitionForReview petitionForReview_every_paragraph (.ca6561x5 (reviewExample "6481"))
  | .ca30262 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca30262 (reviewExample "30201"))
  | .ca32302 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca32302 (reviewExample "32271"))
  | .ca38443 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca38443 (reviewExample "38411"))
  | .ca40093 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca40093 (reviewExample "40071"))
  | .ca41087 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca41087 (reviewExample "41070"))
  | .ca43303 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca43303 (reviewExample "43201"))
  | .ca45303 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca45303 (reviewExample "45201"))
  | .ca46353 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca46353 (reviewExample "46201"))
  | .ca50116 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca50116 (reviewExample "50113"))
  | .ca55083 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca55083 (reviewExample "55061"))
  | .ca60352 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca60352 (reviewExample "60310"))
  | .ca7711 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca7711 (reviewExample "7670"))
  | .ca8852 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca8852 (reviewExample "8776"))
  | .ca6562 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca6562 (reviewExample "6481"))
  | .ca30263 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca30263 (reviewExample "30201"))
  | .ca32304 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca32304 (reviewExample "32271"))
  | .ca38445 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca38445 (reviewExample "38411"))
  | .ca40095 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca40095 (reviewExample "40071"))
  | .ca41089 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca41089 (reviewExample "41070"))
  | .ca43305 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca43305 (reviewExample "43201"))
  | .ca45305 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca45305 (reviewExample "45201"))
  | .ca46355 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca46355 (reviewExample "46201"))
  | .ca50118 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca50118 (reviewExample "50113"))
  | .ca55085 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca55085 (reviewExample "55061"))
  | .ca60354 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca60354 (reviewExample "60310"))
  | .ca7712 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca7712 (reviewExample "7670"))
  | .ca8853 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca8853 (reviewExample "8776"))
  | .ca6564 => interpretationOf library reconsiderWithHearingCode reconsiderWithHearingPlan
      .reconsiderWithHearing .reconsiderWithHearing reconsiderWithHearing_every_paragraph (.ca6564 (reviewExample "6481"))
  | .ca30266 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca30266 (changeExample "30201"))
  | .ca32303 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca32303 (changeExample "32271"))
  | .ca38444 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca38444 (changeExample "38411"))
  | .ca40094 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca40094 (changeExample "40071"))
  | .ca41088 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca41088 (changeExample "41070"))
  | .ca43304 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca43304 (changeExample "43201"))
  | .ca45304 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca45304 (changeExample "45201"))
  | .ca46354 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca46354 (changeExample "46201"))
  | .ca50117 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca50117 (changeExample "50113"))
  | .ca55084 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca55084 (changeExample "55061"))
  | .ca60353 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca60353 (changeExample "60310"))
  | .ca7711x5 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca7711x5 (changeExample "7670"))
  | .ca8852x5 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca8852x5 (changeExample "8776"))
  | .ca6563 => interpretationOf library modifyDeterminationCode modifyDeterminationPlan
      .modifyDetermination .modifyDetermination modifyDetermination_every_paragraph (.ca6563 (changeExample "6481"))
  | .ca30264 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca30264 (debtExample "30201"))
  | .ca32305 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca32305 (debtExample "32271"))
  | .ca38446 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca38446 (debtExample "38411"))
  | .ca40096 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca40096 (debtExample "40071"))
  | .ca41090 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca41090 (debtExample "41070"))
  | .ca43306 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca43306 (debtExample "43201"))
  | .ca45306 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca45306 (debtExample "45201"))
  | .ca46356 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca46356 (debtExample "46201"))
  | .ca50119 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca50119 (debtExample "50113"))
  | .ca55086 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca55086 (debtExample "55061"))
  | .ca60355 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca60355 (debtExample "60310"))
  | .ca7713 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca7713 (debtExample "7670"))
  | .ca8854 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca8854 (debtExample "8776"))
  | .ca6565 => interpretationOf library balanceWhenFinalCode balanceWhenFinalPlan
      .balanceWhenFinal .balanceWhenFinal balanceWhenFinal_every_paragraph (.ca6565 (debtExample "6481"))
  | .ca7715 => interpretationOf library fuelLedgerNoticeCode fuelLedgerNoticePlan
      .fuelLedgerNotice .fuelLedgerNotice fuelLedgerNotice_every_paragraph (.ca7715 ⟨true,4300,some 180,some 4120⟩)
  | .ca7716 => interpretationOf library fuelLedgerNoticeCode fuelLedgerNoticePlan
      .fuelLedgerNotice .fuelLedgerNotice fuelLedgerNotice_every_paragraph (.ca7716 ⟨true,4300,some 180,some 4120⟩)
  | .ca30281 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca30281 (defaultLateExample "30281"))
  | .ca32252 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca32252 (defaultLateExample "32252"))
  | .ca38451 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca38451 (defaultLateExample "38451"))
  | .ca40101 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca40101 (defaultLateExample "40101"))
  | .ca41095 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca41095 (defaultLateExample "41095"))
  | .ca43155 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca43155 (defaultLateExample "43155"))
  | .ca45153 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca45153 (defaultLateExample "45153"))
  | .ca46154 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca46154 (defaultLateExample "46154"))
  | .ca50112 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca50112 (defaultLateExample "50112"))
  | .ca55042 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca55042 (defaultLateExample "55042"))
  | .ca60207 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca60207 (defaultLateExample "60207"))
  | .ca7655 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca7655 (defaultLateExample "7655"))
  | .ca8876 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca8876 (defaultLateExample "8876"))
  | .ca6591 => interpretationOf library periodDelinquencyCode periodDelinquencyPlan
      .periodDelinquency .periodDelinquency periodDelinquency_every_paragraph (.ca6591 (defaultLateExample "6591"))
  | .ca43152x7 => interpretationOf library wasteInstallmentsCode wasteInstallmentsPlan
      .wasteInstallments .wasteInstallments wasteInstallments_every_paragraph (.ca43152x7 generationExample)
  | .ca43155x01 => interpretationOf library wasteInstallmentsCode wasteInstallmentsPlan
      .wasteInstallments .wasteInstallments wasteInstallments_every_paragraph (.ca43155x01 generationExample)

def catalog : List Code := [
  .ca30261, .ca32301, .ca38441, .ca40091, .ca41085,
  .ca43301, .ca45301, .ca46351, .ca50114, .ca55081,
  .ca60350, .ca7710, .ca8851, .ca6561, .ca30261x5,
  .ca32301x5, .ca38442, .ca40092, .ca41086, .ca43302,
  .ca45302, .ca46352, .ca50115, .ca55082, .ca60351,
  .ca7710x5, .ca8851x5, .ca6561x5, .ca30262, .ca32302,
  .ca38443, .ca40093, .ca41087, .ca43303, .ca45303,
  .ca46353, .ca50116, .ca55083, .ca60352, .ca7711,
  .ca8852, .ca6562, .ca30263, .ca32304, .ca38445,
  .ca40095, .ca41089, .ca43305, .ca45305, .ca46355,
  .ca50118, .ca55085, .ca60354, .ca7712, .ca8853,
  .ca6564, .ca30266, .ca32303, .ca38444, .ca40094,
  .ca41088, .ca43304, .ca45304, .ca46354, .ca50117,
  .ca55084, .ca60353, .ca7711x5, .ca8852x5, .ca6563,
  .ca30264, .ca32305, .ca38446, .ca40096, .ca41090,
  .ca43306, .ca45306, .ca46356, .ca50119, .ca55086,
  .ca60355, .ca7713, .ca8854, .ca6565, .ca7715,
  .ca7716, .ca30281, .ca32252, .ca38451, .ca40101,
  .ca41095, .ca43155, .ca45153, .ca46154, .ca50112,
  .ca55042, .ca60207, .ca7655, .ca8876, .ca6591,
  .ca43152x7, .ca43155x01]
end TaxLaw.StateProcedurePetitionForReviewLaw
