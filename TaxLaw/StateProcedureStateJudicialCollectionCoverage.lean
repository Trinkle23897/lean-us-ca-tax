import TaxLaw.StateProcedureStateJudicialCollectionRules
namespace TaxLaw.StateProcedureStateJudicialCollectionLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def stateJudicialCollectionCode : StateJudicialCollectionQuestion → Code
  | .ca11471 .. => .ca11471
  | .ca19371 .. => .ca19371
  | .ca19375 .. => .ca19375
  | .ca30301 .. => .ca30301
  | .ca32351 .. => .ca32351
  | .ca38511 .. => .ca38511
  | .ca40141 .. => .ca40141
  | .ca41115 .. => .ca41115
  | .ca43401 .. => .ca43401
  | .ca45401 .. => .ca45401
  | .ca46411 .. => .ca46411
  | .ca50121 .. => .ca50121
  | .ca55121 .. => .ca55121
  | .ca60421 .. => .ca60421
  | .ca6711 .. => .ca6711
  | .ca7861 .. => .ca7861
  | .ca7862 .. => .ca7862
  | .ca7863 .. => .ca7863
  | .ca8971 .. => .ca8971

theorem stateJudicialCollection_every_paragraph (x : StateJudicialCollectionQuestion) :
    coveredRows (stateJudicialCollectionPlan x) (stateJudicialCollectionCode x).words ∧
    consequence ⟨stateJudicialCollectionCode x,some true,.stateJudicialCollection x⟩ = .effect (.stateJudicialCollection (decidePlan (stateJudicialCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def prosecuteStateActionCode : ProsecuteStateActionQuestion → Code
  | .ca11472 .. => .ca11472
  | .ca38512 .. => .ca38512
  | .ca38622 .. => .ca38622
  | .ca38623 .. => .ca38623
  | .ca40142 .. => .ca40142
  | .ca41116 .. => .ca41116
  | .ca6712 .. => .ca6712
  | .ca6962 .. => .ca6962
  | .ca6963 .. => .ca6963
  | .ca19372 .. => .ca19372
  | .ca19412 .. => .ca19412
  | .ca19413 .. => .ca19413

theorem prosecuteStateAction_every_paragraph (x : ProsecuteStateActionQuestion) :
    coveredRows (prosecuteStateActionPlan x) (prosecuteStateActionCode x).words ∧
    consequence ⟨prosecuteStateActionCode x,some true,.prosecuteStateAction x⟩ = .effect (.prosecuteStateAction (decidePlan (prosecuteStateActionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def attachmentAndCertificateCode : AttachmentAndCertificateQuestion → Code
  | .ca11473 .. => .ca11473
  | .ca11474 .. => .ca11474
  | .ca19373 .. => .ca19373
  | .ca19374 .. => .ca19374
  | .ca30302 .. => .ca30302
  | .ca30303 .. => .ca30303
  | .ca38513 .. => .ca38513
  | .ca38514 .. => .ca38514
  | .ca40143 .. => .ca40143
  | .ca40144 .. => .ca40144
  | .ca41117 .. => .ca41117
  | .ca41118 .. => .ca41118
  | .ca60422 .. => .ca60422
  | .ca60423 .. => .ca60423
  | .ca6713 .. => .ca6713
  | .ca6714 .. => .ca6714
  | .ca7864 .. => .ca7864
  | .ca7865 .. => .ca7865
  | .ca8972 .. => .ca8972
  | .ca8973 .. => .ca8973
  | .ca32352 .. => .ca32352
  | .ca43402 .. => .ca43402
  | .ca45402 .. => .ca45402
  | .ca46412 .. => .ca46412
  | .ca50122 .. => .ca50122
  | .ca55122 .. => .ca55122

theorem attachmentAndCertificate_every_paragraph (x : AttachmentAndCertificateQuestion) :
    coveredRows (attachmentAndCertificatePlan x) (attachmentAndCertificateCode x).words ∧
    consequence ⟨attachmentAndCertificateCode x,some true,.attachmentAndCertificate x⟩ = .effect (.attachmentAndCertificate (decidePlan (attachmentAndCertificatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def useTaxSummonsCode : UseTaxSummonsQuestion → Code
  | .ca6715 .. => .ca6715

theorem useTaxSummons_every_paragraph (x : UseTaxSummonsQuestion) :
    coveredRows (useTaxSummonsPlan x) (useTaxSummonsCode x).words ∧
    consequence ⟨useTaxSummonsCode x,some true,.useTaxSummons x⟩ = .effect (.useTaxSummons (decidePlan (useTaxSummonsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cumulativeTaxRemediesCode : CumulativeTaxRemediesQuestion → Code
  | .ca11531 .. => .ca11531
  | .ca19251 .. => .ca19251
  | .ca30351 .. => .ca30351
  | .ca32385 .. => .ca32385
  | .ca38572 .. => .ca38572
  | .ca43445 .. => .ca43445
  | .ca45606 .. => .ca45606
  | .ca46461 .. => .ca46461
  | .ca50137 .. => .ca50137
  | .ca55206 .. => .ca55206
  | .ca60491 .. => .ca60491
  | .ca6827 .. => .ca6827
  | .ca7982 .. => .ca7982
  | .ca9031 .. => .ca9031
  | .ca11532 .. => .ca11532
  | .ca19252 .. => .ca19252
  | .ca30352 .. => .ca30352
  | .ca38573 .. => .ca38573
  | .ca6828 .. => .ca6828

theorem cumulativeTaxRemedies_every_paragraph (x : CumulativeTaxRemediesQuestion) :
    coveredRows (cumulativeTaxRemediesPlan x) (cumulativeTaxRemediesCode x).words ∧
    consequence ⟨cumulativeTaxRemediesCode x,some true,.cumulativeTaxRemedies x⟩ = .effect (.cumulativeTaxRemedies (decidePlan (cumulativeTaxRemediesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseRegulationCode : ExciseRegulationQuestion → Code
  | .ca11651 .. => .ca11651
  | .ca30451 .. => .ca30451
  | .ca32451 .. => .ca32451
  | .ca38701 .. => .ca38701
  | .ca40171 .. => .ca40171
  | .ca41128 .. => .ca41128
  | .ca43501 .. => .ca43501
  | .ca45851 .. => .ca45851
  | .ca46601 .. => .ca46601
  | .ca55301 .. => .ca55301
  | .ca60601 .. => .ca60601
  | .ca7051 .. => .ca7051
  | .ca8251 .. => .ca8251
  | .ca9251 .. => .ca9251

theorem exciseRegulation_every_paragraph (x : ExciseRegulationQuestion) :
    coveredRows (exciseRegulationPlan x) (exciseRegulationCode x).words ∧
    consequence ⟨exciseRegulationCode x,some true,.exciseRegulation x⟩ = .effect (.exciseRegulation (decidePlan (exciseRegulationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseTaxStaffCode : ExciseTaxStaffQuestion → Code
  | .ca30452 .. => .ca30452
  | .ca32454 .. => .ca32454
  | .ca38702 .. => .ca38702
  | .ca43503 .. => .ca43503
  | .ca45853 .. => .ca45853
  | .ca46604 .. => .ca46604
  | .ca50154 .. => .ca50154
  | .ca55303 .. => .ca55303
  | .ca7052 .. => .ca7052
  | .ca9252 .. => .ca9252

theorem exciseTaxStaff_every_paragraph (x : ExciseTaxStaffQuestion) :
    coveredRows (exciseTaxStaffPlan x) (exciseTaxStaffCode x).words ∧
    consequence ⟨exciseTaxStaffCode x,some true,.exciseTaxStaff x⟩ = .effect (.exciseTaxStaff (decidePlan (exciseTaxStaffPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateDebtAgreementCode : StateDebtAgreementQuestion → Code
  | .ca19376 .. => .ca19376
  | .ca19377 .. => .ca19377
  | .ca19377x5 .. => .ca19377x5
  | .ca19291 .. => .ca19291
  | .ca38575 .. => .ca38575
  | .ca6830 .. => .ca6830
  | .ca6835 .. => .ca6835
  | .ca6850 .. => .ca6850

theorem stateDebtAgreement_every_paragraph (x : StateDebtAgreementQuestion) :
    coveredRows (stateDebtAgreementPlan x) (stateDebtAgreementCode x).words ∧
    consequence ⟨stateDebtAgreementCode x,some true,.stateDebtAgreement x⟩ = .effect (.stateDebtAgreement (decidePlan (stateDebtAgreementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca11471 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca11471 agedSuit)
  | .ca19371 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca19371 ⟨agedSuit,"11",⟨2020,1,2⟩,⟨2020,1,1⟩,none⟩)
  | .ca19375 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca19375 agedSuit)
  | .ca30301 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca30301 agedSuit)
  | .ca32351 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca32351 agedSuit)
  | .ca38511 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca38511 agedSuit)
  | .ca40141 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca40141 agedSuit)
  | .ca41115 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca41115 agedSuit)
  | .ca43401 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca43401 agedSuit)
  | .ca45401 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca45401 agedSuit)
  | .ca46411 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca46411 agedSuit)
  | .ca50121 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca50121 agedSuit)
  | .ca55121 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca55121 agedSuit)
  | .ca60421 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca60421 agedSuit)
  | .ca6711 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca6711 agedSuit)
  | .ca7861 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca7861 agedSuit)
  | .ca7862 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca7862 agedSuit)
  | .ca7863 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca7863 agedSuit)
  | .ca8971 => interpretationOf library stateJudicialCollectionCode stateJudicialCollectionPlan
      .stateJudicialCollection .stateJudicialCollection stateJudicialCollection_every_paragraph (.ca8971 agedSuit)
  | .ca11472 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca11472 ⟨true,"11471",true,false,true⟩)
  | .ca38512 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca38512 ⟨true,"38511",true,false,true⟩)
  | .ca38622 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca38622 ⟨true,"38621",true,false,true⟩)
  | .ca38623 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca38623 ⟨true,"38621",true,false,true⟩)
  | .ca40142 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca40142 ⟨true,"40141",true,false,true⟩)
  | .ca41116 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca41116 ⟨true,"41115",true,false,true⟩)
  | .ca6712 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca6712 ⟨true,"6711",true,false,true⟩)
  | .ca6962 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca6962 ⟨true,"6961",true,false,true⟩)
  | .ca6963 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca6963 ⟨true,"6961",true,false,true⟩)
  | .ca19372 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca19372 ⟨true,"19371",true,false,true⟩)
  | .ca19412 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca19412 ⟨true,"19411",true,false,true⟩)
  | .ca19413 => interpretationOf library prosecuteStateActionCode prosecuteStateActionPlan
      .prosecuteStateAction .prosecuteStateAction prosecuteStateAction_every_paragraph (.ca19413 ⟨true,"19411",true,false,true⟩)
  | .ca11473 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca11473 (interimCase "11471"))
  | .ca11474 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca11474 (interimCase "11471"))
  | .ca19373 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca19373 (interimCase "19371"))
  | .ca19374 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca19374 (interimCase "19371"))
  | .ca30302 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca30302 (interimCase "30301"))
  | .ca30303 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca30303 (interimCase "30301"))
  | .ca38513 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca38513 (interimCase "38511"))
  | .ca38514 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca38514 (interimCase "38511"))
  | .ca40143 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca40143 (interimCase "40141"))
  | .ca40144 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca40144 (interimCase "40141"))
  | .ca41117 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca41117 (interimCase "41115"))
  | .ca41118 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca41118 (interimCase "41115"))
  | .ca60422 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca60422 (interimCase "60421"))
  | .ca60423 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca60423 (interimCase "60421"))
  | .ca6713 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca6713 (interimCase "6711"))
  | .ca6714 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca6714 (interimCase "6711"))
  | .ca7864 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca7864 (interimCase "7862"))
  | .ca7865 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca7865 (interimCase "7862"))
  | .ca8972 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca8972 (interimCase "8971"))
  | .ca8973 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca8973 (interimCase "8971"))
  | .ca32352 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca32352 (interimCase "32351"))
  | .ca43402 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca43402 (interimCase "43401"))
  | .ca45402 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca45402 (interimCase "45401"))
  | .ca46412 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca46412 (interimCase "46411"))
  | .ca50122 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca50122 (interimCase "50121"))
  | .ca55122 => interpretationOf library attachmentAndCertificateCode attachmentAndCertificatePlan
      .attachmentAndCertificate .attachmentAndCertificate attachmentAndCertificate_every_paragraph (.ca55122 (interimCase "55121"))
  | .ca6715 => interpretationOf library useTaxSummonsCode useTaxSummonsPlan
      .useTaxSummons .useTaxSummons useTaxSummons_every_paragraph (.ca6715 ⟨true,true,false,true,true,true,true,false,true⟩)
  | .ca11531 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca11531 ⟨true,.board,["lien"]⟩)
  | .ca19251 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca19251 ⟨true,.franchiseBoard,["lien"]⟩)
  | .ca30351 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca30351 ⟨true,.board,["lien"]⟩)
  | .ca32385 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca32385 ⟨true,.board,["lien"]⟩)
  | .ca38572 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca38572 ⟨true,.board,["lien"]⟩)
  | .ca43445 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca43445 ⟨true,.board,["lien"]⟩)
  | .ca45606 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca45606 ⟨true,.board,["lien"]⟩)
  | .ca46461 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca46461 ⟨true,.board,["lien"]⟩)
  | .ca50137 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca50137 ⟨true,.board,["lien"]⟩)
  | .ca55206 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca55206 ⟨true,.board,["lien"]⟩)
  | .ca60491 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca60491 ⟨true,.board,["lien"]⟩)
  | .ca6827 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca6827 ⟨true,.board,["lien"]⟩)
  | .ca7982 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca7982 ⟨true,.controller,["lien"]⟩)
  | .ca9031 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca9031 ⟨true,.board,["lien"]⟩)
  | .ca11532 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca11532 ⟨true,.board,[]⟩)
  | .ca19252 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca19252 ⟨true,.franchiseBoard,[]⟩)
  | .ca30352 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca30352 ⟨true,.board,[]⟩)
  | .ca38573 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca38573 ⟨true,.board,[]⟩)
  | .ca6828 => interpretationOf library cumulativeTaxRemediesCode cumulativeTaxRemediesPlan
      .cumulativeTaxRemedies .cumulativeTaxRemedies cumulativeTaxRemedies_every_paragraph (.ca6828 ⟨true,.board,[]⟩)
  | .ca11651 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca11651 ⟨.board,.administer,false,true,false,true⟩)
  | .ca30451 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca30451 ⟨.board,.administer,false,true,false,true⟩)
  | .ca32451 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca32451 ⟨.board,.administer,false,true,false,true⟩)
  | .ca38701 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca38701 ⟨.board,.administer,false,true,false,true⟩)
  | .ca40171 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca40171 ⟨.board,.administer,false,true,false,true⟩)
  | .ca41128 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca41128 ⟨.board,.administer,false,true,false,true⟩)
  | .ca43501 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca43501 ⟨.board,.administer,false,true,false,true⟩)
  | .ca45851 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca45851 ⟨.board,.administer,false,true,false,true⟩)
  | .ca46601 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca46601 ⟨.board,.administer,false,true,false,true⟩)
  | .ca55301 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca55301 ⟨.board,.administer,false,true,false,true⟩)
  | .ca60601 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca60601 ⟨.board,.administer,false,true,false,true⟩)
  | .ca7051 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca7051 ⟨.board,.administer,false,true,false,true⟩)
  | .ca8251 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca8251 ⟨.board,.administer,false,true,false,true⟩)
  | .ca9251 => interpretationOf library exciseRegulationCode exciseRegulationPlan
      .exciseRegulation .exciseRegulation exciseRegulation_every_paragraph (.ca9251 ⟨.board,.administer,false,true,false,true⟩)
  | .ca30452 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca30452 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca32454 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca32454 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca38702 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca38702 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca43503 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca43503 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca45853 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca45853 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca46604 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca46604 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca50154 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca50154 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca55303 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca55303 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca7052 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca7052 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca9252 => interpretationOf library exciseTaxStaffCode exciseTaxStaffPlan
      .exciseTaxStaff .exciseTaxStaff exciseTaxStaff_every_paragraph (.ca9252 ⟨.appraiser,false,true,.prescribeRegulations⟩)
  | .ca19376 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca19376 contractExample)
  | .ca19377 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca19377 contractExample)
  | .ca19377x5 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca19377x5 contractExample)
  | .ca19291 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca19291 inboundExample)
  | .ca38575 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca38575 contractExample)
  | .ca6830 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca6830 contractExample)
  | .ca6835 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca6835 contractExample)
  | .ca6850 => interpretationOf library stateDebtAgreementCode stateDebtAgreementPlan
      .stateDebtAgreement .stateDebtAgreement stateDebtAgreement_every_paragraph (.ca6850 inboundExample)

def catalog : List Code := [
  .ca11471, .ca19371, .ca19375, .ca30301, .ca32351,
  .ca38511, .ca40141, .ca41115, .ca43401, .ca45401,
  .ca46411, .ca50121, .ca55121, .ca60421, .ca6711,
  .ca7861, .ca7862, .ca7863, .ca8971, .ca11472,
  .ca38512, .ca38622, .ca38623, .ca40142, .ca41116,
  .ca6712, .ca6962, .ca6963, .ca19372, .ca19412,
  .ca19413, .ca11473, .ca11474, .ca19373, .ca19374,
  .ca30302, .ca30303, .ca38513, .ca38514, .ca40143,
  .ca40144, .ca41117, .ca41118, .ca60422, .ca60423,
  .ca6713, .ca6714, .ca7864, .ca7865, .ca8972,
  .ca8973, .ca32352, .ca43402, .ca45402, .ca46412,
  .ca50122, .ca55122, .ca6715, .ca11531, .ca19251,
  .ca30351, .ca32385, .ca38572, .ca43445, .ca45606,
  .ca46461, .ca50137, .ca55206, .ca60491, .ca6827,
  .ca7982, .ca9031, .ca11532, .ca19252, .ca30352,
  .ca38573, .ca6828, .ca11651, .ca30451, .ca32451,
  .ca38701, .ca40171, .ca41128, .ca43501, .ca45851,
  .ca46601, .ca55301, .ca60601, .ca7051, .ca8251,
  .ca9251, .ca30452, .ca32454, .ca38702, .ca43503,
  .ca45853, .ca46604, .ca50154, .ca55303, .ca7052,
  .ca9252, .ca19376, .ca19377, .ca19377x5, .ca19291,
  .ca38575, .ca6830, .ca6835, .ca6850]
end TaxLaw.StateProcedureStateJudicialCollectionLaw
