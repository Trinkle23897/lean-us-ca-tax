import TaxLaw.StateProcedureElectronicEarningsOrderRules
namespace TaxLaw.StateProcedureElectronicEarningsOrderLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def electronicEarningsOrderCode : ElectronicEarningsOrderQuestion → Code
  | .ca30354x6 .. => .ca30354x6
  | .ca38578 .. => .ca38578
  | .ca40169 .. => .ca40169
  | .ca41127x9 .. => .ca41127x9
  | .ca43450 .. => .ca43450
  | .ca45611 .. => .ca45611
  | .ca46467 .. => .ca46467
  | .ca50138x9 .. => .ca50138x9
  | .ca55212 .. => .ca55212
  | .ca60496 .. => .ca60496
  | .ca9036 .. => .ca9036
  | .ca19264 .. => .ca19264
  | .ca32387x1 .. => .ca32387x1

theorem electronicEarningsOrder_every_paragraph (x : ElectronicEarningsOrderQuestion) :
    coveredRows (electronicEarningsOrderPlan x) (electronicEarningsOrderCode x).words ∧
    consequence ⟨electronicEarningsOrderCode x,some true,.electronicEarningsOrder x⟩ = .effect (.electronicEarningsOrder (decidePlan (electronicEarningsOrderPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseEmergencyCode : ExciseEmergencyQuestion → Code
  | .ca30185x5 .. => .ca30185x5
  | .ca32253x5 .. => .ca32253x5
  | .ca38405x5 .. => .ca38405x5
  | .ca40065x5 .. => .ca40065x5
  | .ca41054x5 .. => .ca41054x5
  | .ca46153x5 .. => .ca46153x5
  | .ca50111x5 .. => .ca50111x5
  | .ca55041x5 .. => .ca55041x5
  | .ca60208x5 .. => .ca60208x5
  | .ca7656x5 .. => .ca7656x5
  | .ca8754x5 .. => .ca8754x5
  | .ca43154x5 .. => .ca43154x5
  | .ca45152x5 .. => .ca45152x5

theorem exciseEmergency_every_paragraph (x : ExciseEmergencyQuestion) :
    coveredRows (exciseEmergencyPlan x) (exciseEmergencyCode x).words ∧
    consequence ⟨exciseEmergencyCode x,some true,.exciseEmergency x⟩ = .effect (.exciseEmergency (decidePlan (exciseEmergencyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def improperTransferCode : ImproperTransferQuestion → Code
  | .ca30191 .. => .ca30191
  | .ca32261 .. => .ca32261
  | .ca40068 .. => .ca40068
  | .ca43171 .. => .ca43171
  | .ca45161 .. => .ca45161
  | .ca46161 .. => .ca46161
  | .ca50112x8 .. => .ca50112x8
  | .ca55051 .. => .ca55051
  | .ca60251 .. => .ca60251
  | .ca7659x91 .. => .ca7659x91
  | .ca8761 .. => .ca8761
  | .ca41061 .. => .ca41061

theorem improperTransfer_every_paragraph (x : ImproperTransferQuestion) :
    coveredRows (improperTransferPlan x) (improperTransferCode x).words ∧
    consequence ⟨improperTransferCode x,some true,.improperTransfer x⟩ = .effect (.improperTransfer (decidePlan (improperTransferPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseElectronicSignatureCode : ExciseElectronicSignatureQuestion → Code
  | .ca32263 .. => .ca32263
  | .ca40069x5 .. => .ca40069x5
  | .ca41063 .. => .ca41063
  | .ca45163 .. => .ca45163
  | .ca50112x10 .. => .ca50112x10
  | .ca55053 .. => .ca55053
  | .ca43173 .. => .ca43173
  | .ca46163 .. => .ca46163
  | .ca8763 .. => .ca8763
  | .ca30193 .. => .ca30193
  | .ca60253 .. => .ca60253
  | .ca7659x93 .. => .ca7659x93

theorem exciseElectronicSignature_every_paragraph (x : ExciseElectronicSignatureQuestion) :
    coveredRows (exciseElectronicSignaturePlan x) (exciseElectronicSignatureCode x).words ∧
    consequence ⟨exciseElectronicSignatureCode x,some true,.exciseElectronicSignature x⟩ = .effect (.exciseElectronicSignature (decidePlan (exciseElectronicSignaturePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def excisePreparerConductCode : ExcisePreparerConductQuestion → Code
  | .ca40176 .. => .ca40176
  | .ca41132 .. => .ca41132
  | .ca43506 .. => .ca43506
  | .ca45855x5 .. => .ca45855x5
  | .ca46606 .. => .ca46606
  | .ca50155x5 .. => .ca50155x5
  | .ca60609x5 .. => .ca60609x5
  | .ca8257 .. => .ca8257
  | .ca9255x2 .. => .ca9255x2
  | .ca32455x5 .. => .ca32455x5
  | .ca38707 .. => .ca38707
  | .ca11656 .. => .ca11656
  | .ca30455x5 .. => .ca30455x5
  | .ca55305 .. => .ca55305

theorem excisePreparerConduct_every_paragraph (x : ExcisePreparerConductQuestion) :
    coveredRows (excisePreparerConductPlan x) (excisePreparerConductCode x).words ∧
    consequence ⟨excisePreparerConductCode x,some true,.excisePreparerConduct x⟩ = .effect (.excisePreparerConduct (decidePlan (excisePreparerConductPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseCertificateCode : ExciseCertificateQuestion → Code
  | .ca30456 .. => .ca30456
  | .ca32456 .. => .ca32456
  | .ca43504 .. => .ca43504
  | .ca45854 .. => .ca45854
  | .ca46605 .. => .ca46605
  | .ca55304 .. => .ca55304
  | .ca60610 .. => .ca60610
  | .ca8256 .. => .ca8256
  | .ca9257 .. => .ca9257
  | .ca50155 .. => .ca50155

theorem exciseCertificate_every_paragraph (x : ExciseCertificateQuestion) :
    coveredRows (exciseCertificatePlan x) (exciseCertificateCode x).words ∧
    consequence ⟨exciseCertificateCode x,some true,.exciseCertificate x⟩ = .effect (.exciseCertificate (decidePlan (exciseCertificatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseDeficiencyServiceCode : ExciseDeficiencyServiceQuestion → Code
  | .ca30265 .. => .ca30265
  | .ca38434 .. => .ca38434
  | .ca38447 .. => .ca38447
  | .ca40097 .. => .ca40097
  | .ca41091 .. => .ca41091
  | .ca8855 .. => .ca8855
  | .ca30244 .. => .ca30244
  | .ca60340 .. => .ca60340
  | .ca8829 .. => .ca8829

theorem exciseDeficiencyService_every_paragraph (x : ExciseDeficiencyServiceQuestion) :
    coveredRows (exciseDeficiencyServicePlan x) (exciseDeficiencyServiceCode x).words ∧
    consequence ⟨exciseDeficiencyServiceCode x,some true,.exciseDeficiencyService x⟩ = .effect (.exciseDeficiencyService (decidePlan (exciseDeficiencyServicePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseEstimateNoticeCode : ExciseEstimateNoticeQuestion → Code
  | .ca38425 .. => .ca38425
  | .ca40085 .. => .ca40085
  | .ca41084 .. => .ca41084
  | .ca30225 .. => .ca30225
  | .ca46255 .. => .ca46255
  | .ca8805 .. => .ca8805
  | .ca60304 .. => .ca60304
  | .ca7663 .. => .ca7663

theorem exciseEstimateNotice_every_paragraph (x : ExciseEstimateNoticeQuestion) :
    coveredRows (exciseEstimateNoticePlan x) (exciseEstimateNoticeCode x).words ∧
    consequence ⟨exciseEstimateNoticeCode x,some true,.exciseEstimateNotice x⟩ = .effect (.exciseEstimateNotice (decidePlan (exciseEstimateNoticePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseAgreementCode : ExciseAgreementQuestion → Code
  | .ca30354 .. => .ca30354
  | .ca32389 .. => .ca32389
  | .ca43448 .. => .ca43448
  | .ca60493 .. => .ca60493
  | .ca9033 .. => .ca9033
  | .ca11253 .. => .ca11253
  | .ca38504 .. => .ca38504
  | .ca40167 .. => .ca40167
  | .ca41127x6 .. => .ca41127x6
  | .ca45609 .. => .ca45609
  | .ca46464 .. => .ca46464
  | .ca50138x6 .. => .ca50138x6
  | .ca55209 .. => .ca55209

theorem exciseAgreement_every_paragraph (x : ExciseAgreementQuestion) :
    coveredRows (exciseAgreementPlan x) (exciseAgreementCode x).words ∧
    consequence ⟨exciseAgreementCode x,some true,.exciseAgreement x⟩ = .effect (.exciseAgreement (decidePlan (exciseAgreementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseRestoreCode : ExciseRestoreQuestion → Code
  | .ca32472x1 .. => .ca32472x1
  | .ca40212x5 .. => .ca40212x5
  | .ca43523x5 .. => .ca43523x5
  | .ca45868x5 .. => .ca45868x5
  | .ca60632x1 .. => .ca60632x1
  | .ca9272x1 .. => .ca9272x1
  | .ca46623x5 .. => .ca46623x5
  | .ca50156x17 .. => .ca50156x17
  | .ca55333x5 .. => .ca55333x5
  | .ca11254 .. => .ca11254
  | .ca38505 .. => .ca38505
  | .ca30459x2A .. => .ca30459x2A
  | .ca41172x5 .. => .ca41172x5

theorem exciseRestore_every_paragraph (x : ExciseRestoreQuestion) :
    coveredRows (exciseRestorePlan x) (exciseRestoreCode x).words ∧
    consequence ⟨exciseRestoreCode x,some true,.exciseRestore x⟩ = .effect (.exciseRestore (decidePlan (exciseRestorePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30354x6 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca30354x6 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca38578 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca38578 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca40169 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca40169 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca41127x9 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca41127x9 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca43450 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca43450 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca45611 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca45611 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca46467 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca46467 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca50138x9 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca50138x9 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca55212 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca55212 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca60496 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca60496 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca9036 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca9036 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca19264 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca19264 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca32387x1 => interpretationOf library electronicEarningsOrderCode electronicEarningsOrderPlan
      .electronicEarningsOrder .electronicEarningsOrder electronicEarningsOrder_every_paragraph (.ca32387x1 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca30185x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca30185x5 (Procedure.spring true))
  | .ca32253x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca32253x5 (Procedure.spring true))
  | .ca38405x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca38405x5 (Procedure.spring true))
  | .ca40065x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca40065x5 (Procedure.spring true))
  | .ca41054x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca41054x5 (Procedure.spring true))
  | .ca46153x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca46153x5 (Procedure.spring true))
  | .ca50111x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca50111x5 (Procedure.spring true))
  | .ca55041x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca55041x5 (Procedure.spring true))
  | .ca60208x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca60208x5 (Procedure.spring true))
  | .ca7656x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca7656x5 (Procedure.spring true))
  | .ca8754x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca8754x5 (Procedure.spring true))
  | .ca43154x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca43154x5 (Procedure.spring true))
  | .ca45152x5 => interpretationOf library exciseEmergencyCode exciseEmergencyPlan
      .exciseEmergency .exciseEmergency exciseEmergency_every_paragraph (.ca45152x5 (Procedure.spring true))
  | .ca30191 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca30191 ⟨true,"30190(e)",⟨true,true,false,true,true⟩⟩)
  | .ca32261 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca32261 ⟨true,"32260(e)",⟨true,true,false,true,true⟩⟩)
  | .ca40068 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca40068 ⟨true,"40067(e)",⟨true,true,false,true,true⟩⟩)
  | .ca43171 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca43171 ⟨true,"43170(e)",⟨true,true,false,true,true⟩⟩)
  | .ca45161 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca45161 ⟨true,"45160(e)",⟨true,true,false,true,true⟩⟩)
  | .ca46161 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca46161 ⟨true,"46160(e)",⟨true,true,false,true,true⟩⟩)
  | .ca50112x8 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca50112x8 ⟨true,"50112.7(e)",⟨true,true,false,true,true⟩⟩)
  | .ca55051 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca55051 ⟨true,"55050(e)",⟨true,true,false,true,true⟩⟩)
  | .ca60251 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca60251 ⟨true,"60250(e)",⟨true,true,false,true,true⟩⟩)
  | .ca7659x91 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca7659x91 ⟨true,"7659.9(e)",⟨true,true,false,true,true⟩⟩)
  | .ca8761 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca8761 ⟨true,"8760(e)",⟨true,true,false,true,true⟩⟩)
  | .ca41061 => interpretationOf library improperTransferCode improperTransferPlan
      .improperTransfer .improperTransfer improperTransfer_every_paragraph (.ca41061 ⟨true,"41060(e)",⟨true,true,false,true,true⟩⟩)
  | .ca32263 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca32263 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca40069x5 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca40069x5 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca41063 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca41063 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca45163 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca45163 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca50112x10 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca50112x10 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca55053 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca55053 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca43173 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca43173 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca46163 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca46163 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca8763 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca8763 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca30193 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca30193 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca60253 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca60253 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca7659x93 => interpretationOf library exciseElectronicSignatureCode exciseElectronicSignaturePlan
      .exciseElectronicSignature .exciseElectronicSignature exciseElectronicSignature_every_paragraph (.ca7659x93 ⟨true,true,true,true,true,false,false,false,false⟩)
  | .ca40176 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca40176 (secondaryUse 4))
  | .ca41132 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca41132 (secondaryUse 4))
  | .ca43506 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca43506 (secondaryUse 3))
  | .ca45855x5 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca45855x5 (secondaryUse 3))
  | .ca46606 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca46606 (secondaryUse 3))
  | .ca50155x5 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca50155x5 (secondaryUse 3))
  | .ca60609x5 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca60609x5 (secondaryUse 6))
  | .ca8257 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca8257 (secondaryUse 5))
  | .ca9255x2 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca9255x2 (secondaryUse 4))
  | .ca32455x5 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca32455x5 (secondaryUse 6))
  | .ca38707 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca38707 (secondaryUse 5))
  | .ca11656 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca11656 (secondaryUse 2))
  | .ca30455x5 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca30455x5 (secondaryUse 4))
  | .ca55305 => interpretationOf library excisePreparerConductCode excisePreparerConductPlan
      .excisePreparerConduct .excisePreparerConduct excisePreparerConduct_every_paragraph (.ca55305 (secondaryUse 3))
  | .ca30456 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca30456 ⟨true,true,true,true,true,false⟩)
  | .ca32456 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca32456 ⟨true,true,true,true,true,false⟩)
  | .ca43504 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca43504 ⟨true,true,true,true,true,false⟩)
  | .ca45854 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca45854 ⟨true,true,true,true,true,false⟩)
  | .ca46605 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca46605 ⟨true,true,true,true,true,false⟩)
  | .ca55304 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca55304 ⟨true,true,true,true,true,false⟩)
  | .ca60610 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca60610 ⟨true,true,true,true,true,false⟩)
  | .ca8256 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca8256 ⟨true,true,true,true,true,false⟩)
  | .ca9257 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca9257 ⟨true,true,true,true,true,false⟩)
  | .ca50155 => interpretationOf library exciseCertificateCode exciseCertificatePlan
      .exciseCertificate .exciseCertificate exciseCertificate_every_paragraph (.ca50155 ⟨true,true,true,true,true,false⟩)
  | .ca30265 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca30265 true)
  | .ca38434 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca38434 true)
  | .ca38447 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca38447 true)
  | .ca40097 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca40097 true)
  | .ca41091 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca41091 true)
  | .ca8855 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca8855 true)
  | .ca30244 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca30244 true)
  | .ca60340 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca60340 true)
  | .ca8829 => interpretationOf library exciseDeficiencyServiceCode exciseDeficiencyServicePlan
      .exciseDeficiencyService .exciseDeficiencyService exciseDeficiencyService_every_paragraph (.ca8829 true)
  | .ca38425 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca38425 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca40085 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca40085 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca41084 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca41084 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca30225 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca30225 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca46255 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca46255 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca8805 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca8805 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca60304 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca60304 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca7663 => interpretationOf library exciseEstimateNoticeCode exciseEstimateNoticePlan
      .exciseEstimateNotice .exciseEstimateNotice exciseEstimateNotice_every_paragraph (.ca7663 ⟨true,true,true,[.estimate,.tax,.penalty]⟩)
  | .ca30354 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca30354 signedAfterBill)
  | .ca32389 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca32389 signedAfterBill)
  | .ca43448 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca43448 signedAfterBill)
  | .ca60493 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca60493 signedAfterBill)
  | .ca9033 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca9033 signedAfterBill)
  | .ca11253 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca11253 signedAfterBill)
  | .ca38504 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca38504 signedAfterBill)
  | .ca40167 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca40167 signedAfterBill)
  | .ca41127x6 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca41127x6 signedAfterBill)
  | .ca45609 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca45609 signedAfterBill)
  | .ca46464 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca46464 signedAfterBill)
  | .ca50138x6 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca50138x6 signedAfterBill)
  | .ca55209 => interpretationOf library exciseAgreementCode exciseAgreementPlan
      .exciseAgreement .exciseAgreement exciseAgreement_every_paragraph (.ca55209 signedAfterBill)
  | .ca32472x1 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca32472x1 facilitatingReturn)
  | .ca40212x5 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca40212x5 facilitatingReturn)
  | .ca43523x5 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca43523x5 facilitatingReturn)
  | .ca45868x5 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca45868x5 facilitatingReturn)
  | .ca60632x1 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca60632x1 facilitatingReturn)
  | .ca9272x1 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca9272x1 facilitatingReturn)
  | .ca46623x5 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca46623x5 facilitatingReturn)
  | .ca50156x17 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca50156x17 facilitatingReturn)
  | .ca55333x5 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca55333x5 facilitatingReturn)
  | .ca11254 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca11254 facilitatingReturn)
  | .ca38505 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca38505 facilitatingReturn)
  | .ca30459x2A => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca30459x2A facilitatingReturn)
  | .ca41172x5 => interpretationOf library exciseRestoreCode exciseRestorePlan
      .exciseRestore .exciseRestore exciseRestore_every_paragraph (.ca41172x5 facilitatingReturn)

def catalog : List Code := [
  .ca30354x6, .ca38578, .ca40169, .ca41127x9, .ca43450,
  .ca45611, .ca46467, .ca50138x9, .ca55212, .ca60496,
  .ca9036, .ca19264, .ca32387x1, .ca30185x5, .ca32253x5,
  .ca38405x5, .ca40065x5, .ca41054x5, .ca46153x5, .ca50111x5,
  .ca55041x5, .ca60208x5, .ca7656x5, .ca8754x5, .ca43154x5,
  .ca45152x5, .ca30191, .ca32261, .ca40068, .ca43171,
  .ca45161, .ca46161, .ca50112x8, .ca55051, .ca60251,
  .ca7659x91, .ca8761, .ca41061, .ca32263, .ca40069x5,
  .ca41063, .ca45163, .ca50112x10, .ca55053, .ca43173,
  .ca46163, .ca8763, .ca30193, .ca60253, .ca7659x93,
  .ca40176, .ca41132, .ca43506, .ca45855x5, .ca46606,
  .ca50155x5, .ca60609x5, .ca8257, .ca9255x2, .ca32455x5,
  .ca38707, .ca11656, .ca30455x5, .ca55305, .ca30456,
  .ca32456, .ca43504, .ca45854, .ca46605, .ca55304,
  .ca60610, .ca8256, .ca9257, .ca50155, .ca30265,
  .ca38434, .ca38447, .ca40097, .ca41091, .ca8855,
  .ca30244, .ca60340, .ca8829, .ca38425, .ca40085,
  .ca41084, .ca30225, .ca46255, .ca8805, .ca60304,
  .ca7663, .ca30354, .ca32389, .ca43448, .ca60493,
  .ca9033, .ca11253, .ca38504, .ca40167, .ca41127x6,
  .ca45609, .ca46464, .ca50138x6, .ca55209, .ca32472x1,
  .ca40212x5, .ca43523x5, .ca45868x5, .ca60632x1, .ca9272x1,
  .ca46623x5, .ca50156x17, .ca55333x5, .ca11254, .ca38505,
  .ca30459x2A, .ca41172x5]
end TaxLaw.StateProcedureElectronicEarningsOrderLaw
