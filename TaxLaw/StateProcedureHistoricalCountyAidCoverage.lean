import TaxLaw.StateProcedureHistoricalCountyAidRules
namespace TaxLaw.StateProcedureHistoricalCountyAidLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def historicalCountyAidCode : HistoricalCountyAidQuestion → Code
  | .ca195x92 .. => .ca195x92
  | .ca195x94 .. => .ca195x94
  | .ca195x95 .. => .ca195x95
  | .ca195x97 .. => .ca195x97
  | .ca195x98 .. => .ca195x98
  | .ca195x100 .. => .ca195x100
  | .ca195x101 .. => .ca195x101
  | .ca195x103 .. => .ca195x103
  | .ca195x104 .. => .ca195x104
  | .ca195x106 .. => .ca195x106
  | .ca195x107 .. => .ca195x107
  | .ca195x109 .. => .ca195x109
  | .ca195x110 .. => .ca195x110
  | .ca195x112 .. => .ca195x112
  | .ca195x116 .. => .ca195x116
  | .ca195x118 .. => .ca195x118
  | .ca195x120 .. => .ca195x120
  | .ca195x122 .. => .ca195x122
  | .ca195x123 .. => .ca195x123
  | .ca195x125 .. => .ca195x125
  | .ca195x128 .. => .ca195x128
  | .ca195x130 .. => .ca195x130
  | .ca195x131 .. => .ca195x131
  | .ca195x133 .. => .ca195x133
  | .ca195x134 .. => .ca195x134
  | .ca195x136 .. => .ca195x136
  | .ca195x137 .. => .ca195x137
  | .ca195x139 .. => .ca195x139
  | .ca195x140 .. => .ca195x140
  | .ca195x142 .. => .ca195x142
  | .ca195x143 .. => .ca195x143
  | .ca195x145 .. => .ca195x145
  | .ca195x164 .. => .ca195x164
  | .ca195x166 .. => .ca195x166
  | .ca195x167 .. => .ca195x167
  | .ca195x169 .. => .ca195x169
  | .ca195x170 .. => .ca195x170
  | .ca195x172 .. => .ca195x172
  | .ca195x176 .. => .ca195x176
  | .ca195x178 .. => .ca195x178
  | .ca196x4 .. => .ca196x4
  | .ca196x6 .. => .ca196x6

theorem historicalCountyAid_every_paragraph (x : HistoricalCountyAidQuestion) :
    coveredRows (historicalCountyAidPlan x) (historicalCountyAidCode x).words ∧
    consequence ⟨historicalCountyAidCode x,some true,.historicalCountyAid x⟩ = .effect (.historicalCountyAid (decidePlan (historicalCountyAidPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def disasterInstallmentCode : DisasterInstallmentQuestion → Code
  | .ca194 .. => .ca194
  | .ca194x1 .. => .ca194x1
  | .ca197 .. => .ca197
  | .ca197x1 .. => .ca197x1

theorem disasterInstallment_every_paragraph (x : DisasterInstallmentQuestion) :
    coveredRows (disasterInstallmentPlan x) (disasterInstallmentCode x).words ∧
    consequence ⟨disasterInstallmentCode x,some true,.disasterInstallment x⟩ = .effect (.disasterInstallment (decidePlan (disasterInstallmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def tradingSpouseCode : TradingSpouseQuestion → Code
  | .ca11408x5 .. => .ca11408x5
  | .ca30285 .. => .ca30285
  | .ca32258 .. => .ca32258
  | .ca38454x5 .. => .ca38454x5
  | .ca40105 .. => .ca40105
  | .ca41099 .. => .ca41099
  | .ca43159x1 .. => .ca43159x1
  | .ca43159x2 .. => .ca43159x2
  | .ca45158 .. => .ca45158
  | .ca46159 .. => .ca46159
  | .ca50112x6 .. => .ca50112x6
  | .ca55045x1 .. => .ca55045x1
  | .ca60210x5 .. => .ca60210x5
  | .ca6456 .. => .ca6456
  | .ca7657x5 .. => .ca7657x5
  | .ca8880 .. => .ca8880

theorem tradingSpouse_every_paragraph (x : TradingSpouseQuestion) :
    coveredRows (tradingSpousePlan x) (tradingSpouseCode x).words ∧
    consequence ⟨tradingSpouseCode x,some true,.tradingSpouse x⟩ = .effect (.tradingSpouse (decidePlan (tradingSpousePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def unremittedWageLeviesCode : UnremittedWageLeviesQuestion → Code
  | .ca11453 .. => .ca11453
  | .ca30316 .. => .ca30316
  | .ca32387x5 .. => .ca32387x5
  | .ca38503x5 .. => .ca38503x5
  | .ca40156 .. => .ca40156
  | .ca41123x6 .. => .ca41123x6
  | .ca43444x3 .. => .ca43444x3
  | .ca45605x5 .. => .ca45605x5
  | .ca46407 .. => .ca46407
  | .ca50136x5 .. => .ca50136x5
  | .ca55205x5 .. => .ca55205x5
  | .ca60408 .. => .ca60408
  | .ca6704 .. => .ca6704
  | .ca8958 .. => .ca8958

theorem unremittedWageLevies_every_paragraph (x : UnremittedWageLeviesQuestion) :
    coveredRows (unremittedWageLeviesPlan x) (unremittedWageLeviesCode x).words ∧
    consequence ⟨unremittedWageLeviesCode x,some true,.unremittedWageLevies x⟩ = .effect (.unremittedWageLevies (decidePlan (unremittedWageLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def purchaserClearanceClockCode : PurchaserClearanceClockQuestion → Code
  | .ca46452 .. => .ca46452
  | .ca60472 .. => .ca60472
  | .ca6812 .. => .ca6812
  | .ca9022 .. => .ca9022

theorem purchaserClearanceClock_every_paragraph (x : PurchaserClearanceClockQuestion) :
    coveredRows (purchaserClearanceClockPlan x) (purchaserClearanceClockCode x).words ∧
    consequence ⟨purchaserClearanceClockCode x,some true,.purchaserClearanceClock x⟩ = .effect (.purchaserClearanceClock (decidePlan (purchaserClearanceClockPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundPartyConditionsCode : RefundPartyConditionsQuestion → Code
  | .ca13108 .. => .ca13108
  | .ca43478 .. => .ca43478
  | .ca45708 .. => .ca45708
  | .ca46528 .. => .ca46528
  | .ca50149 .. => .ca50149
  | .ca55248 .. => .ca55248

theorem refundPartyConditions_every_paragraph (x : RefundPartyConditionsQuestion) :
    coveredRows (refundPartyConditionsPlan x) (refundPartyConditionsCode x).words ∧
    consequence ⟨refundPartyConditionsCode x,some true,.refundPartyConditions x⟩ = .effect (.refundPartyConditions (decidePlan (refundPartyConditionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def merchantUtilityAuditCode : MerchantUtilityAuditQuestion → Code
  | .ca7076v2003871 .. => .ca7076v2003871
  | .ca7076x1 .. => .ca7076x1
  | .ca7076x2 .. => .ca7076x2
  | .ca7076x3 .. => .ca7076x3
  | .ca7076x4 .. => .ca7076x4
  | .ca40177 .. => .ca40177
  | .ca40177x1 .. => .ca40177x1
  | .ca40177x2 .. => .ca40177x2

theorem merchantUtilityAudit_every_paragraph (x : MerchantUtilityAuditQuestion) :
    coveredRows (merchantUtilityAuditPlan x) (merchantUtilityAuditCode x).words ∧
    consequence ⟨merchantUtilityAuditCode x,some true,.merchantUtilityAudit x⟩ = .effect (.merchantUtilityAudit (decidePlan (merchantUtilityAuditPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def criminalCourtBalanceCode : CriminalCourtBalanceQuestion → Code
  | .ca19722 .. => .ca19722
  | .ca30483 .. => .ca30483
  | .ca60709 .. => .ca60709
  | .ca7157 .. => .ca7157
  | .ca8407 .. => .ca8407

theorem criminalCourtBalance_every_paragraph (x : CriminalCourtBalanceQuestion) :
    coveredRows (criminalCourtBalancePlan x) (criminalCourtBalanceCode x).words ∧
    consequence ⟨criminalCourtBalanceCode x,some true,.criminalCourtBalance x⟩ = .effect (.criminalCourtBalance (decidePlan (criminalCourtBalancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def civilProceedingCostsCode : CivilProceedingCostsQuestion → Code
  | .ca19717 .. => .ca19717
  | .ca7156 .. => .ca7156

theorem civilProceedingCosts_every_paragraph (x : CivilProceedingCostsQuestion) :
    coveredRows (civilProceedingCostsPlan x) (civilProceedingCostsCode x).words ∧
    consequence ⟨civilProceedingCostsCode x,some true,.civilProceedingCosts x⟩ = .effect (.civilProceedingCosts (decidePlan (civilProceedingCostsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelAgenciesCode : FuelAgenciesQuestion → Code
  | .ca50162 .. => .ca50162
  | .ca60608 .. => .ca60608
  | .ca8255 .. => .ca8255
  | .ca9255x1 .. => .ca9255x1

theorem fuelAgencies_every_paragraph (x : FuelAgenciesQuestion) :
    coveredRows (fuelAgenciesPlan x) (fuelAgenciesCode x).words ∧
    consequence ⟨fuelAgenciesCode x,some true,.fuelAgencies x⟩ = .effect (.fuelAgencies (decidePlan (fuelAgenciesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseConfidentialityCode : ExciseConfidentialityQuestion → Code
  | .ca30455 .. => .ca30455
  | .ca43651 .. => .ca43651
  | .ca46751 .. => .ca46751
  | .ca55381 .. => .ca55381
  | .ca9255 .. => .ca9255
  | .ca32455 .. => .ca32455
  | .ca50159 .. => .ca50159

theorem exciseConfidentiality_every_paragraph (x : ExciseConfidentialityQuestion) :
    coveredRows (exciseConfidentialityPlan x) (exciseConfidentialityCode x).words ∧
    consequence ⟨exciseConfidentialityCode x,some true,.exciseConfidentiality x⟩ = .effect (.exciseConfidentiality (decidePlan (exciseConfidentialityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicDebtorListsCode : PublicDebtorListsQuestion → Code
  | .ca19195 .. => .ca19195
  | .ca7063 .. => .ca7063

theorem publicDebtorLists_every_paragraph (x : PublicDebtorListsQuestion) :
    coveredRows (publicDebtorListsPlan x) (publicDebtorListsCode x).words ∧
    consequence ⟨publicDebtorListsCode x,some true,.publicDebtorLists x⟩ = .effect (.publicDebtorLists (decidePlan (publicDebtorListsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def listedDebtorDataCode : ListedDebtorDataQuestion → Code
  | .ca19571 .. => .ca19571
  | .ca19572 .. => .ca19572
  | .ca7057 .. => .ca7057
  | .ca7057x5 .. => .ca7057x5

theorem listedDebtorData_every_paragraph (x : ListedDebtorDataQuestion) :
    coveredRows (listedDebtorDataPlan x) (listedDebtorDataCode x).words ∧
    consequence ⟨listedDebtorDataCode x,some true,.listedDebtorData x⟩ = .effect (.listedDebtorData (decidePlan (listedDebtorDataPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca195x92 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x92 (disasterGrantExample TaxLaw.Weather.terms195_92))
  | .ca195x94 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x94 (disasterGrantExample TaxLaw.Weather.terms195_92))
  | .ca195x95 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x95 (disasterGrantExample TaxLaw.Weather.terms195_95))
  | .ca195x97 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x97 (disasterGrantExample TaxLaw.Weather.terms195_95))
  | .ca195x98 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x98 (disasterGrantExample TaxLaw.Weather.terms195_98))
  | .ca195x100 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x100 (disasterGrantExample TaxLaw.Weather.terms195_98))
  | .ca195x101 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x101 (disasterGrantExample TaxLaw.Weather.terms195_101))
  | .ca195x103 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x103 (disasterGrantExample TaxLaw.Weather.terms195_101))
  | .ca195x104 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x104 (disasterGrantExample TaxLaw.Weather.terms195_104))
  | .ca195x106 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x106 (disasterGrantExample TaxLaw.Weather.terms195_104))
  | .ca195x107 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x107 (disasterGrantExample TaxLaw.Weather.terms195_107))
  | .ca195x109 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x109 (disasterGrantExample TaxLaw.Weather.terms195_107))
  | .ca195x110 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x110 (disasterGrantExample TaxLaw.Weather.terms195_110))
  | .ca195x112 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x112 (disasterGrantExample TaxLaw.Weather.terms195_110))
  | .ca195x116 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x116 (disasterGrantExample TaxLaw.Weather.terms195_116))
  | .ca195x118 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x118 (disasterGrantExample TaxLaw.Weather.terms195_116))
  | .ca195x120 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x120 (disasterGrantExample TaxLaw.Weather.terms195_120))
  | .ca195x122 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x122 (disasterGrantExample TaxLaw.Weather.terms195_120))
  | .ca195x123 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x123 (disasterGrantExample TaxLaw.Weather.terms195_123))
  | .ca195x125 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x125 (disasterGrantExample TaxLaw.Weather.terms195_123))
  | .ca195x128 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x128 (disasterGrantExample TaxLaw.Weather.terms195_128))
  | .ca195x130 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x130 (disasterGrantExample TaxLaw.Weather.terms195_128))
  | .ca195x131 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x131 (disasterGrantExample TaxLaw.Weather.terms195_131))
  | .ca195x133 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x133 (disasterGrantExample TaxLaw.Weather.terms195_131))
  | .ca195x134 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x134 (disasterGrantExample TaxLaw.Weather.terms195_134))
  | .ca195x136 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x136 (disasterGrantExample TaxLaw.Weather.terms195_134))
  | .ca195x137 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x137 (disasterGrantExample TaxLaw.Weather.terms195_137))
  | .ca195x139 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x139 (disasterGrantExample TaxLaw.Weather.terms195_137))
  | .ca195x140 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x140 (disasterGrantExample TaxLaw.Weather.terms195_140))
  | .ca195x142 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x142 (disasterGrantExample TaxLaw.Weather.terms195_140))
  | .ca195x143 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x143 (disasterGrantExample TaxLaw.Weather.terms195_143))
  | .ca195x145 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x145 (disasterGrantExample TaxLaw.Weather.terms195_143))
  | .ca195x164 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x164 (disasterGrantExample TaxLaw.Weather.terms195_164))
  | .ca195x166 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x166 (disasterGrantExample TaxLaw.Weather.terms195_164))
  | .ca195x167 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x167 (disasterGrantExample TaxLaw.Weather.terms195_167))
  | .ca195x169 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x169 (disasterGrantExample TaxLaw.Weather.terms195_167))
  | .ca195x170 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x170 (disasterGrantExample TaxLaw.Weather.terms195_170))
  | .ca195x172 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x172 (disasterGrantExample TaxLaw.Weather.terms195_170))
  | .ca195x176 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x176 (disasterGrantExample TaxLaw.Weather.terms195_176))
  | .ca195x178 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca195x178 (disasterGrantExample TaxLaw.Weather.terms195_176))
  | .ca196x4 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca196x4 (disasterGrantExample TaxLaw.Weather.terms196_4))
  | .ca196x6 => interpretationOf library historicalCountyAidCode historicalCountyAidPlan
      .historicalCountyAid .historicalCountyAid historicalCountyAid_every_paragraph (.ca196x6 (disasterGrantExample TaxLaw.Weather.terms196_4))
  | .ca194 => interpretationOf library disasterInstallmentCode disasterInstallmentPlan
      .disasterInstallment .disasterInstallment disasterInstallment_every_paragraph (.ca194 wildfireClaim)
  | .ca194x1 => interpretationOf library disasterInstallmentCode disasterInstallmentPlan
      .disasterInstallment .disasterInstallment disasterInstallment_every_paragraph (.ca194x1 wildfireClaim)
  | .ca197 => interpretationOf library disasterInstallmentCode disasterInstallmentPlan
      .disasterInstallment .disasterInstallment disasterInstallment_every_paragraph (.ca197 aftershockClaim)
  | .ca197x1 => interpretationOf library disasterInstallmentCode disasterInstallmentPlan
      .disasterInstallment .disasterInstallment disasterInstallment_every_paragraph (.ca197x1 aftershockClaim)
  | .ca11408x5 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca11408x5 (maritalItemExample "11408.5"))
  | .ca30285 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca30285 (maritalItemExample "30285"))
  | .ca32258 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca32258 (maritalItemExample "32258"))
  | .ca38454x5 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca38454x5 (maritalItemExample "38454.5"))
  | .ca40105 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca40105 (maritalItemExample "40105"))
  | .ca41099 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca41099 (maritalItemExample "41099"))
  | .ca43159x1 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca43159x1 (maritalItemExample "43159.1"))
  | .ca43159x2 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca43159x2 (maritalItemExample "43159.2"))
  | .ca45158 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca45158 (maritalItemExample "45158"))
  | .ca46159 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca46159 (maritalItemExample "46159"))
  | .ca50112x6 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca50112x6 (maritalItemExample "50112.6"))
  | .ca55045x1 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca55045x1 (maritalItemExample "55045.1"))
  | .ca60210x5 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca60210x5 (maritalItemExample "60210.5"))
  | .ca6456 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca6456 (maritalItemExample "6456"))
  | .ca7657x5 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca7657x5 (maritalItemExample "7657.5"))
  | .ca8880 => interpretationOf library tradingSpouseCode tradingSpousePlan
      .tradingSpouse .tradingSpouse tradingSpouse_every_paragraph (.ca8880 (maritalItemExample "8880"))
  | .ca11453 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca11453 (wageDefaultExample "11452"))
  | .ca30316 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca30316 (wageDefaultExample "30315"))
  | .ca32387x5 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca32387x5 (wageDefaultExample "32387"))
  | .ca38503x5 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca38503x5 (wageDefaultExample "38503"))
  | .ca40156 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca40156 (wageDefaultExample "40155"))
  | .ca41123x6 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca41123x6 (wageDefaultExample "41123.5"))
  | .ca43444x3 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca43444x3 (wageDefaultExample "43444.2"))
  | .ca45605x5 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca45605x5 (wageDefaultExample "45605"))
  | .ca46407 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca46407 (wageDefaultExample "46406"))
  | .ca50136x5 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca50136x5 (wageDefaultExample "50136"))
  | .ca55205x5 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca55205x5 (wageDefaultExample "55205"))
  | .ca60408 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca60408 (wageDefaultExample "60407"))
  | .ca6704 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca6704 (wageDefaultExample "6703"))
  | .ca8958 => interpretationOf library unremittedWageLeviesCode unremittedWageLeviesPlan
      .unremittedWageLevies .unremittedWageLevies unremittedWageLevies_every_paragraph (.ca8958 (wageDefaultExample "8957"))
  | .ca46452 => interpretationOf library purchaserClearanceClockCode purchaserClearanceClockPlan
      .purchaserClearanceClock .purchaserClearanceClock purchaserClearanceClock_every_paragraph (.ca46452 laterDieselSale)
  | .ca60472 => interpretationOf library purchaserClearanceClockCode purchaserClearanceClockPlan
      .purchaserClearanceClock .purchaserClearanceClock purchaserClearanceClock_every_paragraph (.ca60472 laterDieselSale)
  | .ca6812 => interpretationOf library purchaserClearanceClockCode purchaserClearanceClockPlan
      .purchaserClearanceClock .purchaserClearanceClock purchaserClearanceClock_every_paragraph (.ca6812 laterDieselSale)
  | .ca9022 => interpretationOf library purchaserClearanceClockCode purchaserClearanceClockPlan
      .purchaserClearanceClock .purchaserClearanceClock purchaserClearanceClock_every_paragraph (.ca9022 laterDieselSale)
  | .ca13108 => interpretationOf library refundPartyConditionsCode refundPartyConditionsPlan
      .refundPartyConditions .refundPartyConditions refundPartyConditions_every_paragraph (.ca13108 (successorWithPayment "13108"))
  | .ca43478 => interpretationOf library refundPartyConditionsCode refundPartyConditionsPlan
      .refundPartyConditions .refundPartyConditions refundPartyConditions_every_paragraph (.ca43478 (successorWithPayment "43478"))
  | .ca45708 => interpretationOf library refundPartyConditionsCode refundPartyConditionsPlan
      .refundPartyConditions .refundPartyConditions refundPartyConditions_every_paragraph (.ca45708 (successorWithPayment "45708"))
  | .ca46528 => interpretationOf library refundPartyConditionsCode refundPartyConditionsPlan
      .refundPartyConditions .refundPartyConditions refundPartyConditions_every_paragraph (.ca46528 (successorWithPayment "46528"))
  | .ca50149 => interpretationOf library refundPartyConditionsCode refundPartyConditionsPlan
      .refundPartyConditions .refundPartyConditions refundPartyConditions_every_paragraph (.ca50149 (successorWithPayment "50149"))
  | .ca55248 => interpretationOf library refundPartyConditionsCode refundPartyConditionsPlan
      .refundPartyConditions .refundPartyConditions refundPartyConditions_every_paragraph (.ca55248 (successorWithPayment "55248"))
  | .ca7076v2003871 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca7076v2003871 (exampleAudit salesManagedScope))
  | .ca7076x1 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca7076x1 (exampleAudit salesManagedScope))
  | .ca7076x2 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca7076x2 (exampleAudit salesManagedScope))
  | .ca7076x3 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca7076x3 "7054")
  | .ca7076x4 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca7076x4 (exampleAudit salesManagedScope))
  | .ca40177 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca40177 (exampleAudit utilityManagedScope))
  | .ca40177x1 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca40177x1 (exampleAudit utilityManagedScope))
  | .ca40177x2 => interpretationOf library merchantUtilityAuditCode merchantUtilityAuditPlan
      .merchantUtilityAudit .merchantUtilityAudit merchantUtilityAudit_every_paragraph (.ca40177x2 (exampleAudit utilityManagedScope))
  | .ca19722 => interpretationOf library criminalCourtBalanceCode criminalCourtBalancePlan
      .criminalCourtBalance .criminalCourtBalance criminalCourtBalance_every_paragraph (.ca19722 (restitutionExample "19722"))
  | .ca30483 => interpretationOf library criminalCourtBalanceCode criminalCourtBalancePlan
      .criminalCourtBalance .criminalCourtBalance criminalCourtBalance_every_paragraph (.ca30483 (restitutionExample "30483"))
  | .ca60709 => interpretationOf library criminalCourtBalanceCode criminalCourtBalancePlan
      .criminalCourtBalance .criminalCourtBalance criminalCourtBalance_every_paragraph (.ca60709 (restitutionExample "60709"))
  | .ca7157 => interpretationOf library criminalCourtBalanceCode criminalCourtBalancePlan
      .criminalCourtBalance .criminalCourtBalance criminalCourtBalance_every_paragraph (.ca7157 (restitutionExample "7157"))
  | .ca8407 => interpretationOf library criminalCourtBalanceCode criminalCourtBalancePlan
      .criminalCourtBalance .criminalCourtBalance criminalCourtBalance_every_paragraph (.ca8407 (restitutionExample "8407"))
  | .ca19717 => interpretationOf library civilProceedingCostsCode civilProceedingCostsPlan
      .civilProceedingCosts .civilProceedingCosts civilProceedingCosts_every_paragraph (.ca19717 awardClaimExample)
  | .ca7156 => interpretationOf library civilProceedingCostsCode civilProceedingCostsPlan
      .civilProceedingCosts .civilProceedingCosts civilProceedingCosts_every_paragraph (.ca7156 awardClaimExample)
  | .ca50162 => interpretationOf library fuelAgenciesCode fuelAgenciesPlan
      .fuelAgencies .fuelAgencies fuelAgencies_every_paragraph (.ca50162 fuelEnforcementRequest)
  | .ca60608 => interpretationOf library fuelAgenciesCode fuelAgenciesPlan
      .fuelAgencies .fuelAgencies fuelAgencies_every_paragraph (.ca60608 fuelRegistrationRequest)
  | .ca8255 => interpretationOf library fuelAgenciesCode fuelAgenciesPlan
      .fuelAgencies .fuelAgencies fuelAgencies_every_paragraph (.ca8255 fuelEnforcementRequest)
  | .ca9255x1 => interpretationOf library fuelAgenciesCode fuelAgenciesPlan
      .fuelAgencies .fuelAgencies fuelAgencies_every_paragraph (.ca9255x1 fuelRegistrationRequest)
  | .ca30455 => interpretationOf library exciseConfidentialityCode exciseConfidentialityPlan
      .exciseConfidentiality .exciseConfidentiality exciseConfidentiality_every_paragraph (.ca30455 (protectedTransferExample "30455"))
  | .ca43651 => interpretationOf library exciseConfidentialityCode exciseConfidentialityPlan
      .exciseConfidentiality .exciseConfidentiality exciseConfidentiality_every_paragraph (.ca43651 (protectedTransferExample "43651"))
  | .ca46751 => interpretationOf library exciseConfidentialityCode exciseConfidentialityPlan
      .exciseConfidentiality .exciseConfidentiality exciseConfidentiality_every_paragraph (.ca46751 (protectedTransferExample "46751"))
  | .ca55381 => interpretationOf library exciseConfidentialityCode exciseConfidentialityPlan
      .exciseConfidentiality .exciseConfidentiality exciseConfidentiality_every_paragraph (.ca55381 (protectedTransferExample "55381"))
  | .ca9255 => interpretationOf library exciseConfidentialityCode exciseConfidentialityPlan
      .exciseConfidentiality .exciseConfidentiality exciseConfidentiality_every_paragraph (.ca9255 (protectedTransferExample "9255"))
  | .ca32455 => interpretationOf library exciseConfidentialityCode exciseConfidentialityPlan
      .exciseConfidentiality .exciseConfidentiality exciseConfidentiality_every_paragraph (.ca32455 (protectedTransferExample "32455"))
  | .ca50159 => interpretationOf library exciseConfidentialityCode exciseConfidentialityPlan
      .exciseConfidentiality .exciseConfidentiality exciseConfidentiality_every_paragraph (.ca50159 (protectedTransferExample "50159"))
  | .ca19195 => interpretationOf library publicDebtorListsCode publicDebtorListsPlan
      .publicDebtorLists .publicDebtorLists publicDebtorLists_every_paragraph (.ca19195 (debtorExample true))
  | .ca7063 => interpretationOf library publicDebtorListsCode publicDebtorListsPlan
      .publicDebtorLists .publicDebtorLists publicDebtorLists_every_paragraph (.ca7063 (debtorExample false))
  | .ca19571 => interpretationOf library listedDebtorDataCode listedDebtorDataPlan
      .listedDebtorData .listedDebtorData listedDebtorData_every_paragraph (.ca19571 (licensingReleaseExample true true))
  | .ca19572 => interpretationOf library listedDebtorDataCode listedDebtorDataPlan
      .listedDebtorData .listedDebtorData listedDebtorData_every_paragraph (.ca19572 (licensingReleaseExample true false))
  | .ca7057 => interpretationOf library listedDebtorDataCode listedDebtorDataPlan
      .listedDebtorData .listedDebtorData listedDebtorData_every_paragraph (.ca7057 (licensingReleaseExample false true))
  | .ca7057x5 => interpretationOf library listedDebtorDataCode listedDebtorDataPlan
      .listedDebtorData .listedDebtorData listedDebtorData_every_paragraph (.ca7057x5 (licensingReleaseExample false false))

def catalog : List Code := [
  .ca195x92, .ca195x94, .ca195x95, .ca195x97, .ca195x98,
  .ca195x100, .ca195x101, .ca195x103, .ca195x104, .ca195x106,
  .ca195x107, .ca195x109, .ca195x110, .ca195x112, .ca195x116,
  .ca195x118, .ca195x120, .ca195x122, .ca195x123, .ca195x125,
  .ca195x128, .ca195x130, .ca195x131, .ca195x133, .ca195x134,
  .ca195x136, .ca195x137, .ca195x139, .ca195x140, .ca195x142,
  .ca195x143, .ca195x145, .ca195x164, .ca195x166, .ca195x167,
  .ca195x169, .ca195x170, .ca195x172, .ca195x176, .ca195x178,
  .ca196x4, .ca196x6, .ca194, .ca194x1, .ca197,
  .ca197x1, .ca11408x5, .ca30285, .ca32258, .ca38454x5,
  .ca40105, .ca41099, .ca43159x1, .ca43159x2, .ca45158,
  .ca46159, .ca50112x6, .ca55045x1, .ca60210x5, .ca6456,
  .ca7657x5, .ca8880, .ca11453, .ca30316, .ca32387x5,
  .ca38503x5, .ca40156, .ca41123x6, .ca43444x3, .ca45605x5,
  .ca46407, .ca50136x5, .ca55205x5, .ca60408, .ca6704,
  .ca8958, .ca46452, .ca60472, .ca6812, .ca9022,
  .ca13108, .ca43478, .ca45708, .ca46528, .ca50149,
  .ca55248, .ca7076v2003871, .ca7076x1, .ca7076x2, .ca7076x3,
  .ca7076x4, .ca40177, .ca40177x1, .ca40177x2, .ca19722,
  .ca30483, .ca60709, .ca7157, .ca8407, .ca19717,
  .ca7156, .ca50162, .ca60608, .ca8255, .ca9255x1,
  .ca30455, .ca43651, .ca46751, .ca55381, .ca9255,
  .ca32455, .ca50159, .ca19195, .ca7063, .ca19571,
  .ca19572, .ca7057, .ca7057x5]
end TaxLaw.StateProcedureHistoricalCountyAidLaw
