import TaxLaw.StateProcedureCalamityReliefRules
namespace TaxLaw.StateProcedureCalamityReliefLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def calamityReliefCode : CalamityReliefQuestion → Code
  | .ca30282 .. => .ca30282
  | .ca32255 .. => .ca32255
  | .ca38452 .. => .ca38452
  | .ca40102 .. => .ca40102
  | .ca41096 .. => .ca41096
  | .ca43157 .. => .ca43157
  | .ca45155 .. => .ca45155
  | .ca46156 .. => .ca46156
  | .ca50112x2 .. => .ca50112x2
  | .ca55044 .. => .ca55044
  | .ca60209 .. => .ca60209
  | .ca7657 .. => .ca7657
  | .ca8877 .. => .ca8877
  | .ca30283 .. => .ca30283
  | .ca32256 .. => .ca32256
  | .ca38453 .. => .ca38453
  | .ca40103 .. => .ca40103
  | .ca41097 .. => .ca41097
  | .ca43158 .. => .ca43158
  | .ca45156 .. => .ca45156
  | .ca46157 .. => .ca46157
  | .ca50112x3 .. => .ca50112x3
  | .ca55046x5 .. => .ca55046x5
  | .ca60211 .. => .ca60211
  | .ca7658 .. => .ca7658
  | .ca8878 .. => .ca8878
  | .ca6593 .. => .ca6593

theorem calamityRelief_every_paragraph (x : CalamityReliefQuestion) :
    coveredRows (calamityReliefPlan x) (calamityReliefCode x).words ∧
    consequence ⟨calamityReliefCode x,some true,.calamityRelief x⟩ = .effect (.calamityRelief (decidePlan (calamityReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def salesPenaltyReliefCode : SalesPenaltyReliefQuestion → Code
  | .ca6592 .. => .ca6592

theorem salesPenaltyRelief_every_paragraph (x : SalesPenaltyReliefQuestion) :
    coveredRows (salesPenaltyReliefPlan x) (salesPenaltyReliefCode x).words ∧
    consequence ⟨salesPenaltyReliefCode x,some true,.salesPenaltyRelief x⟩ = .effect (.salesPenaltyRelief (decidePlan (salesPenaltyReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def modifiedRateInterestCode : ModifiedRateInterestQuestion → Code
  | .ca6591x5 .. => .ca6591x5

theorem modifiedRateInterest_every_paragraph (x : ModifiedRateInterestQuestion) :
    coveredRows (modifiedRateInterestPlan x) (modifiedRateInterestCode x).words ∧
    consequence ⟨modifiedRateInterestCode x,some true,.modifiedRateInterest x⟩ = .effect (.modifiedRateInterest (decidePlan (modifiedRateInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dailyInterestAdjustmentCode : DailyInterestAdjustmentQuestion → Code
  | .ca30281x5 .. => .ca30281x5
  | .ca32252x5 .. => .ca32252x5
  | .ca38451x5 .. => .ca38451x5
  | .ca40101x5 .. => .ca40101x5
  | .ca41095x5 .. => .ca41095x5
  | .ca43155x5 .. => .ca43155x5
  | .ca45153x5 .. => .ca45153x5
  | .ca46154x5 .. => .ca46154x5
  | .ca50112x1 .. => .ca50112x1
  | .ca55042x5 .. => .ca55042x5
  | .ca60207x5 .. => .ca60207x5
  | .ca7655x5 .. => .ca7655x5
  | .ca8876x5 .. => .ca8876x5
  | .ca6591x6 .. => .ca6591x6

theorem dailyInterestAdjustment_every_paragraph (x : DailyInterestAdjustmentQuestion) :
    coveredRows (dailyInterestAdjustmentPlan x) (dailyInterestAdjustmentCode x).words ∧
    consequence ⟨dailyInterestAdjustmentCode x,some true,.dailyInterestAdjustment x⟩ = .effect (.dailyInterestAdjustment (decidePlan (dailyInterestAdjustmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseDisasterExtensionCode : ExciseDisasterExtensionQuestion → Code
  | .ca30185 .. => .ca30185
  | .ca32253 .. => .ca32253
  | .ca38405 .. => .ca38405
  | .ca40065 .. => .ca40065
  | .ca41054 .. => .ca41054
  | .ca43154 .. => .ca43154
  | .ca45152 .. => .ca45152
  | .ca46153 .. => .ca46153
  | .ca55041 .. => .ca55041
  | .ca60208 .. => .ca60208
  | .ca7656 .. => .ca7656
  | .ca8754 .. => .ca8754
  | .ca50111 .. => .ca50111
  | .ca30172 .. => .ca30172

theorem exciseDisasterExtension_every_paragraph (x : ExciseDisasterExtensionQuestion) :
    coveredRows (exciseDisasterExtensionPlan x) (exciseDisasterExtensionCode x).words ∧
    consequence ⟨exciseDisasterExtensionCode x,some true,.exciseDisasterExtension x⟩ = .effect (.exciseDisasterExtension (decidePlan (exciseDisasterExtensionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def salesBudgetExtensionCode : SalesBudgetExtensionQuestion → Code
  | .ca6459 .. => .ca6459
  | .ca6459x5 .. => .ca6459x5

theorem salesBudgetExtension_every_paragraph (x : SalesBudgetExtensionQuestion) :
    coveredRows (salesBudgetExtensionPlan x) (salesBudgetExtensionCode x).words ∧
    consequence ⟨salesBudgetExtensionCode x,some true,.salesBudgetExtension x⟩ = .effect (.salesBudgetExtension (decidePlan (salesBudgetExtensionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicTaxWarrantCode : PublicTaxWarrantQuestion → Code
  | .ca11501 .. => .ca11501
  | .ca19231 .. => .ca19231
  | .ca19232 .. => .ca19232
  | .ca30341 .. => .ca30341
  | .ca32365 .. => .ca32365
  | .ca38541 .. => .ca38541
  | .ca40161 .. => .ca40161
  | .ca41125 .. => .ca41125
  | .ca43421 .. => .ca43421
  | .ca45501 .. => .ca45501
  | .ca46431 .. => .ca46431
  | .ca50125 .. => .ca50125
  | .ca55161 .. => .ca55161
  | .ca60451 .. => .ca60451
  | .ca6776 .. => .ca6776
  | .ca7881 .. => .ca7881
  | .ca7882 .. => .ca7882
  | .ca9001 .. => .ca9001

theorem publicTaxWarrant_every_paragraph (x : PublicTaxWarrantQuestion) :
    coveredRows (publicTaxWarrantPlan x) (publicTaxWarrantCode x).words ∧
    consequence ⟨publicTaxWarrantCode x,some true,.publicTaxWarrant x⟩ = .effect (.publicTaxWarrant (decidePlan (publicTaxWarrantPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxWarrantExpenseCode : TaxWarrantExpenseQuestion → Code
  | .ca11502 .. => .ca11502
  | .ca19233 .. => .ca19233
  | .ca30342 .. => .ca30342
  | .ca32366 .. => .ca32366
  | .ca38542 .. => .ca38542
  | .ca40162 .. => .ca40162
  | .ca41126 .. => .ca41126
  | .ca43422 .. => .ca43422
  | .ca45502 .. => .ca45502
  | .ca46432 .. => .ca46432
  | .ca50126 .. => .ca50126
  | .ca55162 .. => .ca55162
  | .ca60452 .. => .ca60452
  | .ca6777 .. => .ca6777
  | .ca7883 .. => .ca7883
  | .ca9002 .. => .ca9002
  | .ca11503 .. => .ca11503
  | .ca19234 .. => .ca19234
  | .ca30343 .. => .ca30343
  | .ca32367 .. => .ca32367
  | .ca38543 .. => .ca38543
  | .ca40163 .. => .ca40163
  | .ca41127 .. => .ca41127
  | .ca43423 .. => .ca43423
  | .ca45503 .. => .ca45503
  | .ca46433 .. => .ca46433
  | .ca50127 .. => .ca50127
  | .ca55163 .. => .ca55163
  | .ca60453 .. => .ca60453
  | .ca6778 .. => .ca6778
  | .ca7884 .. => .ca7884
  | .ca9003 .. => .ca9003

theorem taxWarrantExpense_every_paragraph (x : TaxWarrantExpenseQuestion) :
    coveredRows (taxWarrantExpensePlan x) (taxWarrantExpenseCode x).words ∧
    consequence ⟨taxWarrantExpenseCode x,some true,.taxWarrantExpense x⟩ = .effect (.taxWarrantExpense (decidePlan (taxWarrantExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30282 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca30282 (reliefExample "30171"))
  | .ca32255 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca32255 (reliefExample "32252"))
  | .ca38452 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca38452 (reliefExample "38421"))
  | .ca40102 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca40102 (reliefExample "40067"))
  | .ca41096 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca41096 (reliefExample "41060"))
  | .ca43157 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca43157 (reliefExample "43155"))
  | .ca45155 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca45155 (reliefExample "45153"))
  | .ca46156 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca46156 (reliefExample "46154"))
  | .ca50112x2 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca50112x2 (reliefExample "50112"))
  | .ca55044 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca55044 (reliefExample "34013"))
  | .ca60209 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca60209 (reliefExample "60207"))
  | .ca7657 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca7657 (reliefExample "7655"))
  | .ca8877 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca8877 (reliefExample "8760"))
  | .ca30283 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca30283 (reliefExample "30171"))
  | .ca32256 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca32256 (reliefExample "32252"))
  | .ca38453 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca38453 (reliefExample "38405"))
  | .ca40103 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca40103 (reliefExample "40065"))
  | .ca41097 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca41097 (reliefExample "41054"))
  | .ca43158 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca43158 (reliefExample "43154"))
  | .ca45156 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca45156 (reliefExample "45152"))
  | .ca46157 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca46157 (reliefExample "46153"))
  | .ca50112x3 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca50112x3 (reliefExample "50111"))
  | .ca55046x5 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca55046x5 (reliefExample "55041"))
  | .ca60211 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca60211 (reliefExample "60207"))
  | .ca7658 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca7658 (reliefExample "7655"))
  | .ca8878 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca8878 (reliefExample "8754"))
  | .ca6593 => interpretationOf library calamityReliefCode calamityReliefPlan
      .calamityRelief .calamityRelief calamityRelief_every_paragraph (.ca6593 (reliefExample "6459"))
  | .ca6592 => interpretationOf library salesPenaltyReliefCode salesPenaltyReliefPlan
      .salesPenaltyRelief .salesPenaltyRelief salesPenaltyRelief_every_paragraph (.ca6592 inaccurateExample)
  | .ca6591x5 => interpretationOf library modifiedRateInterestCode modifiedRateInterestPlan
      .modifiedRateInterest .modifiedRateInterest modifiedRateInterest_every_paragraph (.ca6591x5 modifiedExample)
  | .ca30281x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca30281x5 followingMonday)
  | .ca32252x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca32252x5 followingMonday)
  | .ca38451x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca38451x5 followingMonday)
  | .ca40101x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca40101x5 followingMonday)
  | .ca41095x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca41095x5 followingMonday)
  | .ca43155x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca43155x5 followingMonday)
  | .ca45153x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca45153x5 followingMonday)
  | .ca46154x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca46154x5 followingMonday)
  | .ca50112x1 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca50112x1 followingMonday)
  | .ca55042x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca55042x5 followingMonday)
  | .ca60207x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca60207x5 followingMonday)
  | .ca7655x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca7655x5 followingMonday)
  | .ca8876x5 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca8876x5 followingMonday)
  | .ca6591x6 => interpretationOf library dailyInterestAdjustmentCode dailyInterestAdjustmentPlan
      .dailyInterestAdjustment .dailyInterestAdjustment dailyInterestAdjustment_every_paragraph (.ca6591x6 followingMonday)
  | .ca30185 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca30185 requestExample)
  | .ca32253 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca32253 requestExample)
  | .ca38405 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca38405 requestExample)
  | .ca40065 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca40065 requestExample)
  | .ca41054 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca41054 requestExample)
  | .ca43154 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca43154 requestExample)
  | .ca45152 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca45152 requestExample)
  | .ca46153 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca46153 requestExample)
  | .ca55041 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca55041 requestExample)
  | .ca60208 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca60208 requestExample)
  | .ca7656 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca7656 requestExample)
  | .ca8754 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca8754 requestExample)
  | .ca50111 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca50111 requestExample)
  | .ca30172 => interpretationOf library exciseDisasterExtensionCode exciseDisasterExtensionPlan
      .exciseDisasterExtension .exciseDisasterExtension exciseDisasterExtension_every_paragraph (.ca30172 requestExample)
  | .ca6459 => interpretationOf library salesBudgetExtensionCode salesBudgetExtensionPlan
      .salesBudgetExtension .salesBudgetExtension salesBudgetExtension_every_paragraph (.ca6459 budgetExample)
  | .ca6459x5 => interpretationOf library salesBudgetExtensionCode salesBudgetExtensionPlan
      .salesBudgetExtension .salesBudgetExtension salesBudgetExtension_every_paragraph (.ca6459x5 (Procedure.spring true))
  | .ca11501 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca11501 archivedWarrant)
  | .ca19231 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca19231 archivedWarrant)
  | .ca19232 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca19232 archivedWarrant)
  | .ca30341 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca30341 archivedWarrant)
  | .ca32365 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca32365 archivedWarrant)
  | .ca38541 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca38541 archivedWarrant)
  | .ca40161 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca40161 archivedWarrant)
  | .ca41125 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca41125 archivedWarrant)
  | .ca43421 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca43421 archivedWarrant)
  | .ca45501 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca45501 archivedWarrant)
  | .ca46431 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca46431 archivedWarrant)
  | .ca50125 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca50125 archivedWarrant)
  | .ca55161 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca55161 archivedWarrant)
  | .ca60451 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca60451 archivedWarrant)
  | .ca6776 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca6776 archivedWarrant)
  | .ca7881 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca7881 archivedWarrant)
  | .ca7882 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca7882 archivedWarrant)
  | .ca9001 => interpretationOf library publicTaxWarrantCode publicTaxWarrantPlan
      .publicTaxWarrant .publicTaxWarrant publicTaxWarrant_every_paragraph (.ca9001 archivedWarrant)
  | .ca11502 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca11502 serviceExample)
  | .ca19233 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca19233 serviceExample)
  | .ca30342 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca30342 serviceExample)
  | .ca32366 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca32366 serviceExample)
  | .ca38542 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca38542 serviceExample)
  | .ca40162 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca40162 serviceExample)
  | .ca41126 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca41126 serviceExample)
  | .ca43422 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca43422 serviceExample)
  | .ca45502 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca45502 serviceExample)
  | .ca46432 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca46432 serviceExample)
  | .ca50126 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca50126 serviceExample)
  | .ca55162 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca55162 serviceExample)
  | .ca60452 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca60452 serviceExample)
  | .ca6777 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca6777 serviceExample)
  | .ca7883 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca7883 serviceExample)
  | .ca9002 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca9002 serviceExample)
  | .ca11503 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca11503 serviceExample)
  | .ca19234 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca19234 serviceExample)
  | .ca30343 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca30343 serviceExample)
  | .ca32367 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca32367 serviceExample)
  | .ca38543 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca38543 serviceExample)
  | .ca40163 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca40163 serviceExample)
  | .ca41127 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca41127 serviceExample)
  | .ca43423 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca43423 serviceExample)
  | .ca45503 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca45503 serviceExample)
  | .ca46433 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca46433 serviceExample)
  | .ca50127 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca50127 serviceExample)
  | .ca55163 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca55163 serviceExample)
  | .ca60453 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca60453 serviceExample)
  | .ca6778 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca6778 serviceExample)
  | .ca7884 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca7884 serviceExample)
  | .ca9003 => interpretationOf library taxWarrantExpenseCode taxWarrantExpensePlan
      .taxWarrantExpense .taxWarrantExpense taxWarrantExpense_every_paragraph (.ca9003 serviceExample)

def catalog : List Code := [
  .ca30282, .ca32255, .ca38452, .ca40102, .ca41096,
  .ca43157, .ca45155, .ca46156, .ca50112x2, .ca55044,
  .ca60209, .ca7657, .ca8877, .ca30283, .ca32256,
  .ca38453, .ca40103, .ca41097, .ca43158, .ca45156,
  .ca46157, .ca50112x3, .ca55046x5, .ca60211, .ca7658,
  .ca8878, .ca6593, .ca6592, .ca6591x5, .ca30281x5,
  .ca32252x5, .ca38451x5, .ca40101x5, .ca41095x5, .ca43155x5,
  .ca45153x5, .ca46154x5, .ca50112x1, .ca55042x5, .ca60207x5,
  .ca7655x5, .ca8876x5, .ca6591x6, .ca30185, .ca32253,
  .ca38405, .ca40065, .ca41054, .ca43154, .ca45152,
  .ca46153, .ca55041, .ca60208, .ca7656, .ca8754,
  .ca50111, .ca30172, .ca6459, .ca6459x5, .ca11501,
  .ca19231, .ca19232, .ca30341, .ca32365, .ca38541,
  .ca40161, .ca41125, .ca43421, .ca45501, .ca46431,
  .ca50125, .ca55161, .ca60451, .ca6776, .ca7881,
  .ca7882, .ca9001, .ca11502, .ca19233, .ca30342,
  .ca32366, .ca38542, .ca40162, .ca41126, .ca43422,
  .ca45502, .ca46432, .ca50126, .ca55162, .ca60452,
  .ca6777, .ca7883, .ca9002, .ca11503, .ca19234,
  .ca30343, .ca32367, .ca38543, .ca40163, .ca41127,
  .ca43423, .ca45503, .ca46433, .ca50127, .ca55163,
  .ca60453, .ca6778, .ca7884, .ca9003]
end TaxLaw.StateProcedureCalamityReliefLaw
