import TaxLaw.CreditPurchaseReturn
namespace TaxLaw.FinancingLaw
open Lean
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2800000
theorem purchase_choice :
 homeNet true 2000=some (false,0,20000,20000,16914,5583,22497) ∧
 homeNet false 2000=some (true,4000,16000,20000,13807,5583,19390) ∧
 homeNet false 2001=some (true,2000,18000,20000,15354,5583,20937) := by decide +kernel
end TaxLaw.FinancingLaw
