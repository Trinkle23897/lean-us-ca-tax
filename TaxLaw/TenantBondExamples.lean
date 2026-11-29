import TaxLaw.TenantBondReturn
namespace TaxLaw.FinancingLaw
open Lean
set_option synthInstance.maxSize 8192
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
theorem continuation_and_deadline :
 residentNet (exampleTenant 84000)=some (true,0,0,17867,6915,24782) ∧
 residentNet (exampleTenant 84001)=some (false,130000,0,53923,6915,60838) ∧
 residentNet (exampleTenant 84001 ⟨some 60,none,false⟩ true)=some (false,0,100,17867,6915,24782) ∧
 residentNet (exampleTenant 84001 ⟨some 61,none,false⟩)=none := by decide +kernel
theorem elsewhere :
 keepEligible (nextUnit 84001 true)=false ∧ keepEligible (nextUnit 84001 false)=true ∧
 keepEligible {nextUnit 84001 false with credit42Allowed:=false}=false := by decide +kernel
end TaxLaw.FinancingLaw
