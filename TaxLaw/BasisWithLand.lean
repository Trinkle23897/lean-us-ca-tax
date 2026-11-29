import TaxLaw.FinancedOwner
namespace TaxLaw.FinancingLaw
open Lean
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
theorem land_matters :
 afterStateCredit 599999=some (false,500000,20000,0,171436,88400,259836) ∧
 afterStateCredit 600000=some (true,1000000,40000,40000,159836,48400,208236) := by decide +kernel
theorem vintage_and_service :
 waiveAllocation (fractionFinanced 49999)=some (false,250000) ∧
 waiveAllocation (fractionFinanced 50000)=some (true,900000) ∧
 waiveAllocation {fractionFinanced 50000 with firstTaxYearBeginningForService:=2025}=some (false,250000) ∧
 waiveAllocation {fractionFinanced 50000 with firstTaxYearBeginningForService:=2023,yearForSection42eRehab?:=some 2026}=some (true,900000)
 := by decide +kernel
end TaxLaw.FinancingLaw
