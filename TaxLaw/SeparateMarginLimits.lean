import TaxLaw.BorrowedPortfolio
namespace TaxLaw.BondLaw
open Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
theorem allowance_and_loss :
 financingTotals (charityInvestor 450000)=some (22000,2000,24000,0,0,21647,6915,28562) ∧
 financingTotals (charityInvestor 450001)=some (0,0,24000,0,0,17867,6915,24782) ∧
 financingTotals (charityInvestor 450001 "New York")=some (0,0,0,2000,0,17867,7446,25313) := by decide +kernel
theorem current_and_minimum_tax :
 financingTotals (renewalInvestor 2022)=some (0,0,0,0,130000,42094,6915,49009) ∧
 financingTotals (renewalInvestor 2021)=some (0,0,0,0,0,53923,6915,60838) ∧
 financingTotals {renewalInvestor 2022 with borrowingCost:=5}=none := by decide +kernel
end TaxLaw.BondLaw
