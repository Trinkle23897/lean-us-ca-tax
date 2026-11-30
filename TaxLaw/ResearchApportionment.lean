import TaxLaw.ApportioningAcrossGroup

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

-- The 2025 credit calculation uses Treas. Reg. §1.861-17(c)–(d).
-- Current expenditures decide where exclusive apportionment goes.
-- The allowed deduction itself may include amortization from older years.
structure ResearchCategory where
  currentDomestic : Nat
  currentForeign : Nat
  totalDeductionThisYear : Nat
  relevantDomesticGrossReceipts : Nat
  relevantForeignGrossReceipts : Nat
  oneSicCodeAndValidatedGrossIntangibleCategories : Bool
  deriving Repr, ToJson, FromJson
def researchFor904 (x : ResearchCategory) : Option International.Divided := do
  let v := x.relevantDomesticGrossReceipts
  let amounts := v+x.relevantForeignGrossReceipts
  guard (x.oneSicCodeAndValidatedGrossIntangibleCategories && amounts > 0 && x.currentDomestic+x.currentForeign > 0)
  let half := 50*x.totalDeductionThisYear
  let domestic := if x.currentDomestic ≥ x.currentForeign then half else 0
  return International.divide (2*half) (domestic + Markets.scaled half v amounts)
def research864Rows (x : ResearchCategory) : List Finding :=
  let apportion := researchFor904 x
  let expired := fun (s : String) => [CodeConstructionLaw.clause True True (Effect.instruction s)]
  [expired "Historical §864(g) allocation.",expired "Direct legal-compliance expenses.",
   expired "Apply geographic allocation to remaining expenses.",expired "Half of domestic expenditures.",
   expired "Half of foreign expenditures.",expired "Sales or gross income with 30% foreign floor.",
   expired "Take §174 and §174A amortization in the deduction year.",
   expired "Special geographic research sites.",expired "U.S. person as in U.S.",
   expired "Other person as outside U.S.",expired "Enumerated locations.",expired "Space.",
   expired "Nonjurisdictional water.",expired "Antarctica.",expired "Treat affiliated group as one.",
   expired "Possession adjustments.",expired "Remove specified electing-company sales.",
   expired "Remove electing-company dividends.",expired "Except nonelected products.",
   expired "Adjust for cost sharing.",expired "Apply prescribed group adjustments.",
   expired "Disapply general group expense rule to research.",expired "Apply implementing regulations.",
   instructionIf true "Limited to the specified transition year beginning by August 1, 1994. Use §1.861-17 for 2025 §904 research expense." ++
     centsIf apportion.isSome (apportion.getD ⟨0,0⟩).domestic ++ centsIf apportion.isSome (apportion.getD ⟨0,0⟩).foreign ++
     reviewIf apportion.isNone "Verify the industry category, location, eligible receipts and current expenditures."]

structure SourceWorkpapers where
  foreignActivity : ForeignActivity
  receivable : ForeignReceivable
  groupInterest : GroupAssetInterest
  research : ResearchCategory
  deriving Repr, ToJson, FromJson
def sourceWorkpaperRows (x : SourceWorkpapers) :=
  tradePresenceRows x.foreignActivity ++ businessConnectionRows x.foreignActivity ++ receivableRows x.receivable ++
    expense864Rows x.groupInterest ++ research864Rows x.research
def internationalDeductions (domesticResearch : Nat) : SourceWorkpapers :=
  ⟨partnerSaleLoss,⟨5000,true,false,false,true,false,true,true⟩,pooledAssetInterest,
   ⟨domesticResearch,100000-domesticResearch,90000,700000,300000,true⟩⟩
theorem research_location_edge :
    researchFor904 (internationalDeductions 50000).research = some ⟨7650000,1350000⟩ ∧
    researchFor904 (internationalDeductions 49999).research = some ⟨3150000,5850000⟩ ∧
    factoringInterest (internationalDeductions 50000).receivable = false ∧
    factoringInterest {(internationalDeductions 50000).receivable with cfcCustomerLoan := true} = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
