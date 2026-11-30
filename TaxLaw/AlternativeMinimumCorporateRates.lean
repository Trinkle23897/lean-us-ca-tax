import TaxLaw.CompanyBusinessTests
import TaxLaw.RankingMinimumCredits
import TaxLaw.StateCompanyComparison

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Alt (CATax CATentative OldProperty)
open MinimumLaw (PriorYears availablePrior creditRule priorAmount stateCompany adjustments57)

def appliesCorporateAMT (k : CATax) : List Finding :=
  [optionalDate (Alt.vintage k), amountIf (k == .electingS) 0]

def minimumBalanceRows (co : Bool) (x : PriorYears) : List Finding :=
  let c := availablePrior (some co) x
  let h := x.history
  let exempt (p : Minimum.Other → Bool) :=
    amountIf c.isSome ((h.previousCredits.filter p).map (·.amount)).sum
  [optionalAmount (c.map (·.allowed)) ++ reviewIf c.isNone "Check complete history, dates and credit classes.",
   optionalAmount (c.map (·.starting)) ++ optionalAmount (c.map (·.remaining)),
   amountIf c.isSome (h.regular-priorAmount (creditRule (some co) x) h)] ++
  (if co then [] else [exempt (·.ca17039a7),exempt (·.belowTentative)]) ++
  [instructionIf c.isSome "Displace IRC §53(e)."]

structure StateMinimumYear where
  year : Nat
  liability : CATentative
  chapter17Allocated : Bool
  subjectTo23221 : Bool
  commencementDissolutionWithdrawalOrCessation : Bool
  deriving Repr, ToJson, FromJson

def tentativeRateRows (x : StateMinimumYear) : List Finding :=
  let q := x.liability
  let inScope := Alt.subjectToP q.regime
  let r := if x.year == 2025 then stateCompany q else none
  let ok := inScope && r.isSome
  let total := (r.map (·.tentative)).getD 0
  let byRegime (k : CATax) := amountIf (ok && q.regime==k) total
  let financial (k : CATax) :=
    let hit := ok && q.regime == k
    let extra := (California.percent q.net 2).toNat
    [byRegime k,amountIf hit (total-extra),amountIf hit extra]
  [optionalAmount (r.map (·.additionalTax)) ++ reviewIf r.isNone "Check regular base, period and exemptions.",
   ratioIf inScope (if x.year≥1997 then 665 else 700) 10000,
   byRegime .franchise,byRegime .incomeOnly,byRegime .unrelated] ++
  financial .bank ++ financial .financial ++
  [balanceIf ok q.alternative,
   instructionIf (ok && x.chapter17Allocated) "Use the regular allocation and apportionment method.",
   instructionIf (inScope && x.subjectTo23221) "Apply Articles 4–9 excluding §23221.",
   instructionIf (inScope && x.commencementDissolutionWithdrawalOrCessation)
     "Apply the listed opening and ending provisions using AMTI and the AMT rate.",
   optionalAmount (r.map (·.comparativeRegular)),
   amountIf ok (q.regularBeforeCredits-q.excluded24667), amountIf ok q.regularBeforeCredits,
   instructionIf inScope "Apply the specific TCJA §12001(b)(4) amendment to §55(c)(1).",
   ratioIf (inScope && x.year≥1997) 665 10000 ++
     instructionIf (inScope && x.year≥1997) "Apply the rate change without §24251 proration."]

def preferenceRowsForCompany (x : List OldProperty × Nat) : List Finding :=
  let add := adjustments57 x
  [amountIf true add,amountIf true 0,amountIf true add ++
     instructionIf true "Compute positive excess separately for property defined by §1250(c) on April 1, 1970."]

def interestCostsAMT (federalCode : Nat) : List Finding :=
  let r := Alt.companyQualifiedCA federalCode
  [instructionIf true "Apply the California modifications to §59.",
   amountIf true 0, instructionIf true "Displace §59(b) for §936 income.",
   countIf r.isSome (r.getD 0),countIf (r == some 24364) 24364,countIf (r == some 24423) 24423]

theorem different_minimum_tax_balances :
    (availablePrior (some true) (MinimumLaw.historyOf true)).map (·.allowed) = some 9500 ∧
    (availablePrior (some false) (MinimumLaw.historyOf false)).map (·.allowed) = some 9000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
