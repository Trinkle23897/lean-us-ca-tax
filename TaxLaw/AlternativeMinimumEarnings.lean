import TaxLaw.AlternativeMinimumCorporateRates
import TaxLaw.SnapshotForCorporations
import TaxLaw.LossByMember

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ProtectedLaw (separateACE adapt56 recoveryOf)

structure ACEAdjustments where
  year : Nat
  allocated : Alt.Allocated
  memberAlternativeLoss : CarryLaw.Member
  miningPaidIn : Nat
  pollutionDeduction24372_3 : Bool
  placedInService : Nat
  formerResidentialElection : Bool
  adjustedBasisBefore1990 : Nat
  recoveryMonthsRemaining : Nat
  thisPeriodMonths : Nat
  regularCode : Nat
  creditUnion : Bool
  regularDeduction : Nat
  chapterTwo : Bool
  regularInterest : Nat
  grossACEInterest : Nat
  interestExpense : Nat
  after24344 : Nat
  after24425 : Nat
  deriving Repr, FromJson, ToJson

def aceStateRows (x : ACEAdjustments) : List Finding :=
  let s := separateACE x.allocated
  let net := s.getD ⟨0,0,0,0⟩
  let ctl := recoveryOf (x.placedInService,x.formerResidentialElection)
  let old := ctl == .year1989AMTBasisRemainingADS && x.year ≥ 1990
  let valid := x.thisPeriodMonths>0 && x.thisPeriodMonths≤x.recoveryMonthsRemaining
  let deduction := adapt56 (.specialAmount x.regularCode x.creditUnion x.year x.regularDeduction)
  let amount := match deduction with | .amount n => n | _ => 0
  let union := x.regularCode == 24405
  [balanceIf s.isSome net.current ++ reviewIf s.isNone "Check both allocation amounts and the apportionment factor.",
   instructionIf (adapt56 (.mining x.miningPaidIn) == .applies true) "Apply §56(a)(2).",
   instructionIf x.pollutionDeduction24372_3 "Apply §56(a)(5) to the authorized amount.",
   dateIf true ⟨1987,12,31⟩ ++ dateIf true ⟨1988,1,1⟩,
   optionalAmount ((CarryLaw.forMember x.memberAlternativeLoss).map (·.claimedHere)),
   amountIf s.isSome net.accumulated,
   balanceIf s.isSome net.earnings, balanceIf s.isSome net.before,
   instructionIf (ctl != .normal) "Apply the special straight-line recovery regime.",
   instructionIf (ctl == .entireLifeStraightLine) "Use straight line throughout without §24354.2.",
   instructionIf old "Use the prior AMT adjusted basis and remaining ADS life.",
   amountIf old x.adjustedBasisBefore1990,
   shareIf (old && valid) (x.adjustedBasisBefore1990*x.thisPeriodMonths) x.recoveryMonthsRemaining ++
      reviewIf (old && !valid) "Supply months over which the original 1989 adjusted basis was recoverable.",
   countIf old 1990,
   instructionIf (x.year < 1998) "Omit the last sentence of §56(g)(4)(A)(i).",
   amountIf true amount,
   amountIf (!union && Alt.specialACEDeduction2025 x.regularCode false) amount,
   amountIf (union && x.creditUnion && x.year≥1990) amount,
   instructionIf true "Displace the §56(g)(4)(C)(ii) dividend rule.",
   instructionIf true "Displace the §56(g)(4)(C)(iii) taxes on §936 dividends rule.",
   instructionIf true "Displace the §56(g)(4)(C)(iv) cooperative dividend rule.",
   amountIf (x.miningPaidIn ≥ 1990 && (x.regularCode == 24364 || x.regularCode == 24407)) 0,
   amountIf (!x.chapterTwo) (Alt.specialACEInterest false x.regularInterest x.grossACEInterest),
   amountIf true (min x.interestExpense (min x.after24344 x.after24425))]

def fallingEarnings : ACEAdjustments :=
  ⟨2025,⟨1,2,100000,12000,60000,10000,3400⟩,CarryLaw.affiliated false,1989,true,1989,false,
    650000,480,12,24411,false,9000,false,8000,9200,8300,7700,7600⟩

theorem prior_net_limits_current_reduction :
    separateACE fallingEarnings.allocated = some ⟨62000,40000,-3400,0⟩ ∧
    adapt56 (.interest false 8000 9200) = .amount 8000 ∧
    adapt56 (.interest true 8000 9200) = .amount 9200 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
