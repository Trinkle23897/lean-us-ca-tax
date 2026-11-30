import TaxLaw.InterstateAllocationRows
import TaxLaw.SpecialSourcesOfIncome
import TaxLaw.TaxPeriodOfMembers
import TaxLaw.PartnerExit

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

-- The interest for a merger is measured in the resulting firm. For
-- division, measure each resulting firm's members in the prior firm.
-- When multiple merging firms would continue, §1.708-1(c)(1) requires
-- the largest net asset contribution, unless the Commissioner permits otherwise.
inductive SuccessorTest where
  | continuingBusiness (anyInPartnership : Bool)
  | merger (priorMembersInResult : FirmPartner.Stake)
    (multipleCandidates : Bool) (selectedUnderRegulation : Option Bool)
  | division (membersInPrior : FirmPartner.Stake)
  deriving Repr, ToJson, FromJson

def succeeded : SuccessorTest → Option Bool
  | .continuingBusiness b => some b
  | .division b => MembersLaw.isContinuation (.mergerOrDivision b)
  | .merger b several chosen => do
    if !(← MembersLaw.isContinuation (.mergerOrDivision b)) then return false
    if several then chosen else some true

def successorText (x : SuccessorTest) : List EstimateLine :=
  let v := succeeded x
  let merger := match x with | .merger .. => true | _ => false
  let division := match x with | .division .. => true | _ => false
  let specific := fun (ok : Bool) (text : String) =>
    taxLine (ok && v == some true) text ++ taxLine (ok && v == some false) "No continuation of this predecessor."
  [taxUnless v.isSome (v == some false) "Treat this firm as continuing under Subchapter K." ++
    missingEstimate v.isNone "Verify fractions or determine the continuing firm among multiple candidates.",
   taxLine (!merger && !division && v == some false) "Terminate when no part continues in partnership.",
   specific merger "Result continues this merging or consolidating firm.",
   specific division "This resulting partnership continues the divided firm."]

def technicalRows (x : Nat × Bool) : List EstimateLine :=
  let y := MembersLaw.rollback x
  [taxLine y.1 "Adopt the TCJA §13504 amendment to §708.",
   taxLine y.1 "Adopt the corresponding amendment of §743(e).",
   taxLine y.1 "Adopt the corresponding amendment of §168(i)(7)(B).",
   taxLine (y.2 && x.2) "The 2018 election reaches all three amendments.",
   taxLine y.2 "Use FTB election procedures including any required amendment or additional information.",
   taxLine y.2 "Government Code chapter 3.5 does not govern those procedures."]

def localReceivableRows (x : FirmPartner.Hot) : List EstimateLine :=
  [[clause True False (.signedDollars (FirmPartner.receivables true x))],
   taxLine (x.foreignStock1248 > 0) "Omit §1248 stock from unrealized receivables." ++
    baseLine (x.foreignStock1248 > 0) x.foreignStock1248,
   taxLine (x.naturalResources1254 > 0) "Omit §1254 property from unrealized receivables." ++
    baseLine (x.naturalResources1254 > 0) x.naturalResources1254]

theorem net_receivable_difference (x : FirmPartner.Hot) :
    FirmPartner.receivables false x - FirmPartner.receivables true x =
      (x.foreignStock1248 : Int) + x.naturalResources1254 := by
  simp [FirmPartner.receivables]
  omega

theorem two_majority_candidates :
    succeeded (.merger ⟨5001,5000⟩ true none) = some false ∧
    succeeded (.merger ⟨5001,5001⟩ true none) = none ∧
    succeeded (.merger ⟨5001,5001⟩ true (some false)) = some false ∧
    succeeded (.division ⟨5001,5001⟩) = some true := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
