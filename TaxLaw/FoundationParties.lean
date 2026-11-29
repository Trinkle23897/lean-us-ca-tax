import TaxLaw.CorrectionPeriods

namespace TaxLaw.CharityDuty
open SourceReading Lean

inductive Relationship where
  | spouse | ancestor | descendant (degrees : Nat) | theirSpouse (degrees : Nat) | other
  deriving Repr, FromJson, ToJson
def family : Relationship → Bool
  | .spouse | .ancestor => true
  | .descendant d | .theirSpouse d => 1 ≤ d && d ≤ 3
  | .other => false

inductive Party where
  | substantial | manager4946b1 | ownerOfSubstantial (interestBP : Nat)
  | relativeOfIndividualABC (relation : Relationship)
  | entityHeldByABCD (interestBP : Nat)
  | relatedFoundation | governmentOfficial | other
  deriving Repr, ToJson, FromJson
def barred (purpose : Event) : Party → Bool
  | .substantial | .manager4946b1 => true
  | .ownerOfSubstantial a => decide (a > 2000)
  | .relativeOfIndividualABC q => family q
  | .entityHeldByABCD a => decide (a > 3500)
  | .relatedFoundation => purpose == .excessBusiness
  | .governmentOfficial => purpose == .selfDeal
  | .other => false

def disallowed : Article "US:4946" :=
  ⟨direct (fun _ => true) (fun q : Event × Party => barred q.1 q.2)⟩
theorem relation_is_event_specific :
    barred .selfDeal .governmentOfficial ∧ !barred .excessBusiness .governmentOfficial ∧
    !barred .selfDeal (.entityHeldByABCD 3500) ∧ barred .selfDeal (.entityHeldByABCD 3501) ∧
    barred .selfDeal (.relativeOfIndividualABC (.theirSpouse 3)) ∧
    !barred .selfDeal (.relativeOfIndividualABC (.descendant 4)) := by decide +kernel

inductive Interaction where
  | saleOrLease (legacyOfficeException : Bool)
  | donatedProperty (assumedLien lienByDisqualifiedWithinTenYears : Bool)
  | loanOrGoodsToFoundation (free usedExclusivelyForCharity : Bool)
  | loanFromFoundation
  | goodsFromFoundation (noBetterThanPublic : Bool)
  | personalServices (necessaryAndReasonable : Bool) (excessPayment : Nat)
  | corporateChange (sameClassTerms atLeastFair : Bool)
  | useOfAssets
  | promiseToOfficial (onlyPostGovernmentEmployment : Bool) (stopsInDays : Nat)
  deriving Repr, ToJson, FromJson

def violates (government : Bool) : Interaction → Bool
  | .saleOrLease excepted => !excepted
  | .donatedProperty takes recent => takes || recent
  | .loanOrGoodsToFoundation free devoted => !(free && devoted)
  | .loanFromFoundation | .useOfAssets => true
  | .goodsFromFoundation publicBasis => !publicBasis
  | .personalServices genuine excess => government || !genuine || excess > 0
  | .corporateChange same fair => !(same && fair)
  | .promiseToOfficial after days => government && !(after && days ≤ 90)

structure Act where
  relationship : Party
  act : Interaction
  official : Bool
  officialKnows : Bool
  exceptedOfficialTransaction : Bool
  participatingBeyondManagerCapacity : Bool
  amountGiven : Nat
  amountReceived : Nat
  peakValueGivenOrReceived : Nat
  annualRuleFacts : Taxable
  deriving Repr, ToJson, FromJson

def official (q : Act) :=
  q.official || (match q.relationship with | .governmentOfficial => true | _ => false)
def taxableSelf (q : Act) :=
  (official q || barred .selfDeal q.relationship) && violates (official q) q.act &&
    !(official q && q.exceptedOfficialTransaction)
def liabilityOfParty (q : Act) :=
  taxableSelf q && q.participatingBeyondManagerCapacity && (!official q || q.officialKnows)
def involved (higher : Bool) (q : Act) :=
  let actual := if higher then q.peakValueGivenOrReceived else max q.amountGiven q.amountReceived
  match q.act with
  | .personalServices true excess => if !official q then excess else actual
  | _ => actual
def selfTax (q : Act) : Taxable :=
  {q.annualRuleFacts with
    event := .selfDeal,
    initialAmountEachRequiredPeriod := List.replicate q.annualRuleFacts.initialAmountEachRequiredPeriod.length (involved false q),
    additionalAmountAtClose := involved true q}

structure Conduct where
  qualifiesAsSelfDealing : Bool
  testedPartyLiable : Bool
  initialBase : Nat
  closeBase : Nat
  levy : Option Charges
  deriving Repr, ToJson, DecidableEq
def selfDeal (q : Act) : Except String Conduct := do
  let f := q.annualRuleFacts
  if !admissible f || f.event != .selfDeal || f.initialAmountEachRequiredPeriod.any (· != 0) ||
      f.additionalAmountAtClose != 0 || q.peakValueGivenOrReceived < max q.amountGiven q.amountReceived then
    throw "Use zero placeholders for separately derived per-year bases. Establish valuation (including use value), attribution, legal correction and a single participant."
  let cost ← collect (selfTax q)
  let active := liabilityOfParty q
  return ⟨taxableSelf q,active,involved false q,involved true q,if active then some cost else none⟩
def selfAssessment : Article "US:4941" :=
  ⟨direct liabilityOfParty (fun q => (selfDeal q).toOption)⟩

def advisoryFee (days := 205) (reasonable := true) : Act :=
  let v := {fixed .selfDeal days with initialAmountEachRequiredPeriod := [0],additionalAmountAtClose := 0}
  ⟨.substantial,.personalServices reasonable 20000,false,false,false,true,75000,55000,75000,v⟩

theorem excessive_part_only (q : Act) (excess : Nat) (no : !official q)
    (services : q.act = .personalServices true excess) :
    involved true q = excess ∧ involved false q = excess ∧
      (excess = 0 → !taxableSelf q) := by simp_all [involved,taxableSelf,violates]

structure SplitTrust where
  taxableWithDeduction : Bool
  allUnexpiredCharitable : Bool
  exceptedBalance : Bool
  incomeAllCharitableRemainderNone : Bool
  deductedValue : Nat
  allAmountsValue : Nat
  deductionForEveryRemainderNoIncome : Bool
def limitedTrust (s : SplitTrust) :=
  (s.incomeAllCharitableRemainderNone && 5*s.deductedValue ≤ 3*s.allAmountsValue) ||
    s.deductionForEveryRemainderNoIncome
def reachesTrust (s : SplitTrust) : List Nat :=
  if s.allUnexpiredCharitable then [501]
  else if s.exceptedBalance then []
  else [507,508,4941,4945] ++ if limitedTrust s then [] else [4943,4944]
def trustScope : Article "US:4947" :=
  ⟨direct SplitTrust.taxableWithDeduction reachesTrust⟩
end TaxLaw.CharityDuty
