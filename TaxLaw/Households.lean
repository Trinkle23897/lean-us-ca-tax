import TaxLaw.Income
import California.Examples

namespace TaxLaw.Cases
open TaxCode.Individual California.Examples Personal

def baseline : Input := {base := owner}

def catastrophe (major priorCA : Bool) : Input :=
  {baseline with casualties? := some (Casualty.sample major priorCA)}

def operator (op : SE.Allocation) (profit : Nat := 60000) (employee : Bool := false) : Input :=
  let h := {worker with
    filing := .mfj, spouse := some {age := 35},
    wages := 200000, wagesSpouse := 0, seIncome := (profit:Int)}
  {base := {owner with household := h},
   wageBases := some ⟨⟨176100,200000⟩,⟨0,0⟩⟩, selfEmployment? := some ⟨op,profit,employee⟩}

/-- Artificial grant facts augment the arithmetic examples in the
    2025 IRS Instructions for Form 6251, lines 2i and 2k. -/
def statutory (price : Nat) : ISO.Grant :=
  { employmentPurpose := true, issuerAndStockInEmployerGroup := true,
    planSharesAndEmployeesSpecified := true, adopted := ⟨2022,6,1⟩, shareholdersApproved := ⟨2022,7,1⟩,
    granted := ⟨2023,1,3⟩, firstExercisable := ⟨2024,1,3⟩, expiry := ⟨2032,12,31⟩,
    strike := price, grantFMV := price, goodFaithValuationError := false,
    lifetimeExerciseByEmployeeOnly := true, transferableOnlyAtDeath := true,
    votingPowerOverTenPercentAfterAttribution := false, optedOut := false, election83i := false,
    priorFirstExercisableValue := 0 }

def exercise (year cost fmv count : Nat) : ISO.Exercise :=
  let day : Date := ⟨year,3,13⟩
  { grant := statutory cost, firstExercisableShares := count,
    continuousEmploymentFromGrant := true, lastEmployment := day, disabled22e3 := false,
    exercised := day, shares := count, optionCostPerShare := 0, valueAtExercise := fmv,
    rightsFree := some ⟨day,fmv⟩, filed83b := none, sales2025 := [] }

def highISO := exercise 2025 100 400 1000
def isoHeld := {baseline with option := some highISO}
def isoSold := {baseline with option := some {highISO with sales2025 := [⟨⟨2025,6,1⟩,1000,280000⟩]}}
def nonresidentExercise := {isoHeld with
  base := nonresidentCase, optionSource := some ⟨none,⟨350,500⟩,true⟩}
def moved (intoCA : Bool) : Input :=
  let dates := if intoCA then (California.Date.mk 2025 5 1,California.Date.mk 2025 12 31)
                         else (California.Date.mk 2025 1 1,California.Date.mk 2025 4 30)
  {base := {nonresidentCase with california :=
     {nonresidentCase.california with residence := .partYear ⟨40000,0⟩}},
   option := some {highISO with sales2025 := [⟨⟨2025,6,1⟩,1000,500000⟩]},
   optionSource := some ⟨some dates,⟨350,500⟩,true⟩}
def isoBoth := {baseline with option := some {exercise 2024 100 1000 200 with
  sales2025 := [⟨⟨2025,1,18⟩,100,75000⟩,⟨⟨2025,4,21⟩,100,60000⟩]}}
def restricted := {highISO with rightsFree := none}
def election30 := {restricted with filed83b := some ⟨2025,4,12⟩}

/-- Same combined spending. Compare one educator paying all $600 with
    two educators each paying $300. Both jobs satisfy the 900-hour test. -/
def teach (split : Bool) : Input :=
  let h := {worker with filing := .mfj, spouse := some {age := 35}, wagesSpouse := 45000}
  let teacher := fun n => (⟨true,900,n,0⟩ : Educator.Teacher)
  {baseline with
    base := {owner with household := h},
    educators := some ⟨teacher (if split then 300 else 600), some (teacher (if split then 300 else 0))⟩}

/-- Identical wages and long-term gain. Only the §1411 classification changes. -/
def proceeds (active : Bool) : Input :=
  let item := if active then Investment.Item.activeInterest 100000 10000
              else .disposition 100000 .investment
  {baseline with base := {owner with household := {worker with wages := 1200000, longTermGains := 100000}},
                 investment := some ⟨[⟨item,false⟩],0⟩}

def startup (issue : Date) : QSBS.Stock :=
  { issued := issue, sold := ⟨2025,8,10⟩, gain := 1000000, issueBasisForLimit := 10000,
    priorUsed := 0, acquisition := .money, atIssue := .domesticC, groupMaximumBefore := 1000000,
    groupImmediatelyAfter := 1010000, reportingAgreement := true, periodsCoverSubstantiallyAll := true,
    periods := [⟨.domesticC, false, 100, 0, [(.other,80)], 0, true, 10, 10⟩],
    openingValueBeforeRedemptions := 1000000, purchases := [],
    empowermentZoneGain := false, offsettingShortPosition := false }
def founder (y : Nat) := {baseline with smallStock := some (startup ⟨y,3,1⟩)}
-- Sale May 2. June 30 is day 60, July 1 is outside the period.
def rollover (i : Nat) : Input :=
  let issued := if i == 3 then California.Date.mk 2024 11 2
    else if i == 4 then California.Date.mk 2024 11 1 else California.Date.mk 2021 7 5
  let old := {startup issued with
    sold := ⟨2025,5,2⟩, gain := 60000, issueBasisForLimit := 40000, groupImmediatelyAfter := 1040000}
  let second := if i == 1 then California.Date.mk 2025 7 1 else California.Date.mk 2025 6 30
  let newCost := if i == 2 then 80000 else 40000
  let purchases := [Roll.Replacement.mk ⟨2025,5,8⟩ 20000 0 (some true),⟨second,newCost,0,some true⟩]
  {baseline with rollover? := some ⟨old,100000,true,true,purchases⟩}

def lossOffset := {baseline with
  base := {owner with household := {worker with shortTermGains := -5500}}
  smallStock := some {startup ⟨2016,3,1⟩ with gain := 5000}}

/-- Pub. 550 (2025), Example 1, plus a separate cross-year IRA case. -/
def wash550 : Trade.Lot :=
  ⟨⟨2024,9,20⟩,⟨2025,1,3⟩,100,4000,5000,5000,⟨2024,12,1⟩,⟨2025,2,5⟩,true,false,
    [⟨⟨2024,12,13⟩,50,5500,true,false⟩,⟨⟨2024,12,20⟩,25,4500,true,false⟩]⟩
def washIRA (januaryDay : Nat) :=
  {wash550 with
    sold := ⟨2025,12,20⟩, reviewedThrough := ⟨2026,1,31⟩, caFollowsIraTreatment := true,
    purchases := [⟨⟨2026,1,januaryDay⟩,100,3750,true,true⟩]}
def differentBasis := {baseline with trade := some {wash550 with caBasisPerShareCents := 7000}}

def feie := {baseline with
  base := {owner with household := {worker with wages := 170000}},
  foreignHead := some ⟨true,.presence true 335,365,150000⟩ }
def loans : Mortgage.Debtor := ⟨[⟨⟨2020,8,11⟩,none,1000000⟩],0⟩
def mortgage := {baseline with
  base := {owner with household := {worker with mortgageInterest := 40000}},
  mortgage := some loans }
def retirement : Early.Withdrawal :=
  ⟨.simple ⟨2024,3,1⟩,⟨1990,2,1⟩,⟨2025,3,1⟩,20000,2000,.ordinary⟩
def simple := {baseline with
  base := {owner with household := {worker with iraDistributions := 20000}}, withdrawal := some retirement}
def interestKid : Family.InterestOnly := ⟨10,false,5000,true,false,false,true⟩
def parentElects := {baseline with parent := [interestKid]}
def childFiler : Input :=
  let us : California.ChildTax := ⟨6000,0,0,.single,84250,13455⟩
  let ca : California.ChildTax := ⟨6000,0,0,.single,94294,(California.regularTax .single 94294).toNat⟩
  { base := {owner with
      household := {filing := .single, head := {age := 10}, canBeClaimedAsDependent := true,
                    taxableInterest := 6000},
      california := {owner.california with child := some ca}},
    child := some ⟨true,true,false,10000,0,us⟩ }

def supportCase (payer preTCJA cessation : Bool) : Input :=
  {baseline with alimony := some {
    instrument := {executed := ⟨if preTCJA then 2018 else 2022,12,31⟩, document := .writtenSeparation}
    payments := [
      {day := ⟨2023,6,20⟩, cash := 50000},
      {day := ⟨2024,6,20⟩, cash := 39000},
      {day := ⟨2025,6,20⟩, cash := 28000}]
    payer, ceasedOnDeathOrPayeeRemarriage := cessation,
    verifiedCompleteHistoryTinNoTrustOrOtherInstruments := true }}

def samples : List (String × Input) :=
  [("worker", baseline), ("joint", {base := exampleCase}), ("540nr", {base := nonresidentCase}),
   ("family", {base := youngFamily}), ("iso-held", isoHeld), ("iso-sold", isoSold),
   ("support-old", supportCase true true false), ("support-ca", supportCase true false false),
   ("support-received", supportCase false false false), ("support-stop", supportCase true false true),
   ("iso-540nr",nonresidentExercise),("iso-move-in",moved true),("iso-move-out",moved false),
   ("irs-6251-wait", {baseline with option := some (exercise 2025 10 25 100)}),
   ("irs-6251-two-sales", isoBoth), ("iso-restricted", {baseline with option := some restricted}),
   ("iso-83b", {baseline with option := some election30}),
   ("teachers-one", teach false), ("teachers-both", teach true),
   ("portfolio-gain", proceeds false), ("active-interest", proceeds true),
   ("qsbs-half", founder 2006), ("qsbs-three-quarters", founder 2010), ("qsbs-full", founder 2016),
   ("qsbs-loss", lossOffset),
   ("irs-wash", {baseline with trade := some wash550}), ("different-basis",differentBasis),
   ("ira-day-30",{baseline with trade := some (washIRA 19)}),
   ("ira-day-31",{baseline with trade := some (washIRA 20)}),
   ("feie", feie), ("mortgage", mortgage), ("simple", simple), ("8814", parentElects), ("8615", childFiler),
   ("ftc-election", {baseline with
     base := {owner with household := {worker with ordinaryDividends := 3000}},
     foreignCredit := .election904j true true 300}),
   ("ftc-limit", {baseline with
     base := {owner with federalItemize := some false},
     foreignCredit := .forms1116 [⟨.general,5000,20000,84250⟩] [⟨.general,5000,20000,100000⟩]}),
   ("amt-credit", {baseline with
     base := {owner with california := {owner.california with claims := {priorAMT := 8000}}},
     credits := {priorAMTAvailable8801Line21 := 20000}}),
   ("aptc", {baseline with
     base := {owner with household := {worker with wages := 50000, marketplacePremium := 8000, benchmarkPremium := 8200}},
     credits := {premiumAdvances := 7900}})]

/-- Matched synthetic facts for 2025. Two runs change just the use
    of the $12,000 proceeds, keeping interest and ISO exercise fixed. -/
def loanProceeds (improved : Bool) : Input :=
  let k := Interest.ftbLoan false
  {isoHeld with
    base := {owner with
      household := {worker with wages := 150000, stateLocalTaxes := 19500},
      california := resident 19500},
    homeLoan? := some {k with loan := {k.loan with tracedAcquisition := improved}}}

def refinance (protectedTerm : Bool) : Input :=
  {baseline with
    base := {owner with household := {worker with wages := 175000}},
    homeLoan? := some (Interest.refiLoan protectedTerm)}

def marginCase (us ca : Nat) : Input :=
  {baseline with
    base := {owner with
      household := {worker with
        wages := 240000, stateLocalTaxes := 23000, taxableInterest := 1000,
        ordinaryDividends := 2000, qualifiedDividends := 2000,
        shortTermGains := 1000, longTermGains := 20000},
      california := resident 23000,
      federalItemize := some true, californiaItemize := some true},
    investmentLoan? := some ⟨17000,⟨6200,1800,2700,300⟩,us,ca,true⟩}

end TaxLaw.Cases
