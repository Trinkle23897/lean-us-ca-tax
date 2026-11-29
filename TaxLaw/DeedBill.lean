import TaxLaw.TransferInstruments
namespace TaxLaw.LocalLevies
open SourceReading Procedure Merchants Lean
def blocks (taxableCents : Nat) := if taxableCents ≤ 10000 then 0 else (taxableCents+49999)/50000
theorem threshold (n : Nat) : blocks n=0 ↔ n≤10000 := by unfold blocks;split <;> omega
theorem started_block (n remainder : Nat) (h : 0<n) (a : 0<remainder) (b : remainder<50000) :
 blocks (50000*n+remainder)=n+1 := by unfold blocks;split <;> omega
inductive Locality where
 | unincorporatedOrNoCity
 | cityHalf
 | separateCity (verifiedIndependentCents : Nat)
 deriving Repr,ToJson,FromJson
structure Bill where
 assessedBlocks : Nat
 countyBeforeCredit : Nat
 creditHalfCents : Nat
 countyHalfCents : Nat
 cityHalfCents : Nat
 totalCents : Nat
 deriving Repr,ToJson,DecidableEq
def allocate (basis : Nat) (l : Locality) : Bill :=
 let n := blocks basis
 let full := n*55
 match l with
 | .unincorporatedOrNoCity => ⟨n,full,0,2*full,0,full⟩
 | .cityHalf => ⟨n,full,full,full,full,full⟩
 | .separateCity c => ⟨n,full,0,2*full,2*c,full+c⟩
theorem shares_add (a : Nat) (l : Locality) :
 let r := allocate a l
 r.countyHalfCents+r.cityHalfCents=2*r.totalCents := by
 cases l <;> simp only [allocate] <;> omega
theorem conforming_tax_included (x : Nat) :
 (allocate x .cityHalf).totalCents = (allocate x .unincorporatedOrNoCity).totalCents := rfl
structure Deed where
 signed : Date
 countyAdopted11911SingleSiteAndOrdinancesVerified : Bool
 coveredRealtyConveyance : Bool
 locality : Locality
 considerationOrValueCents : Nat
 remainingLiensCents : Nat
 foreclosure : Option Foreclosure
 possibleExceptions : List Ground
 completeFactsForAllExceptions : Bool
 deriving Repr,ToJson,FromJson
def transfer (x : Deed) : Except String Bill := do
 if !x.signed.valid || !x.countyAdopted11911SingleSiteAndOrdinancesVerified || !x.completeFactsForAllExceptions then
   throw "Confirm the date, local enactments, independent taxes, valuation and all exceptions."
 let results := x.possibleExceptions.map (exception x.signed)
 if results.contains (some true) || !x.coveredRealtyConveyance then return allocate 0 x.locality
 if results.contains none then throw "Review the version of the claimed exemption."
 let value := x.considerationOrValueCents
 let basis ← match x.foreclosure with
  | none => pure (value-x.remainingLiensCents)
  | some f => do
    if x.remainingLiensCents>0 then throw "Resolve overlapping liens and unpaid debt."
    let some net := excess f value | throw "Document grantee, consideration and unpaid debt."
    pure net
 return allocate basis x.locality
def exampleDeed (priceCents : Nat) : Deed :=
 ⟨⟨2025,7,1⟩,true,true,.cityHalf,priceCents,0,none,[],true⟩
def bank (additional : Nat) : Deed :=
 { exampleDeed (40500000+additional) with foreclosure := some ⟨true,true,40000000,400000,100000⟩ }
def recordDocument (taxable paid signedFaceDeclaration includesLiensStatement doubtsPayment : Bool) :=
 let record := !taxable || paid && signedFaceDeclaration && includesLiensStatement
 (record,record && !doubtsPayment)
def deed_11911 : Article "CA:11911" :=
  ⟨onFacts transfer⟩
def number_11911_1 : Article "CA:11911.1" :=
  ⟨onFacts (fun q : Bool × Bool × String =>
    let (requires,omittedOrErroneous,legalDescription) := q
    (requires && omittedOrErroneous,legalDescription,"Validity unaffected. No liability for number error or omission."))⟩
def countyCredit_11931 : Article "CA:11931" :=
  ⟨onFacts (fun q : Nat × Locality =>
    let (baseCents,city) := q
    allocate baseCents city)⟩
def recordFace_11932 : Article "CA:11932" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (countyOrdinance,taxable,submitted,showsTax,showsCityOrUnincorporated) := q
    countyOrdinance && taxable && submitted && !(showsTax && showsCityOrUnincorporated))⟩
def recording_11933 : Article "CA:11933" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (taxable,paid,declared,contents,reasonToDoubt) := q
    recordDocument taxable paid declared contents reasonToDoubt)⟩
def refund_11934 : Article "CA:11934" :=
  ⟨direct (fun claim : Bool => claim) (fun _ => "Division 1 Part 9 Chapter 5 beginning with RTC 5096 governs.")⟩
def appeal_11935 : Article "CA:11935" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (processAdopted,_finalAdministrativeOrJudicialValuation) := q
    (processAdopted,false))⟩
end TaxLaw.LocalLevies
