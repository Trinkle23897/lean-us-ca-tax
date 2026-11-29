import TaxLaw.FeeOffer
namespace TaxLaw.TraderRights
open SourceReading Lean
def litigation (x : Party) : Except String Costs := do
  let t := x.timing
  let ord := (t.offersInChronologicalOrder.map (·.whenMade))
  if !x.costsDuring2025OnlyProofOfRatesAndAmounts || standardRate x.jurisdiction == 0 ||
      (ord.zip ord.tail).any (fun (earlier,later) => later < earlier) || (x.governmentEstablishedSubstantialJustification && x.taxpayerProvedUnjustified) ||
      (x.declaratory && t.liabilityAmountAtIssue) ||
      x.courtDeterminedSpecialHigherRateCents.any (· < standardRate x.jurisdiction) then
    throw "Review venue, burden and findings, admissible fees, indexed or special rate, and qualified offer order."
  return awardLimit x
-- Use relative day indices from a common arbitrary origin.
def negotiation (judgment : Nat) : Party :=
  ⟨.irs,true,true,false,false,false,true,false,true,
    ⟨1,250,some 280,false,true,judgment,[⟨20,110,none,true,1500000⟩,⟨135,225,none,true,1400000⟩]⟩,
    none,[⟨130,37500,10,true,20000⟩,⟨135,39000,8,true,50000⟩,⟨168,25000,1,false,0⟩],true⟩
def merits (sales carried : Bool) : Party :=
  { negotiation 1400100 with
    jurisdiction := if sales then .sales else .irs
    governmentEstablishedSubstantialJustification := false
    prevailedOnAmountOrSignificantIssues := true
    taxpayerProvedUnjustified := carried }
theorem cost_gate (x : Party) (h : !courtOpen x) :
    (awardLimit x).discretionaryMaximumCents = 0 := by simp [awardLimit,since,h]
theorem per_item_bound (i : Session) (start rate : Nat) :
    permittedItem start rate i ≤ rate*i.wholeHours+i.otherPermittedLitigationCents := by
  unfold permittedItem; split
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) _
  · omega
end TaxLaw.TraderRights
