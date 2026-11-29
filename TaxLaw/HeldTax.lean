import TaxLaw.HoldingPurpose

namespace TaxLaw.HeldCompany
open SourceReading Lean

structure Filing where
  firm : Corp.Corporation2025
  rents : RentBook
  dividends : Dividends
  netAdjustmentsOnlyCoveredDomesticRentsAndServices : Bool
  deriving Repr, ToJson, FromJson
structure Assessment where
  adjustedGross : Nat
  countedPHCIncome : Nat
  rentExcluded : Bool
  creditableConsent : Nat
  carry : Nat
  following535 : Nat
  following545 : Nat
  corporation : Corp.Both
  deriving Repr, ToJson

def finish (x : Filing) : Except String Assessment := do
  let c := x.firm
  let a := x.rents
  let d := x.dividends
  let some h := c.us.retained | throw "Supply purpose, share attribution, earnings and other adjustments"
  if !x.netAdjustmentsOnlyCoveredDomesticRentsAndServices || !validBook a ||
    !d.followingDate.valid || d.followingDate.year != 2026 ||
    d.cashThisYear.type != .regular || (d.consent.specifiedAmount > 0 && d.electionPHC > 0) ||
    d.electionPHC > d.eligibleFollowingPayment ||
    h.adjustedOrdinaryGross + h.holdingIncome + h.dividendsPaid535 + h.dividendsPaid545 != 0 then
    throw "One domestic C return. Clear separately derived §543 and §561 entries. Verify rent costs, dividend carry, preference, and consent. No mixed PHC consent/post-year election."
  let before ← Corp.calculate {c with us := {c.us with retained := none}}
  let net := before.federal.beforeLoss - before.federal.netTax + h.other545 - h.allowablePrecedingLoss545
  let tests := forRent d net
  let data := {h with adjustedOrdinaryGross := adjustedGross a,holdingIncome := classifiedIncome a tests,
                      dividendsPaid535 := for535 d,dividendsPaid545 := for545 d net}
  let final ← Corp.calculate {c with us := {c.us with retained := some data}}
  return ⟨adjustedGross a,data.holdingIncome,excludeRent a tests,consentAmount d.consent,
    carryAmount d, following d,afterPHC d net,final⟩

def estate (amount := 30000) (day := 15) (delayed := 0) : Filing :=
  let c := Cases.retainedCompany 5800
  let updated := c.us.retained.map (fun h =>
    {h with adjustedOrdinaryGross := 0,holdingIncome := 0,dividendsPaid535 := 0,dividendsPaid545 := 0,
            beyondReasonableNeeds := false,establishedAvoidance := some false})
  let firm := {c with us := {c.us with retained := updated}}
  let data : RentBook := ⟨320000,180000,40000,62000,0,0⟩
  let earnings : Dividends := ⟨⟨.regular,amount,true,false,0⟩,⟨false,false,0,0,0,0⟩,
    delayed,⟨2026,4,day⟩,delayed,⟨0,0⟩,⟨0,0⟩⟩
  ⟨firm,data,earnings,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem distribution_changes_company_tax :
    let f := fun p => (finish p).toOption.map (fun r => r.corporation.netTax)
    f (estate 29999) = some 36387 ∧ f (estate 30000) = some 27984 ∧
      f (estate 25000 15 7000) = some 27984 ∧ f (estate 25000 16 7000) = some 37387 := by
  decide +kernel
end TaxLaw.HeldCompany
