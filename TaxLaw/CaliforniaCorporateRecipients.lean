import TaxLaw.CompanyBusinessTests
import TaxLaw.CorporateGiftsAndRemainders
import TaxLaw.GiftDisposition

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Charity

def corporationDoneeRows (o : Organization) : List Finding :=
  let publicGift := match o with | .government b => b | _ => false
  let flags := match o with
    | .charity domestic purpose profits lobby election trust localUse =>
      [true,domestic,purpose,profits,lobby && election,trust && localUse]
    | _ => []
  let flag := fun (i : Nat) => (flags[i]?).getD false
  let veteran := match o with | .warVeterans a b => some (a,b) | _ => none
  let ins := instructionIf
  [ins (donee true true o) "Eligible contribution to or for the use of this recipient." ++ amountIf (!donee true true o) 0,
   ins publicGift "Qualified government. Exclusively public purpose.",
   ins (flag 0) "Corporation, trust, chest, fund or foundation.",
   ins (flag 1) "Created or organized in the United States or a possession, or under qualifying law.",
   ins (flag 2) "Exclusive permitted purposes. Apply §23701d(b) for amateur sports.",
   ins (flag 3) "No private inurement.",
   ins (flag 4) "No disqualifying lobbying or electoral intervention.",
   ins (flag 5) "Corporation's trust, chest, fund or foundation gift used only for permitted purposes in the US or its possessions.",
   ins veteran.isSome "War veterans' organization, auxiliary, trust or foundation.",
   ins (veteran.any (·.1)) "Domestic organization.",
   ins (veteran.any (·.2)) "No private inurement.",
   ins (match o with | .burial eligible noPrivate => eligible && noPrivate | _ => false)
     "Qualifying members-only or burial-only cemetery organization without private inurement."]

def partialRows (p : Partial) : List Finding :=
  [amountIf true (partialAmount p) ++ instructionIf (!p.whole) "Direct transfers include rights of use. Apply the trust measure absent exception.",
   instructionIf (exceptionalPart p) "Exception to hypothetical trust limit.",
   instructionIf p.residenceOrFarmRemainder "Residence or farm remainder.",
   instructionIf p.undividedPortion "Undivided share of entire interest.",
   instructionIf p.qualifiedConservation "Qualified §24357.7 contribution.",
   instructionIf true "1977–78 amendments govern transfers after 1976 and before June 14, 1977.",
   instructionIf true "1981–82 amendments cover tax years beginning from 1982."]

def attachedLiabilityRows (p : Liability) : List Finding :=
  let hit := p.assumedOrSubject
  [amountIf true (reduceDebt p),
   amountIf hit p.interestAfterGift,
   amountIf hit p.bondFinancingBefore,
   amountIf hit (min p.bondFinancingBefore p.bondInterestBeforeNotTaxable)]

structure StadiumPayment where
  educational170 : Bool
  higher3304 : Bool
  otherwiseAllowedButForPurchaseRightAtInstitutionStadium : Bool
  total : Nat
  actualTickets : Nat
  deriving Repr, ToJson, FromJson

def rightToSeats (p : StadiumPayment) :=
  p.educational170 && p.higher3304 && p.otherwiseAllowedButForPurchaseRightAtInstitutionStadium &&
    p.actualTickets≤p.total

def stadiumRows (p : StadiumPayment) : List Finding :=
  let ok := rightToSeats p
  [amountIf ok (seating true p.total p.actualTickets),
   instructionIf ok "Treat 80% of the qualifying amount as a contribution.",
   instructionIf (p.educational170 && p.higher3304) "Paid to or for eligible institution.",
   instructionIf p.educational170 "§170(b)(1)(A)(ii) organization.",
   instructionIf p.higher3304 "§3304(f) higher education.",
   instructionIf p.otherwiseAllowedButForPurchaseRightAtInstitutionStadium "Direct or indirect right to buy tickets.",
   amountIf ok p.actualTickets ++ amountIf ok (p.total-p.actualTickets)]

def athleticsCA : StadiumPayment := ⟨true,true,true,5000,2000⟩
def donorBenefitRows (x : Nat × Bool × Bool × Bool) : List Finding :=
  [optionalAmount (preserveGrant x.1 x.2.1 x.2.2.1 x.2.2.2),
   instructionIf x.2.1 "Prospective market from educational use does not bar §§23606 or 24357.8.",
   instructionIf x.2.2.1 "Favorable public image does not bar an otherwise allowed claim."]

structure CorporateGivingBase where
  netAfterDeductions : Int
  deducted23802e : Nat
  deductedGifts : Nat
  article2Deductions : Nat
  retained24407Through24409 : Nat
  qualifying2025BeforeCeiling : Nat
  previousOrdinary : List CorporateVintage
  unexpiredQualifiedFarmerBalances : List CorporateVintage
  nativeCorporation : Bool := false
  deriving Repr, ToJson, FromJson

def giftLimitBase (x : CorporateGivingBase) :=
  x.netAfterDeductions + x.deducted23802e + x.deductedGifts +
    (x.article2Deductions-x.retained24407Through24409 : Nat)

/-- For calendar 2025 only pre-sunset §170(b)(2)(B) vintages
    can use the additional 100% limit. Eligibility attaches to the
    contribution year. Balances are net of intervening use and NOL adjustments. -/
def roomForGifts (x : CorporateGivingBase) : Option (Nat × Nat) := do
  let prior := x.previousOrdinary
  let old := x.unexpiredQualifiedFarmerBalances
  if x.retained24407Through24409>x.article2Deductions || !validPrior true (prior.map generic) ||
    old.any (fun v => v.year<2010 || v.year>2014) || !(old.map (·.year)).Nodup then return ← none
  let ordinary := (companyAmounts (giftLimitBase x) x.qualifying2025BeforeCeiling prior).beforeItemization
  return (ordinary, min ((giftLimitBase x).toNat-ordinary) (old.map (·.remaining)).sum)

def annualGivingRows (x : CorporateGivingBase) : List Finding :=
  let q := roomForGifts x
  [balanceIf q.isSome (giftLimitBase x) ++ optionalAmount (q.map (·.1)) ++
     reviewIf q.isNone "Verify ordinary and special carry vintages and add-backs.",
   amountIf true x.deducted23802e,
   amountIf true x.deductedGifts,
   amountIf q.isSome (x.article2Deductions-x.retained24407Through24409),
   optionalAmount (q.map (·.2)),
   instructionIf true "From January 1, 2010 qualifying farm land must remain available for agricultural or livestock production.",
   instructionIf true "The January 1, 2015 version of §170(b)(2)(B)(iii) ends new claims for years starting after 2014. Honor fifteen-year carry.",
   instructionIf x.nativeCorporation "Exclude the §170(b)(2)(C) expansion.",
   instructionIf true "Apply §170(d)(2) since 1996. Use current, then oldest ordinary excess within five years." ++
     optionalAmount (q.map fun t => t.1+t.2)]

def savedFarmLimit : CorporateGivingBase :=
  ⟨75000,0,15000,12000,2000,15000,[],[⟨2010,25000⟩],false⟩

theorem special_vintage_expires :
    roomForGifts savedFarmLimit = some (10000,25000) ∧
    roomForGifts {savedFarmLimit with unexpiredQualifiedFarmerBalances := [⟨2009,25000⟩]} = none ∧
    roomForGifts {savedFarmLimit with unexpiredQualifiedFarmerBalances := [⟨2015,25000⟩]} = none ∧
    seating true athleticsCA.total athleticsCA.actualTickets = 2400 ∧
    seating false athleticsCA.total athleticsCA.actualTickets = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
