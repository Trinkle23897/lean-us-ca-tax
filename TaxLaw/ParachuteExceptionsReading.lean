import TaxLaw.ParachuteAllocationExamples

namespace TaxLaw.CorporateEarningsLaw
open California (Date)

def approvalRows (s : ParachutePackage) (p : ChangeAward) (ok : Bool) : List Finding :=
  let d := s.change.day
  let f := s.firm
  let small := small280G d f.memberBefore
  let canVote := ok && !small && private280G f p.impairsPreferredRights
  let vote := p.vote.filter (fun _ => canVote)
  let ballot := vote.map (fun q => countBallot280G q false d)
  let amount := approvedAward s.change f p
  let excluded := fun plan => amountIf (ok && p.plan == plan) (grossAward p)
  [instructionIf (ok && f.exemptBeforeAndAfterUnderQ5) "Exempt organization before and after the change under Q/A-5 and 6.",
   amountIf (ok && small) (grossAward p) ++
     instructionIf (ok && small) "Individual member eligible under §1361(b), disregarding the alien test and actual election.",
   amountIf (canVote && amount > 0) amount,
   instructionIf canVote "No disqualifying publicly traded stock immediately before the change.",
   instructionIf (canVote && amount > 0) "Approval exempts the approved portion.",
   instructionIf (ok && f.publicEntities.any substantialEntityStock) "Public owner's stake reaches one third of its gross assets." ++
     instructionIf (ok && f.preferred1504a4Traded && !p.impairsPreferredRights) "Disregard protected §1504(a)(4) stock.",
   instructionIf vote.isSome "Vote must separately determine payment or retention. Approval of the transaction must be independent.",
   ratioIf (ballot.any (fun b => b.allEligibleVotes > 0))
       ((ballot.map (·.eligibleApprovingVotes)).getD 0) ((ballot.map (·.allEligibleVotes)).getD 1) ++
     instructionIf (ballot.any Severance.exemptVote) "Eligible approval exceeds three quarters.",
   instructionIf (ballot.any (·.adequateMaterialDisclosure)) "Before the vote each eligible holder received all material payment facts.",
   instructionIf (vote.any (fun q => q.shareholders.any (·.entity.isSome)))
     "Apply authorized-voter, separate owner vote, 1% and interested-person rules in Q/A-7.",
   instructionIf (ok && p.plan != .none) "Exclude the qualified plan payment from both tests.",
   excluded .trust401aExempt501a,excluded .annuity403a,excluded .simplified408k,excluded .simple408p]

def fractionalAmount (v : Option Rat) := shareIf v.isSome (v.getD 0).num.toNat (v.getD 0).den
def payeeRows (s : ParachutePackage) (p : ChangeAward) (ok : Bool) : List Finding :=
  let w := s.payee
  let active := ok && w.capacity != .outside
  let property := ok && (p.form == .vestedProperty || p.form == .vestedOption)
  let rate := discountRate280G p.terms s.change.day (dueWithoutAcceleration p)
  let years := match s.compensation with | .priorYears a => a.length | .newHire _ => 0
  [instructionIf (ok && disqualified280G w) "Disqualified individual within the 12-month determination period.",
   instructionIf active "Personal services as employee, independent contractor, director or equivalent.",
   instructionIf (active && w.offices.any eligibleOfficer) "Officer within the member's compensation-ranked cap." ++
     instructionIf (active && shareholder280G w) "Attributed stock value exceeds 1%." ++
     instructionIf (active && highlyPaid280G w) "Compensation rank and 2025 annualized pay threshold met.",
   instructionIf (active && w.capacity == .personalServiceEntity) "Treat this personal service entity as an individual." ++
     countIf active (highlyPaidCap w.peakEmployeesOfGroup) ++ amountIf active 160000,
   instructionIf ok "Apply Q/A-31 through 36 to valuation and base period.",
   fractionalAmount (if ok then annualBase280G s.change.day s.compensation else none),
   instructionIf ok "Include the changed corporation and qualifying related and predecessor entities.",
   instructionIf ok "Use gross-income compensation, including §911 amounts and citizen or resident equivalents.",
   countIf ok years ++ instructionIf (ok && years == 0) "Annualize qualifying pre-change compensation for a new hire.",
   instructionIf property "Use the Q/A-12 or 13 transfer and vesting date, independently of a §83(b) election.",
   dateIf property p.received,
   amountIf property p.amountOrVestedFairValue ++ amountIf property (grossAward p),
   ratioIf (ok && s.change.day.stamp < p.received.stamp && rate.isSome) (rate.getD 0) 10000 ++
     instructionIf ok "Discount at 120% AFR compounded semiannually. Reapply Q/A-33 after changes in uncertain payments.",
   countIf ok (s.firm.affiliateLinks1504IgnoringB.length+1) ++
     instructionIf ok "Aggregate §1504 affiliates without subsection (b). Apply the member exceptions for small firms and officer caps."]

-- EESA §§101,120 and IRS Notice 2008-94. The last possible
-- day of TARP authority preceded every covered 2025 event.
def emergencyAuthority280G (d : Date) := d.stamp ≥ 20081003 && d.stamp ≤ 20101003
theorem emergency_rule_closed_2025 (d : Date) (h : d.year = 2025) :
    emergencyAuthority280G d = false := by simp [emergencyAuthority280G,Date.stamp,h]; omega
def emergencySeveranceRows (event : Date) (ok : Bool) : List Finding :=
  let thenApplicable := emergencyAuthority280G event
  let old := fun msg => instructionIf thenApplicable msg
  [instructionIf (ok && !thenApplicable) "2025 separations fall outside the EESA authority period." ++
     reviewIf thenApplicable "Historical severance requires its own taxable-year computation.",
   old "Use covered executive for disqualified individual except in subsection (c).",
   old "Use applicable severance and the associated payments during an applicable employer year.",
   old "Use applicable employer for corporation.",
   old "Displace (b)(2)(C), (b)(4), (b)(5) and (d)(5).",
   old "Apply the special definitions.",
   old "Apply the §162(m)(5) meanings.",
   old "Test covered-executive severance.",
   old "Involuntary termination by the employer qualifies.",
   old "Separation in bankruptcy, liquidation or receivership qualifies.",
   old "Give the ordinary rule priority for a payment qualifying under both.",
   old "Apply authorized Treasury guidance.",
   old "Check acquisition, merger and reorganization coverage.",
   old "Coordinate §4999 and the two categories of parachute payments.",
   old "Account for recharacterized severance.",
   instructionIf ok "Reg. §1.280G-1 covers related corporations and personal service entities."]
end TaxLaw.CorporateEarningsLaw
