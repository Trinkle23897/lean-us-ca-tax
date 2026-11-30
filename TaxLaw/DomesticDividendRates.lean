import TaxLaw.CorporateSharePaths
import TaxLaw.RelatedDividends
import TaxLaw.UnenforceableDeduction

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

structure MemberElection where
  member : Nat
  first : Date
  last : Date
  credit901 : Bool
  deductionOfCreditableTaxes : Bool
  deriving Repr, FromJson, ToJson
def receiptYear (on : Date) (e : MemberElection) :=
  e.first.stamp ≤ on.stamp && on.stamp ≤ e.last.stamp
def mixed901 (on : Date) (members : List MemberElection) :=
  let applicable := members.filter (receiptYear on)
  applicable.any fun a => a.credit901 && applicable.any fun b =>
    b.deductionOfCreditableTaxes && a.member != b.member
structure AffiliateEarnings where
  same1504aGroupIgnoringB2AndCAtReceiptClose : Bool
  earningsYearEnd : Date
  sameGroupEveryDayOfEarningsYear : Bool
  includedLifeInsurer : Bool
  timelyParentElection : Bool
  revocationWithConsent : Bool
  lifeInsurerPayer : Bool
  noEarlierElectionAndExcludedSolely1563b2D : Bool
  memberYears : List MemberElection
  allMembersAndEarningsVintageVerified : Bool
  deriving Repr, FromJson, ToJson

-- The former (b)(1)(B)(ii) referred to §936. P.L. 115-141
-- removed that clause. No §936 election applies in the modeled year.
def affiliatedPayment (on : Date) (h : AffiliateEarnings) : ReplacementLaw.Affiliated :=
  ⟨h.same1504aGroupIgnoringB2AndCAtReceiptClose,h.earningsYearEnd,h.sameGroupEveryDayOfEarningsYear,
   mixed901 on h.memberYears,h.includedLifeInsurer,h.timelyParentElection,h.revocationWithConsent,
   h.lifeInsurerPayer,h.noEarlierElectionAndExcludedSolely1563b2D,on.valid2025⟩
def groupDividend243 (on : Date) (h : AffiliateEarnings) : Option Bool := do
  let applicable := (h.memberYears.filter (receiptYear on)).map (·.member)
  guard (on.valid2025 && h.allMembersAndEarningsVintageVerified &&
    h.memberYears.all (fun m => m.first.valid && m.last.valid && m.first.stamp ≤ m.last.stamp) &&
    applicable.eraseDups.length == applicable.length &&
    (!h.same1504aGroupIgnoringB2AndCAtReceiptClose || 2 ≤ applicable.length) &&
    (!h.lifeInsurerPayer || h.includedLifeInsurer))
  let (eligible,_) ← ReplacementLaw.subgroup (affiliatedPayment on h)
  return eligible

structure ReceivedLot where
  on : Date
  source : ReplacementLaw.PaymentBasis
  gross : Nat
  taxableDomesticOrDeemedDomestic : Bool
  sbicRecipient : Bool
  affiliate : Option AffiliateEarnings
  register : ShareRegister
  screening : Screening
  borrowing : DRD.Financing
  deriving Repr, FromJson, ToJson
def ricDividend : ReplacementLaw.PaymentBasis → Bool
  | .regulated854 _ => true
  | _ => false
def stake243 (x : ReceivedLot) : DRD.Stake :=
  if ricDividend x.source then ⟨0,0⟩ else shareStake x.register .direct .value243
def facts243 (x : ReceivedLot) : Option DRD.Domestic := do
  guard (x.on.valid2025 && validShareRegister x.register && totalWeight x.register .value243 > 0)
  let eligible ← ReplacementLaw.section243 (x.gross,x.source)
  let group ← (x.affiliate.map (groupDividend243 x.on)).getD (some false)
  -- §243(b)(2) preserves the §1504(b)(4) exclusion for a RIC.
  guard (!ricDividend x.source || !group)
  let taxable := match x.source with
    | .foreignDomesticEarnings _ => true
    | _ => x.taxableDomesticOrDeemedDomestic
  let s := x.screening
  guard (s.part == .us243 && s.grossDividend == eligible && screenValid s)
  let d : DRD.Domestic :=
    ⟨taxable,true,x.sbicRecipient,group,stake243 x,x.borrowing,
      holdingWithRisk s.period false,passesExempt s,s.disjointRelatedPayments+discBar s⟩
  guard (DRD.screened d)
  return d
def nominal243 (x : ReceivedLot) := (facts243 x).map DRD.domestic

def memberChoice (id : Nat) (credit deduction : Bool) : MemberElection :=
  ⟨id,⟨2025,1,1⟩,⟨2025,12,31⟩,credit,deduction⟩
def groupDividend (mixed : Bool) : ReceivedLot :=
  let h : AffiliateEarnings :=
    ⟨true,⟨2024,12,31⟩,true,true,true,false,true,false,
      [memberChoice 1 true false,memberChoice 2 false mixed],true⟩
  ⟨⟨2025,2,28⟩,.normal,100000,true,false,some h,simpleOwners 9000 9000,
    {part := .us243,grossDividend := 100000,period := ordinaryWindow,limits := {income := 100000}},
    ⟨⟨9000,9000⟩,false,0,1000000,0⟩⟩
def reportedRIC : ReceivedLot :=
  let g := groupDividend false
  {g with affiliate := none,source := .regulated854 40000,
          screening := {g.screening with grossDividend := 40000}}
theorem member_identity_changes_entitlement :
    ¬mixed901 ⟨2025,12,31⟩ [memberChoice 1 true true,memberChoice 2 false false] ∧
    (nominal243 (groupDividend false)).map (·.available) = some 100000 ∧
    (nominal243 (groupDividend true)).map (·.available) = some 65000 ∧
    (nominal243 reportedRIC).map (·.available) = some 20000 := by decide +kernel
theorem ric_stays_in_lower_tier (x : ReceivedLot) (h : ricDividend x.source) :
    DRD.basicRate (stake243 x) = 50 := by simp [stake243,h,DRD.basicRate,DRD.held]
theorem deemed_domestic_earnings :
    (nominal243 {reportedRIC with
      source := .foreignDomesticEarnings 40000,taxableDomesticOrDeemedDomestic := false}).map
        (·.available) = some 26000 ∧
    nominal243 {reportedRIC with affiliate := (groupDividend false).affiliate} = none :=
  by decide +kernel
def domesticDividendRows (x : ReceivedLot) : List Finding :=
  let p := nominal243 x
  let ok := p.isSome
  let full := ok && (p.map (·.percent)) == some 100
  let ordinary := ok && !full
  let upper := DRD.held (stake243 x) 2000
  let affiliation := x.affiliate.map (affiliatedPayment x.on)
  let group := ok && affiliation.isSome
  let a := affiliation.getD ReplacementLaw.affiliated
  let qualifies := ok && (facts243 x).any (·.qualifyingAffiliated243b)
  let claim := fun f => ok && x.affiliate.any (fun h =>
    (h.memberYears.filter (receiptYear x.on)).any f)
  let paid := fun applies => amountIf applies ((p.map (·.available)).getD 0)
  let election := group && ReplacementLaw.elect a
  [paid ok ++ instructionIf ok "Apply §246(b) to the aggregate §243(a)(1) claims after selection." ++
     reviewIf (!ok) "Check taxable payer, membership, dates, eligible dollars, class values and credit choices.",
   paid (ordinary && !upper),paid (ok && x.sbicRecipient),paid qualifies,
   instructionIf qualifies "Qualifying affiliated dividend.",
   instructionIf (group && a.togetherAtCloseOfReceiptDay1504aNotB2OrC)
     "Common group at close of receipt day.",
   dateIf (group && a.sameGroupEveryDayOfEarningsYear && a.distributingTaxableYearEnd.stamp > 19631231)
     a.distributingTaxableYearEnd,
   instructionIf group "Apply the special affiliated-group tests.",
   instructionIf group "Use §1504(a) without §1504(b)(2) or (c).",
   instructionIf (group && a.mixedForeignCreditAndDeductionInReceiptYears)
     "Different members' foreign credit and deduction choices defeat the common-group condition.",
   instructionIf (claim (·.credit901)) "A receipt-year member elects §901 benefits.",
   instructionIf (claim (·.deductionOfCreditableTaxes)) "A member deducts creditable taxes.",
   instructionIf (group && a.includes801) "Require the common-parent life insurance group election.",
   instructionIf election "The group election is effective.",
   instructionIf election "Disregard §1563(a)(4) and (b)(2)(D) for the controlled-group rules.",
   instructionIf (election && a.distributing801 &&
     a.earlierEarningsWithoutElectionAndNotAComponentOnlyBecause1563b2D)
     "Exclude this earlier earnings year from affiliated dividends.",
   instructionIf (group && a.includes801) "Parent election binds every member. Revocation requires consent.",
   paid (ordinary && upper),
   instructionIf (ok && upper) "At least 20% by both vote and value after §1504(a)(4) exclusions.",
   optionalAmount (ReplacementLaw.section243 (x.gross,x.source)),
   amountIf (match x.source with | .mutualDeducted591 => true | _ => false) 0,
   instructionIf (ricDividend x.source) "Use written §854 eligibility, excluding capital gain dividends and the 20%-owned tier.",
   amountIf (match x.source with | .qualifiedReit => true | _ => false) 0,
   amountIf (match x.source with | .foreignDomesticEarnings _ => ok | _ => false)
     x.screening.grossDividend]
end TaxLaw.CorporateEarningsLaw
