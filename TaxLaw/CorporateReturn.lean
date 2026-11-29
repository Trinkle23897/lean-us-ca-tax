import TaxLaw.CompanyElections
namespace TaxLaw.CorpContact
open Lean
open California Enterprise Franchise

def compatible (x : Filing) (beforeLoss : Int) :=
  let c := x.company.state
  let a := c.activities
  let showOk := match x.contacts.outside with
    | .exhibit t => 0 < t.taxableYearDaysOrParts && t.taxableYearDaysOrParts ≤ a.daysInYear &&
      !a.commerciallyDomiciledHere && a.activeForProfit && c.solicitation.isNone
    | .passiveStocksOrBonds _ _ _ => c.solicitation.isNone
    | _ => true
  let sharesOk := x.contacts.sharesNotCounted.isEmpty ||
    (!Corp.shortYear a && c.solicitation.isNone &&
      match c.apportionment with | .singleSales => false | _ => true)
  let militaryOk := match x.military with
    | none => true
    | some s =>
      beforeLoss == (member s).net24341 && s.totalAttributedCAIncome ≥ s.gross24271 &&
      c.ordinaryNOL+c.eligibleDisaster == 0 && c.solicitation.isNone &&
      x.company.nonbusinessElsewhere == 0 &&
      match c.apportionment with | .allHere => true | _ => false
  x.separateOrdinaryNonfinancialNoOtherSpecialFloor && !c.bankOrFinancial && showOk && sharesOk &&
    militaryOk && (!(minor (business x.formation)) || a.incorporatedHere)

def checks (x : Filing) (does : Bool) (b : Corp.Both) (r : Result) :=
  compatible x b.caBeforeLoss &&
  (creditFree x.company.state ||
    minimumDue x does == (minimum (Corp.status x.company.state.activities does)).toNat) &&
  x.company.us.regularFTC ≤ r.us.regular

def file (x : Filing) : Except String Result :=
  match verdict x.company.state.activities x.contacts,Corp.calculate x.company with
  | none,_ => .error "Review activity, factor validity, share keys or fractional amounts"
  | some _,.error e => .error e
  | some does,.ok b =>
    let r := settle x does (b.caBeforeLoss-x.company.nonbusinessHere)
    if checks x does b r then .ok r else
      .error "Review company classification, apportionment, exclusions, loss, or special minimum with credits"

theorem return_iff (x : Filing) (r : Result) :
    file x = .ok r ↔ ∃ b does, Corp.calculate x.company = .ok b ∧
      verdict x.company.state.activities x.contacts = some does ∧
      checks x does b r ∧ settle x does (b.caBeforeLoss-x.company.nonbusinessHere) = r := by
  unfold file
  cases verdict x.company.state.activities x.contacts <;> cases Corp.calculate x.company <;> simp
  grind

theorem received (x : Filing) (r : Result) (ok : file x = .ok r) :
    let a := x.company.state.activities
    verdict a x.contacts = some r.doesBusiness ∧
    (shareList x.contacts).Nodup ∧
    r.ca.minimum = floor2025 a r.doesBusiness (facts x) ∧
    r.us.beforeLoss + r.stateDeductionUS =
      x.company.operatingProfit+x.company.federalAdjustment+
        x.company.nonbusinessHere+x.company.nonbusinessElsewhere ∧
    r.combined = r.ca.tax+r.us.netTax := by
  obtain ⟨b,d,_,v,_,rfl⟩ := (return_iff _ _).1 ok
  obtain ⟨m,_,f,s⟩ := federally_once x d (b.caBeforeLoss-x.company.nonbusinessHere)
  exact ⟨v,(no_duplicated_share _ _ _ v).1,m,f,s⟩

def ordinaryFiling (c : Corp.Corporation2025) : Filing :=
  ⟨c,⟨[],.general,true⟩,.general,none,true⟩

def factors (extra : Nat) (paid : Bool) : Filing :=
  let a := { Cases.interstate.state.activities with sales := ⟨0,300000⟩ }
  let f := { Cases.company with
    state := {activities := a,apportionment := .allElsewhere}
    stateDeduction := if paid then .currentLiabilityDeductible else .paidOrAccrued 0 }
  let s : Share := ⟨7,1,4,⟨500000+4*extra,800000⟩,⟨0,48000⟩,⟨0,84000⟩⟩
  {ordinaryFiling f with contacts := ⟨[s],.general,true⟩}

theorem crossing :
    let read := fun f => (file f).toOption.map (fun r => (r.doesBusiness,r.ca.tax,r.us.netTax,r.combined))
    read (factors 0 true) = some (false,0,21000,21000) ∧
    read (factors 1 true) = some (true,800,20832,21632) ∧
    read (factors 1 false) = some (true,800,21000,21800) := by decide +kernel

def serve (receipts expense : Nat) (closed : Bool) : Filing :=
  let c := { Cases.company with
                 operatingProfit := (receipts:Int)-expense,
                 federalAdjustment := 10000,
                 state := { Cases.company.state with
                   activities := {Cases.regularCA with sales := ⟨receipts,receipts⟩} } }
  { ordinaryFiling c with military := some ⟨true,false,false,receipts,receipts,expense,closed⟩}

def mine (months : Nat) : Filing :=
  {ordinaryFiling {Cases.company with operatingProfit := 0} with formation := .mercury false months}

theorem limited_waiver :
    let paid := fun f => (file f).toOption.map (fun r => (r.ca.minimum,r.ca.tax))
    paid (serve 250000 250001 false) = some (0,0) ∧
    paid (serve 250000 250000 false) = some (800,800) ∧
    paid (serve 250000 245000 true) = some (0,442) ∧
    paid (serve 250001 250002 false) = some (800,800) ∧
    paid (mine 24) = some (25,25) := by decide +kernel
end TaxLaw.CorpContact
