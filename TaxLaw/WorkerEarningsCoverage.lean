import TaxLaw.AnnualEmploymentBases

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

namespace EarningsYear

def serviceRows (x : EarningsYear) : List EstimateLine :=
  let entry := x.receipts[x.selected]?
  let r := entry.getD ⟨.operation,.employee,0,false⟩
  let served := x.service r.service
  let i := match r.service with
    | .stateOrPublicOffice .. => 45 | .employee => 46 | .employee3121b14B .. => 47
    | .employee3121b16or20or8B => if x.provision3121b==16 then 48 else if x.provision3121b==20 then 52 else 53
    | .employee3121b11or12or15 .. => 49 | .rail3231 => 54
    | .ministerOrderPractitioner .. => if x.ministerIsPractitioner then 56 else 55
    | .trade162 => 44
  let valid := x.ministry.bind SE.irrevocableFrom
  let part := x.deceasedPortion
  let o := x.sect
  let sect := o.any (·.sectSince1950AndProvisionFindingsBySSA)
  let personal := o.any (·.individualMemberAdherentObjectsAndWaived)
  let t := metTest
  let employee := fun n=>t (i==n && served && entry.isSome)
  [t (entry.isSome && served && !x.exempt),t (i==45),t (entry.isSome && i==46),employee 47,employee 48,employee 49,
   employee 55,employee 45,employee 52,employee 53,t (i==54),t (i==55),t (i==56),t x.exempt,
   t ((i==55 || i==56) && served),taxLine entry.isSome "Use FICA definitions.",
   t (x.ministry.any fun q=>q.qualifiesAndObjects && q.bodyNotifiedWhereRequired && !q.pre1967Waiver),
   t (x.ministry.any (·.officiallyVerifiedAndApproved)),t (x.ministry.any (fun q=>q.filingDay≤q.secondSuchYearReturnDeadlineIncludingExtensions)),
   taxLine valid.isSome "Exemption is irrevocable." ++ numbers valid.isSome (valid.getD 0),
   taxLine part.isSome ("Death-year share $" ++ toString (part.getD 0)),
   rateAtRow part.isSome x.monthsThroughDeath x.partnershipMonths,signedLine part.isSome (x.deceasedOrdinaryShareWithSuccessors.getD 0),
   t personal,t personal,t personal,t sect,t sect,t sect,t sect,t (o.any (·.benefitsAlreadyPayableEvenIfSuspended)),
   t x.exempt,t (o.any (fun q=>q.firstPersonalYear>x.year || q.sectStartStamp>x.year*10000+101)),
   t (o.any (fun q=>q.lastBothQualifyStamp<x.year*10000+1231)),t (i==53 && x.exempt),
   t (2≤x.election.previousThreeMeeting400 && x.election.previousThreeMeeting400≤3)]

def otherRows (x : EarningsYear) : List EstimateLine :=
  let r := x.receipts[x.selected]?.getD ⟨.operation,.employee,0,false⟩
  let dealer := match r.source with | .capitalOrTimber d => d | _ => false
  let (closed,work,covenant,policies,earnings) := match r.source with
    | .formerInsuranceSeller a b c d e => (a,b,c,d,e)
    | _ => (false,false,false,false,false)
  let church := x.election.churchWages>0
  let t := metTest
  [signedLine dealer r.netAmount,t dealer,t (dealer && x.optionsDealer),t (dealer && !x.optionsDealer),numbers dealer 1256,
   t church,baseLine church x.election.churchWages,taxLine church "Compute separately from other earnings.",t church,
   fractionLine church (SE.floor30k 100 (27705*x.election.churchWages)) 30000,
   fractionLine x.result.isSome (SE.floor30k 400 x.ordinary) 30000,baseLine church 100,rateAtRow church 765 10000,t church,
   taxLine (closed && work && covenant && policies && earnings) "Exclude qualifying insurance termination pay.",
   t closed,t work,t covenant,t (policies && earnings),t policies,t earnings,t x.permittedYear,
   baseLine x.permittedYear x.lower,baseLine x.permittedYear x.upper]

def lines (x : EarningsYear) := x.receiptRows ++ x.serviceRows ++ x.otherRows

end EarningsYear

def wagesAndOperation (year : Nat) : EarningsYear :=
  {year,filing:= .single,scope:=⟨false,false,false,false⟩,
   receipts:=[⟨.operation,.trade162,30000,false⟩,⟨.registeredInterestOrDividend false,.trade162,1000,false⟩],
   selected:=0,election:=⟨false,false,0,30000,0,0,0,0,0⟩,socialWages:=176100,medicareWages:=176100}

theorem contribution_limit_moves_between_years :
    (wagesAndOperation 2025).taxParts=some (0,29*27705*30000,9*3805*30000) ∧
    (wagesAndOperation 2026).taxParts=some (124*8400*30000,29*27705*30000,9*3805*30000) ∧
    (wagesAndOperation 2027).result.isNone=true := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
