import TaxLaw.SharedEmploymentWages

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw StateCreditLaw

-- Subparagraphs §51(d)(1)(A)–(J).
def targetLetter : WOTCGroup → String
  | .iva _ => "A"
  | .veteran _ => "B"
  | .felony .. => "C"
  | .community .. => "D"
  | .rehabilitation .. => "E"
  | .summer .. => "F"
  | .snap .. => "G"
  | .ssi _ => "H"
  | .family .. => "I"
  | .unemployed .. => "J"
  | .outside => ""

def veteranFacts : WOTCGroup → Veteran
  | .veteran v => v
  | _ => ⟨0,false,false,false,false,false,.belowFourWeeks,.belowFourWeeks⟩

def qualifyingClasses (x : JobCredit) : CreditRows :=
  let g := x.target
  let selected := targetLetter g
  let met := documentedGroup x && acceptedNotice g x.notice && wageLimit g > 0
  let tag := fun (s : String) => selected == s
  let v := veteranFacts g
  let served := (v.activeNontrainingDays > 180 || v.disabilityDischarge) && !v.extendedDutyInLast60
  let long := v.unemployment == .atLeastSixMonths || v.certifiedBenefits == .atLeastSixMonths
  let short := v.unemployment == .fourWeeksToSixMonths || v.certifiedBenefits == .fourWeeksToSixMonths
  let (convicted,recent) := match g with | .felony a b => (a,b) | _ => (false,false)
  let (age,address) := match g with
    | .community a p | .summer a p _ => (a,p)
    | _ => (0,Community.elsewhere)
  let (county,rural,loss) := match address with
    | .county r a b => (true,r,a && b)
    | _ => (false,false,false)
  let (barrier,referred) := match g with | .rehabilitation a r => (a,r) | _ => (false,false)
  let first := match g with | .summer _ _ b => b | _ => false
  let (snapAge,six,threeOfFive) := match g with
    | .snap a b m l => (a,b,l && m ≥ 3)
    | _ => (0,false,false)
  let (current,historical,timedOut) := match g with
    | .family a b c => (a,b,c)
    | _ => (false,false,false)
  [[note true "§51(d) defines the targeted classes for this subpart"],
   [money met (wageLimit g)]] ++
   (["A","B","C","D","E","F","G","H","I","J"].map (fun s => [money (tag s && met) (wageLimit g)])) ++
  [[money (tag "A" && met) 6000, note (tag "A") "Agency certifies family assistance in 9 of 18 months ending at hire"],
   [note (tag "A" || tag "I") "State program funded under Title IV-A of the Social Security Act or its successor"],
   [money (tag "B" && met) (veteran v)],
   [note v.snapThreeMonthsEndingInLast12 "Three-month family SNAP period ending within the final 12 months"],
   [note v.serviceConnectedCompensation "Apply service-connected compensation tests"],
   [money (served && v.serviceConnectedCompensation && v.releaseWithinYear && !long && met) 12000],
   [money (served && v.serviceConnectedCompensation && long && met) 24000],
   [note (served && short && !long) "At least four weeks but less than six months unemployed during the year ending at hire"],
   [money (served && long && !v.serviceConnectedCompensation && met) 14000],
   [note served "Agency verifies veteran service and recent extended-duty exclusion"],
   [countWhen (decide (v.activeNontrainingDays > 180)) v.activeNontrainingDays],
   [note v.disabilityDischarge "Discharged or released for service-connected disability"],
   [note (tag "B" && v.extendedDutyInLast60) "Recent extended active duty disqualifies"],
   [note (tag "B") "Extended duty exceeds 90 nontraining days"],
   [note (tag "B") "Use 38 USC §101 for service connection and compensation"],
   [money (tag "C" && met) 6000],
   [note convicted "State or federal felony conviction"],
   [note recent "Hired within one year of last conviction or prison release"],
   [money (tag "D" && met) 6000],
   [countWhen (tag "D" && 18 ≤ age && age < 40) age],
   [note (tag "D" && qualifyingAddress false address) "Qualifying principal place of abode on hire"],
   [money (tag "D") ((x.wagesInWindow.filter (·.outsideQualifyingCommunity)).map PayrollItem.paid).sum,
    note (tag "D") "Exclude pay attributable to residence outside qualifying areas"],
   [note (county && rural && loss) "Rural renewal county"],
   [note (county && rural) "County outside a metropolitan statistical area"],
   [note (county && loss) "Net population loss in both 1990–94 and 1995–99"],
   [money (tag "E" && met) 6000],
   [note barrier "Physical or mental disability creates a substantial handicap to employment"],
   [note referred "Referred upon completion of or during qualifying rehabilitation"],
   [note (tag "E") "Count a written individual employment plan under an approved state rehabilitation plan"],
   [note (tag "E") "Count rehabilitation under Title 38 chapter 31"],
   [note (tag "E") "Count a Social Security §1148(g) employment network individual work plan"],
   [money (tag "F" && met) 3000],
   [note (tag "F") "Services between May 1 and September 15"],
   [countWhen (tag "F" && 16 ≤ age && age < 18) age],
   [note first "No employment before the selected 90-day period"],
   [note (tag "F" && qualifyingAddress true address) "Principal residence in an empowerment, enterprise or renewal community"],
   [note (tag "F") "Special service period and cap apply to this certified class"],
   [countWhen (tag "F") 90],
   [money (tag "F") 3000],
   [note true "A subsequent different targeted-group certification with the same employer supersedes the summer substitutions"],
   [note (tag "F") "Apply the residence test to services in each payroll item"],
   [money (tag "G" && met) 6000],
   [countWhen (tag "G" && 18 ≤ snapAge && snapAge < 40) snapAge],
   [note (tag "G" && (six || threeOfFive)) "Family meets the SNAP duration test"],
   [note six "All six months ending on hire"],
   [note threeOfFive "Three of five months and loss of eligibility under Food and Nutrition Act §6(o)"],
   [note (tag "G") "Treasury and Agriculture provide participation data to certifying agencies"],
   [money (tag "H" && met) 6000, note (tag "H") "SSI benefit for a month ending within the last 60 days"],
   [money (tag "I" && met) 10000],
   [note current "Last 18 months of IV-A assistance at hire"],
   [note historical "18 assistance months beginning after August 5, 1997"],
   [note historical "Hired within two years after the earliest qualifying 18-month period"],
   [note timedOut "Family lost eligibility due to federal or state maximum duration"],
   [note timedOut "Hired within two years after eligibility ceased"]]

def hiringNotices (x : JobCredit) : CreditRows :=
  let (screen,request,review,denied,early) :=
    match x.notice with
    | .jointRequest b n cert => (b,decide (n ≤ 28),!cert,false,false)
    | .denied => (false,false,false,true,false)
    | .alreadyCertified => (false,false,false,false,true)
    | .permittedVeteranMethod => (false,false,false,false,false)
  let revoked := x.wagesInWindow.filter (·.afterNoticeOfRevocation)
  let v := veteranFacts x.target
  let (weeks,benefit) := match x.target with | .unemployed n b => (n,b) | _ => (0,false)
  [[note true "Use the date hired for eligibility and the work start for service periods"],
   [note true "Certification by the State employment security agency under 29 USC §§49–49n"],
   [note (!acceptedNotice x.target x.notice) "No targeted status without qualifying certification",
    requireReview review "Confirm certification on a submitted request before claiming"],
   [note early "Certification received by the day work begins"],
   [note screen "Completed prescreen by the day of the employment offer"],
   [note (screen && request) "Submit a written request signed by both parties under penalties of perjury within 28 days after work begins"],
   [note screen "Prescribed notice based on employee information supporting targeted status"],
   [note (!revoked.isEmpty) "Apply notice dates to each wage payment"],
   [note (!revoked.isEmpty) "A previous agency certificate existed"],
   [note (!revoked.isEmpty) "False information supplied by the employee requires revocation"],
   [money (!revoked.isEmpty) (revoked.map PayrollItem.paid).sum, note (!revoked.isEmpty) "Exclude post-notice pay"],
   [note denied "Agency must explain denial in writing"],
   [note (targetLetter x.target == "B") "Agency-certified compensation may establish unemployment duration"],
   [note (v.certifiedBenefits == .atLeastSixMonths) "Satisfies the six-month test"],
   [note (v.certifiedBenefits == .fourWeeksToSixMonths) "Satisfies the four-week to less-than-six-month test"],
   [note (targetLetter x.target == "B") "Apply other methods only to the authorized unemployment categories"]] ++
  (["Additional veteran and youth groups required a 2009 or 2010 start",
    "Historical definitions limited to §51(d)(14)", "Former special veteran rule waived the 60-day test",
    "Former five-year release test", "Former four-week unemployment compensation test",
    "Former disconnected-youth agency certification", "Former ages 16 through 24",
    "Former six-month school test", "Former six-month regular employment test",
    "Former basic skills and employability test"].map (fun label => [note true label])) ++
  [[money (documentedGroup x && acceptedNotice x.target x.notice && weeks ≥ 27 && benefit) 6000],
   [countWhen (decide (weeks ≥ 27)) weeks],
   [note benefit "Includes receipt of federal or state unemployment compensation"]]

end TaxLaw.BusinessCreditsLaw
