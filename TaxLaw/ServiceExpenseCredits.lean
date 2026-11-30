import TaxLaw.FamilyCareAllowances

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open JointCondition (Service Recipient Identity)
open TaxCode.Individual.D (ceilDiv)

def careServicesRows (amended : Bool) (x : CareCostFacts) : CreditRows :=
  let f := x.currentFile
  let returned := (JointCondition.taxCare f).toOption
  let ok := returned.isSome
  let agi := (returned.map (·.owner.federal.line.agi)).getD 0
  let later := x.amendment2026.bind (additionalCare 2026)
  let studyLater := amended && later.isSome
  let y := (x.amendment2026.map (·.afterAssistanceAGI)).getD 0
  let firstReduction := min 15 (ceilDiv (max 0 (y-15000)) 2000).toNat
  let newPct := (later.map (·.applicablePercent)).getD 0
  let status := JointCondition.status f
  let n := JointCondition.persons false f
  let people := fun (test : Recipient → Bool) =>
    countWhen ok ((f.people.filter test).length)
  let expenses := fun (test : Service → Bool) =>
    money ok (((f.entries.filter test).map (JointCondition.credited false f.people)).sum)
  let denied := fun (test : Service → Bool) =>
    countWhen ok ((f.entries.filter test).length)
  let isChild := fun (s : Service) => f.people[s.recipient]?.any (fun p =>
    JointCondition.kind false p s.onDate == .young)
  let facility := JointCondition.center
  let eligible := JointCondition.eligibleYear false
  let bill := returned.map (·.federalSchedule)
  let own := (bill.map (·.ownEarnings)).getD 0
  let spouse := (bill.map (·.jointSpouseEarnings)).getD 0
  let excluded := (returned.map (·.benefits.excluded)).getD 0
  let cap := JointCondition.limitCare false 2025 n excluded
  let m := f.marital
  [[money ok ((returned.map (·.owner.federal.line.cdcc.toNat)).getD 0),
    note ok "2025 after §26 using pre-2026 percentage",
    money studyLater ((later.map (·.used)).getD 0),note studyLater "Separate 2026 computation",
    requireReview (!ok) "Reconcile service dates, people, earnings, plan and deduction elections"],
   [rateWhen ok ((JointCondition.pctUS 2025 (status == .mfj) agi).toNat*100),
    rateWhen studyLater (100*newPct),
    note amended "50% opening rate effective only for years beginning after December 2025"],
   [rateWhen studyLater (100*(50-firstReduction)),note amended "Reduce to no less than 35% in $2,000 steps over $15,000"],
   [rateWhen studyLater (100*newPct),note amended "Above $75,000 take further $2,000 steps to 20%. Double both amounts for joint filers."],
   [note true "Identify each individual at the service date"],
   [countWhen ok n],
   [expenses isChild],
   [people (fun p => eligible p && !p.taxpayerSpouse && p.incapableOfSelfCareAllYear),
    note true "Dependent without §152(b)(1),(2) or (d)(1)(B) tests"],
   [people (fun p => eligible p && p.taxpayerSpouse && p.halfYearAbodeWithTaxpayer)],
   [expenses (·.householdOrCareForGainfulWork)],
   [note true "Work-related household services"],
   [expenses (fun _ => true),note true "Eligible care and household services before exclusions"],
   [denied (·.overnightCamp),note true "Exclude overnight camps"],
   [expenses (·.outsideHome)],
   [expenses (fun s => s.outsideHome && isChild s)],
   [expenses (fun s => s.outsideHome && !isChild s && s.regularHoursClientInHomeEachDay ≥ 8)],
   [expenses facility],
   [denied (fun s => facility s && !s.compliesWithStateAndLocalLaw)],
   [expenses (fun s => facility s && (isChild s || s.regularHoursClientInHomeEachDay ≥ 8))],
   [countWhen ok (f.entries.filter facility).length],
   [countWhen ok (f.entries.filter (·.nonresidentClients > 6)).length],
   [note (f.entries.any (·.facilityReceivedFeePaymentOrGrant)) "Paid facility, including nonprofit"],
   [money ok cap],
   [money (n == 1) 3000],
   [money (n ≥ 2) 6000],
   [money ok excluded,note ok "Subtract §129 amounts from both annual limit and overlapping costs"],
   [money ok (min cap (if status == .mfj then min own spouse else own))],
   [money (ok && status == .single) own],
   [money (ok && status == .mfj) (min own spouse)],
   [note (status == .mfj) "Student or incapable spouse deemed minimum monthly earnings"],
   [money (n == 1) 250],
   [money (n ≥ 2) 500],
   [note true "Use deemed earnings for at most one spouse per month"],
   [note true "Apply special abode, spouse, provider and documentation tests"],
   [people (!·.lawfulRelationshipAllYear),note true "Unlawful relationship bars shared abode"],
   [money (status == .mfs) 0],
   [note m.decreeDivorceOrSeparateMaintenance "Legally separated"],
   [note m.marriedAtYearEnd "Test separate household"],
   [note (m.marriedAtYearEnd && m.separateReturn) "Married and separate return"],
   [note m.maintainsHomeAndQualifyingPersonThereMoreThanHalf "Home of qualifying individual for more than half year"],
   [money (2*m.paidHousehold > m.costsHousehold) m.paidHousehold],
   [note m.spouseAbsentLastSixMonths "Spouse absent last six months"],
   [note (JointCondition.singleForCare m) "Treat as unmarried"],
   [note (f.people.any (·.custodialWhen152eApplies.isSome)) "Custody governs §152(e) children"],
   [people (·.custodialWhen152eApplies.isSome)],
   [people (fun p => p.custodialWhen152eApplies.isSome && eligible p)],
   [people (fun p => p.custodialWhen152eApplies == some true && eligible p),
    note true "Only custodial parent despite release of exemption"],
   [note true "Related payees excluded"],
   [denied (·.paidDependentSpouseOrParentOfChild)],
   [denied (fun s => s.ownChildAgeAtEndOfServiceYear.any (· < 19))],
   [countWhen ok 2025,note true "Test relationship and age in the service year"],
   [note (JointCondition.five f.yearInOrder (·.taxpayer) || JointCondition.five f.yearInOrder (·.spouse))
      "Full-time student for five calendar months"],
   [note true "Educational organization under §170(b)(1)(A)(ii)"],
   [denied (fun s => !JointCondition.infoAllowed s.identity)],
   [expenses (fun s => s.identity.fullNameAndAddress && s.identity.correctNumber)],
   [expenses (fun s => s.identity.fullNameAndAddress && s.identity.recognized501c3AndExempt501a)],
   [expenses (·.identity.reasonableDueDiligenceEstablished)],
   [people (!·.properTINOnCareReturn),note true "Supply recipient identification"],
   [note true "Secretary prescribes necessary implementing rules"]]

def pandemicCareRows (x : CareCostFacts) : CreditRows :=
  let q := x.prior2021
  let h := q.bind (additionalCare 2021)
  let ok := h.isSome
  let n := (q.map (·.eligiblePeople)).getD 0
  let agi := (q.map (·.afterAssistanceAGI)).getD 0
  let t := (q.map (·.territory)).getD .neither
  let mirror := match t with | .appliesUnitedStatesCodeByReference .. => true | _ => false
  let plan := match t with | .nonMirror approved .. => approved | _ => false
  let blocked := JointCondition.overlap t
  let grant := (h.map (·.grant)).getD 0
  [[note ok "Separate 2021-only computation",requireReview (q.isSome && !ok) "Check §21 and §129 facts for 2021"],
   [money ok ((h.map (·.refund)).getD 0),note ok "Refundable if either joint filer had US abode more than half year"],
   [money ok ((h.map (·.creditExpenses)).getD 0)],
   [money (ok && n == 1) 8000],
   [money (ok && n ≥ 2) 16000],
   [rateWhen ok (100*(JointCondition.pct2021 agi).toNat)],
   [rateWhen ok 5000],
   [money ok 125000],
   [note ok "Apply the reduced percentage floor"],
   [rateWhen ok (100*(20-ceilDiv (max 0 (agi-400000)) 2000).toNat)],
   [money (ok && mirror) grant],
   [money (ok && plan) grant],
   [money (ok && blocked) 0],
   [note (ok && blocked && mirror) "Territorial credit allowable"],
   [note (ok && blocked && plan) "Eligible distribution under approved plan"],
   [note mirror "Possession uses US income tax law by reference"],
   [money (ok && (mirror || plan)) grant,note ok "Possession payment treated as a §1324 refund"]]

def fullCareRows (amended : Bool) (x : CareCostFacts) :=
  careServicesRows amended x ++ pandemicCareRows x
def earlierCareRows (x : CareCostFacts) :=
  gpoFamilyRows
    [0,0,0,1,1,4,4,5,5,6,7,8,9,9,9,10,11,12,13,13,14,15,16,
     16,17,18,19,19,20,21,22,22,23,24,25,26,26,26,27,28,29,29,30,31,32,33,
     33,34,34,35,35,36,36,37,37,38,39,40,41,42,43,43,44,45,46,47,47,48,49,
     50,51,51,52,52,53,53,54,55,56,57,57,58,58,59,59,60,60,61,61,62,63,64,
     64,65,66,67,67,67,68,68,69,69,69,70,70,71,71,72,73,74,74,75,75]
    (fullCareRows false x)

end TaxLaw.BusinessCreditsLaw
