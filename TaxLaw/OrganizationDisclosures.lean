import TaxLaw.ExemptOrganizationReporting

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

structure ExemptActivities where
  required4965c : Bool
  partyToReportableShelter : Bool
  otherPartiesKnown : Nat
  election501h : Bool
  election23704 : Bool
  affiliated4911f : Bool
  hospital501r : Bool
  firstC4After506 : Bool
  controlling512 : Bool
  sponsoring4966 : Bool
  supportingOrganizationsNamed : Nat
  educational4968c : Bool
  tuitionPaying : Nat
  total4968e : Nat
  grantsToOneNeedyPerson : List Nat
  recipientDisqualified4946 : Bool
  dissolved : Bool
  deriving Repr, ToJson, FromJson

structure ReportPeriod where
  start : Date
  finish : Date
  holidays : List Date
  deriving Repr, ToJson, FromJson
def annualDue (p : ReportPeriod) (months : Nat) : Option Date := do
  guard (p.start.valid && p.finish.valid && p.start.stamp ≤ p.finish.stamp && p.holidays.all Date.valid)
  let d := Procedure.months {p.finish with day := 15} months
  Returns.following d p.holidays
def defaultCutoff (p : ReportPeriod) :=
  let d := Procedure.months {p.finish with day := 1} 12
  Procedure.months {d with day := 31} 0

structure FoundationCure where
  extendedDue : Option Date
  filedOrAsOf : Date
  reasonableCause : Bool
  writtenPersonalDue : Option Date
  personalReasonableCause : Bool
  responsiblePersons : Nat
  deriving Repr, ToJson, FromJson
structure ExemptReports where
  entity : ExemptEntity
  activities : ExemptActivities
  year : ReportPeriod
  federalHistory : ThreeFilings
  stateHistory : ThreeFilings
  dues : MemberDues
  caCure : FoundationCure
  compatibleStatusAndReceiptTestsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def federalStanding (s : ExemptReports) :=
  statusAfter true (exempt501A s.entity && s.entity.kind != .pension401a) (federalDuty s.entity) s.federalHistory
def stateStanding (s : ExemptReports) :=
  statusAfter false (s.year.start.year≥2010 && caPotential s.entity && s.entity.caKind != .outside)
    (stateDuty s.entity) s.stateHistory

def filingTriggers (s : ExemptReports) : List EstimateLine :=
  let x := s.entity
  let h := s.activities
  let annual := exempt501A x && mustReturn (federalDuty x)
  let relief := exempt501A x && (religiousRelief x || statutorySmall x)
  let shelter := h.required4965c && h.partyToReportableShelter
  [taxLine annual "Annual return showing gross income, receipts and disbursements and prescribed records and statements." ++
     taxLine (x.kind == .pension401a) "Secretary may omit information already in employer returns.",
   taxLine shelter "File the prescribed prohibited-transaction disclosure.",
   taxLine shelter "Disclose participation as a party.",
   numbers shelter h.otherPartiesKnown ++ taxLine shelter "Identify the known other parties.",
   taxLine relief "Mandatory exception from the general annual return, subject to the applicable notice.",
   taxLine x.churchOrIntegratedAuxiliaryOrConvention "Church-related exception.",
   taxLine (statutorySmall x) "Within the $5,000 statutory test for specified organizations.",
   taxLine x.exclusivelyReligiousOrder "Exclusively religious activities excepted.",
   taxUnless (exempt501A x) x.supporting509a3 "Secretary may grant relief for efficient administration.",
   taxLine (x.smallClass != .other) "Listed class for the small-receipts exception.",
   taxLine (x.smallClass == .religiousC3) "Religious §501(c)(3) organization.",
   taxLine (x.smallClass == .educational170) "Educational organization under §170(b)(1)(A)(ii).",
   taxLine (x.smallClass == .publicCharitySupported) "Qualifying charity with public or governmental support.",
   taxLine (x.smallClass == .supervisedByReligiousC3 || (x.supporting509a3 && x.supportsReligiousC3))
    "Qualifying religious-organization relationship.",
   taxLine (x.smallClass == .fraternalC8) "Fraternal organization under §501(c)(8).",
   taxLine (x.smallClass == .governmentOwnedC1) "Wholly government-owned corporation or subsidiary."]

/-- These are duties to provide information. A proof of a reporting duty
    does not require uploading the contributed funds or names. -/
def operatingDisclosures (a elected : Bool) : List EstimateLine :=
  let l := a && elected
  [taxLine a "Include these items with the annual return.",
   taxLine a "Report annual gross income.",
   taxLine a "Report expenses attributable to this income.",
   taxLine a "Report disbursements for exempt purposes.",
   taxLine a "Show beginning and ending assets, liabilities and net worth.",
   taxLine a "Report total contributions and gifts and identify substantial contributors.",
   taxLine a "Identify foundation managers and highly compensated employees.",
   taxLine a "Report compensation and payments for each such person.",
   taxLine l "Report the four amounts under the election.",
   taxLine l "Lobbying expenditures.",
   taxLine l "Lobbying nontaxable amount.",
   taxLine l "Grass roots expenditures.",
   taxLine l "Grass roots nontaxable amount.",
   taxLine a "Disclose prescribed interorganization relationships and transfers.",
   taxLine a "Disclose to prevent diversion from exempt purposes.",
   taxLine a "Disclose to prevent misallocation of revenue or expenses."]

def foundationDetails (s : ExemptReports) : List EstimateLine :=
  let x := s.entity
  let h := s.activities
  let d := mustReturn (federalDuty x)
  let c := d && treatedAsCharity x
  let both := c || (d && x.kind == .exempt501 4)
  let pf := d && usFoundation x
  let hospital := c && h.hospital501r
  let trust := x.kind == .trust4947a1
  let pfTax := x.kind == .taxablePrivateFoundation
  let smallGift := h.grantsToOneNeedyPerson.sum ≤ 1000 && !h.recipientDisqualified4946
  [taxLine c "Report organization-level excise taxes.",
   taxLine c "Excess lobbying expenditure tax.",
   taxLine c "Disqualifying lobbying tax.",
   taxLine c "Political expenditure tax.",
   taxLine c "Hospital assessment tax.",
   taxLine both "Disclose taxes and reimbursements under §4958.",
   taxLine both "State tax imposed on managers and disqualified persons.",
   taxLine both "State organization reimbursements for those taxes.",
   taxLine both "Exclude the part excused, credited or refunded by §4962.",
   taxLine both "Report prescribed excess benefit transaction details.",
   taxLine both "Identify disqualified persons as prescribed.",
   taxLine c "Report prescribed disaster relief activities.",
   taxLine hospital "Include community health disclosures.",
   taxLine hospital "Describe how identified needs are addressed and explain unmet needs.",
   taxLine hospital "Include audited or applicable consolidated statements.",
   taxLine c "Provide other prescribed information.",
   taxLine (c && h.election501h && h.affiliated4911f) "Report the four amounts for the organization and affiliated group.",
   taxLine pf "Private foundation reporting applies.",
   taxLine pf "Supplement the annual return under the 1979 §6056 rule.",
   taxLine pf "Managers furnish prescribed copies to state officials.",
   taxLine (pf && smallGift && !h.grantsToOneNeedyPerson.isEmpty) "Needy recipient's name and address may be omitted under (c)(1).",
   taxLine (trust || pfTax) "Comply in the same manner as an exempt §501(c)(3) organization.",
   taxLine trust "Nonexempt §4947(a)(1) charitable trust.",
   taxLine pfTax "Nonexempt private foundation."]

def proxyDisclosures (s : ExemptReports) : List EstimateLine :=
  let p := s.dues
  let x := s.entity
  let a := subjectToProxy x p
  let b := duesTax x p
  let returnFiled := mustReturn (federalDuty x)
  let c4 := x.kind == .exempt501 4 && returnFiled
  [taxLine a "Apply dues allocation and notification.",
   baseLine (a && returnFiled) b.expenses ++ baseLine (a && returnFiled) p.duesDollars,
   taxUnless a p.electedToPayProxy "Give each payer a reasonable estimate when dues are assessed or paid.",
   taxUnless (exempt501A x) (x.kind == .exempt501 3) "Apply §6033(e) subject to exceptions.",
   baseLine (a && p.inHouseWithoutADOverhead ≤ 2000) (p.inHouseWithoutADOverhead+p.inHouseADOverhead),
   baseLine a p.taxedUnder527f ++ taxLine a "Exclude amounts taxed under §527(f).",
   taxLine a "Apply the dues-first rule and carry the excess.",
   baseLine a b.allocatedToDues,
   baseLine a b.excessCarried,
   taxLine (a && b.omittedAmount>0) "Determine tax on the undisclosed share.",
   baseLine (a && p.electedToPayProxy) b.omittedAmount,
   baseLine (a && !p.electedToPayProxy) b.omittedAmount,
   installmentLine (a && s.year.start.year≥2018) b.proxyTaxCents,
   baseLine (a && p.agreedAdjustmentAndWaiverGranted && !p.electedToPayProxy) b.adjustedNextYear,
   taxLine (b.proxyTaxCents>0) "Treat proxy tax as chapter 1 income tax.",
   taxLine p.substantiallyAllNondeductibleAccepted "Relieved of dues reporting and notice duties.",
   taxLine c4 "Additional disclosures for §501(c)(4).",
   taxLine c4 "Include §6033(b)(11)–(13) information.",
   taxLine (c4 && s.activities.firstC4After506) "Provide support for classification on the first return after the §506 notice."]

def controlDisclosures (c : Bool) : List EstimateLine :=
  [taxLine c "Include controlled entity information on the return.",
   taxLine c "Report interest, annuities, royalties and rents received by entity.",
   taxLine c "Report loans to each controlled entity.",
   taxLine c "Report other transfers of funds for each controlled entity."]

def politicalDisclosures (x : ExemptEntity) : List EstimateLine :=
  let a := politicalSize x
  let q := x.political
  let needed := a && mustReturn (federalDuty x)
  [baseLine (x.kind == .political527) (politicalThreshold x),
   taxUnless a (!needed) "Annual political organization return required.",
   taxLine needed "Apply prescribed §527 modifications of the general annual return.",
   taxLine needed "Furnish other information required for §527.",
   taxLine (a && q != .none) "Political organization excepted from (g)(2).",
   taxLine (a && q == .partyOrCandidateLocal) "State or local party or candidate committee.",
   taxLine (a && q == .localOfficials) "Caucus or association of state or local officials.",
   taxLine (a && q == .authorizedFederal) "Federal candidate's authorized committee.",
   taxLine (a && q == .nationalParty) "National party committee.",
   taxLine (a && q == .congressionalPartyCommittee) "House or Senate party campaign committee.",
   taxLine (a && q == .reportsUnderFECA) "Reporting political committee under federal election law.",
   taxLine (a && q == .onlyBy527f1) "Subject solely under §527(f)(1).",
   taxLine (a && x.secretaryAnnualReliefOtherThanReceipts) "Administrative relief granted."]

def revocationLines (r : Option AnnualStatus) : List EstimateLine :=
  let revoked := r.bind (·.automaticRevocationFrom)
  let restored := r.bind (·.reinstatedFrom)
  [quarterDate revoked.isSome (revoked.getD ⟨0,0,0⟩) ++
     taxLine revoked.isSome "Automatically revoke and publish the revocation." ++
     missingEstimate r.isNone "Verify the filing obligations and due dates of the applicable consecutive years.",
   taxLine revoked.isSome "Reapplication required for reinstatement.",
   quarterDate restored.isSome (restored.getD ⟨0,0,0⟩)]

def postcardDisclosures (s : ExemptReports) : List EstimateLine :=
  let a := federalDuty s.entity == .postcardOrAnnual
  let status := federalStanding s
  let warning := status.any (·.secondYearWarning)
  [taxLine a "Gross receipts excuse the full return.",
   taxLine a "Submit the electronic annual notice unless fulfilling it with a return.",
   taxLine a "Legal name.",
   taxLine a "Operating names.",
   taxLine a "Mailing and web addresses.",
   taxLine a "Taxpayer identification number.",
   taxLine a "Principal officer's name and address.",
   taxLine a "Evidence of continuing exemption.",
   taxLine (a && s.activities.dissolved) "Notify the Secretary of termination.",
   taxLine warning "After the second consecutive failure, notify the organization.",
   taxLine warning "State that the IRS has no filing record.",
   taxLine warning "Warn of revocation on a third miss.",
   taxLine warning "Include instructions for compliance."] ++ revocationLines status

def institutionDisclosures (s : ExemptReports) : List EstimateLine :=
  let h := s.activities
  let x := s.entity
  let a := mustReturn (federalDuty x)
  let daf := a && h.sponsoring4966
  let supporting := a && x.supporting509a3
  let insurer := a && x.kind == .exempt501 29
  let university := a && h.educational4968c && s.year.start.year ≥ 2026
  [taxLine daf "Sponsoring organization reports donor advised funds.",
   taxLine daf "Report number of funds.",
   taxLine daf "Report aggregate fund assets at year end.",
   taxLine daf "Report aggregate contributions to and grants from the funds.",
   taxLine supporting "Supporting organization supplement.",
   numbers supporting h.supportingOrganizationsNamed ++ taxLine supporting "Identify supported organizations.",
   taxLine supporting "Indicate the §509(a)(3)(B) relationship type.",
   taxLine supporting "Certify control requirements under §509(a)(3)(C).",
   taxLine insurer "Report reserve information.",
   taxLine insurer "Required reserves by state.",
   taxLine insurer "Reserves on hand.",
   taxLine a "File the required return electronically.",
   taxLine university "Institution subject to student-count reporting.",
   numbers university h.tuitionPaying,
   numbers university h.total4968e,
   taxLine (a || x.kind != .outside6033) "See §§6001, 6043(b), 6652(c) and 6058 for separate duties and penalties."]

def organizationRows (s : ExemptReports) : List EstimateLine :=
  let filed := mustReturn (federalDuty s.entity)
  filingTriggers s ++ operatingDisclosures (filed && treatedAsCharity s.entity) s.activities.election501h ++
    foundationDetails s ++ proxyDisclosures s ++ politicalDisclosures s.entity ++
    controlDisclosures (filed && s.activities.controlling512) ++ postcardDisclosures s ++ institutionDisclosures s

end TaxLaw.IncomeDeductionsLaw
