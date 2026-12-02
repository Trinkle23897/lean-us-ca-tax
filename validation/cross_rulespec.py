#!/usr/bin/env python3
"""Compare California RuleSpec judgments and amounts with the 2025 Lean tax model."""
import argparse
from collections import Counter
import copy
import datetime
from decimal import Decimal, ROUND_HALF_UP
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import yaml

REVISION = "1aaae575b7455f77a6ec082ad1e12d46fd774344"
ENGINE_SHA256 = "d05c521f6fede3491856f22a4b624b4d2ad22685271c8f7f619d811f34afbb21"
CALIFORNIA_SHA256 = "662079f8919640933d5a996c8ba5db11a63cce5d56a716882cca7aa9c72535d2"


def cli(argv, data=None):
    result = subprocess.run(argv, input=None if data is None else json.dumps(data),
                            capture_output=True, text=True, env={**os.environ, "LEAN_NUM_THREADS": "2"})
    if result.returncode:
        raise RuntimeError(f"{argv[0]} {argv[1]} failed: {result.stderr or result.stdout}")
    return result.stdout


class Engine:
    """Compile a module and execute one entity query at a time."""

    def __init__(self, specroot, executable, workdir):
        self.specroot = Path(specroot).resolve()
        self.executable = Path(executable).resolve()
        self.workdir = Path(workdir).resolve()
        if hashlib.sha256(self.executable.read_bytes()).hexdigest() != ENGINE_SHA256:
            raise ValueError("Use the pinned x86_64 Linux axiom-rules-engine v0.2.2 binary")

    def compile(self, path):
        path = (self.specroot / path).resolve()
        artifact = self.workdir / path.relative_to(self.specroot).with_suffix(".json")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        cli([self.executable, "compile", "--program", path, "--rulespec-root", self.specroot,
             "--output", artifact])
        return artifact

    def run(self, artifact, entity, period, inputs, outputs):
        facts = []
        for name, value in inputs.items():
            if isinstance(value, bool):
                kind = "bool"
            elif isinstance(value, int):
                kind = "integer"
            elif isinstance(value, (float, Decimal)):
                kind, value = "decimal", str(value)
            else:
                raise TypeError(f"{name} requires an integer, decimal or boolean")
            facts.append(dict(entity=entity, entity_id="p", interval=period, name=name,
                              value=dict(kind=kind, value=value)))
        query = dict(entity=entity, entity_id="p", period=period, outputs=list(outputs))
        request = dict(mode="fast", dataset=dict(inputs=facts), queries=[query])
        answer = cli([self.executable, "run-compiled", "--artifact", artifact], request)
        values = json.loads(answer, parse_float=Decimal)["results"][0]["outputs"]
        return {key: row["outcome"] if row["kind"] == "judgment" else Decimal(row["value"]["value"])
                for key, row in values.items()}


def equal(label, first, second):
    if first != second:
        raise ValueError(f"{label}: {first!r} != {second!r}")


def calendar(year):
    return dict(period_kind="tax_year", start=f"{year}-01-01", end=f"{year}-12-31")


def date(year, month=1, day=1):
    return dict(year=year, month=month, day=day)


class Program:
    def __init__(self, engine, path):
        self.engine = engine
        self.artifact = engine.compile(path)
        self.prefix = "us-ca:" + path.relative_to(engine.specroot / "us-ca").with_suffix("").as_posix() + "#"
        self.rules = {r["name"]: r for r in yaml.safe_load(path.read_text())["rules"]}
        self.entity = next(r["entity"] for r in self.rules.values() if r["kind"] == "derived")
        self.checked = Counter()
        self.compared = 0

    def query(self, inputs, outputs, period=None):
        values = self.engine.run(self.artifact, self.entity, period or calendar(2025),
                                 {self.prefix + "input." + k: v for k, v in inputs.items()},
                                 [self.prefix + k for k in outputs])
        return {k: values[self.prefix + k] for k in outputs}

    def compare(self, inputs, lean, period=None):
        expected = {k: ("holds" if v else "not_holds") if isinstance(v, bool) else v for k, v in lean.items()}
        result = self.query(inputs, expected, period)
        equal(f"{self.prefix} {inputs}", result, expected)
        self.checked.update(expected.keys())
        self.compared += 1

    def fixtures(self, cases, allowed_error=None):
        failures = []
        checked = 0
        for test in cases:
            expected = test["output"]
            try:
                values = self.engine.run(self.artifact, self.entity, test["period"], test["input"], expected)
            except RuntimeError as exc:
                if not allowed_error or allowed_error not in str(exc):
                    raise
                failures.append(test["name"])
                continue
            for name, v in expected.items():
                want = Decimal(str(v)) if isinstance(values[name], Decimal) else v
                equal(test["name"] + " " + name, values[name], want)
                checked += 1
        return dict(cases=len(cases), outputsChecked=checked, failed=failures)


class TaxLaw:
    def __init__(self, project):
        self.exe = project / ".lake/build/bin/taxlaw"
        self.templates = {}
        self.counts = Counter()

    def template(self, section, original=False):
        key = "CA:" + section
        if (key, original) not in self.templates:
            if original:
                template = json.loads(cli([self.exe, "template", key]))
            else:
                info = json.loads(cli([self.exe, "assess", key]))
                template = info["statutoryReading"]["template"]
            self.templates[key, original] = template
        return copy.deepcopy(self.templates[key, original])

    def calc(self, section, facts):
        request = self.template(section)
        request["facts"] = facts
        self.counts[section] += 1
        return json.loads(cli([self.exe, "calc"], request))

    def paragraphs(self, section, changes):
        request = self.template(section, original=True)
        entry, = request.values()
        body, = entry["task"].values()
        group, = body["facts"]["question"]
        fields, = body["facts"]["question"][group]["facts"].values()
        params, = fields.values()
        params.update(changes)
        self.counts[section] += 1
        return json.loads(cli([self.exe, "calc"], request))["effect"]["result"][group]["v"]


def dollars(item):
    return item["enacted"]["effect"]["dollars"]["amount"]


def geographic_and_time(tax, modules):
    m = modules["17016"]
    state = "aggregate_months_spent_within_state_during_taxable_year"
    evidence = "satisfactory_evidence_individual_in_state_for_temporary_or_transitory_purpose"
    presumption = "individual_presumed_resident"
    for months, accepted in product([0, 9, Decimal("9.01"), 10, 12], [False, True]):
        f = dict(wholeMonthsInState=int(months), positiveRemainingFraction=months != int(months),
                 adjudicatorAcceptedTemporaryOrTransitoryEvidence=accepted)
        result = tax.calc("17016", f)
        if result != "outside" and "needs" in result:
            raise ValueError(f"§17016: {result}")
        presumed = result == {"ordinary": {"value": "presumedResident"}}
        m.compare({state: months, evidence: accepted}, {presumption: presumed})
    outside = tax.calc("17016", dict(wholeMonthsInState=14, positiveRemainingFraction=False,
                                      adjudicatorAcceptedTemporaryOrTransitoryEvidence=False))
    equal("14 months", ("needs" in outside, m.query({state: 14, evidence: False}, [presumption])[presumption]),
          (True, "holds"))
    try:
        m.query({state: 10}, [presumption])
    except RuntimeError as exc:
        if "missing input" not in str(exc):
            raise
    else:
        raise ValueError("The missing evidence was accepted")

    for location in ["state", "dc", "possession", "foreign"]:
        value = tax.calc("17017", {"geographic": {"place": location}})["ordinary"]["value"]
        modules["17017"].compare(dict(geographic_area_is_state=location == "state",
            geographic_area_is_district_of_columbia=location == "dc",
            geographic_area_is_possession_of_united_states=location == "possession"), {"united_states": value})

    m = modules["17038"]
    old, new = "taxable_year_begins_before_index_series_change", "taxable_year_begins_on_or_after_index_series_change"
    x = "california_consumer_price_index_means_old_series"
    y = "california_consumer_price_index_means_new_rental_equivalence_series"
    # Ask about 1983/84 under the current formula. Test historical dispatch in fixtures().
    for year in [1983, 1984, 2024, 2025]:
        series = tax.calc("17038", dict(beginsIn=year, otherIndexGoverns=False))["ordinary"]["value"]
        m.compare({old: year < 1984, new: year >= 1984},
                  {x: series == "allUrbanOriginal", y: series == "allUrbanRentalEquivalent"},
                  calendar(2024 if year == 2024 else 2025))
    for flag in [True, False]:
        status = "holds" if flag else "not_holds"
        equal("Inconsistent CPI dates", m.query({old: flag, new: flag}, [x, y]), {x: status, y: status})

    m = modules["17029"]
    survives = "pre_repeal_right_or_liability_survives_repeal"
    blank = dict(provision_of_personal_income_tax_law_repealed=True,
                 right_or_liability_arises_under_personal_income_tax_law=True,
                 act_done_before_repeal=False, right_accruing_or_accrued_before_repeal=False,
                 suit_or_proceeding_in_civil_cause_had_or_commenced_before_repeal=False)
    for item, flag in [("act", "act_done_before_repeal"), ("right", "right_accruing_or_accrued_before_repeal"),
                       ("civilSuit", "suit_or_proceeding_in_civil_cause_had_or_commenced_before_repeal"),
                       ("civilProceeding", "suit_or_proceeding_in_civil_cause_had_or_commenced_before_repeal")]:
        for first in [True, False]:
            value = tax.calc("17029", dict(item=item, arose=date(2025), repealed=date(2025),
                                          occurredFirstSameDay=first))["ordinary"]["value"]
            m.compare({**blank, flag: first}, {survives: value != "noPriorItemShown"})
    debt = dict(item="liability", arose=date(2024, 12, 31), repealed=date(2025), occurredFirstSameDay=None)
    before = tax.calc("17029", debt)["ordinary"]["value"]
    after = tax.calc("17029", dict(debt, arose=date(2025, 1, 2)))["ordinary"]["value"]
    ambiguous = tax.calc("17029", dict(debt, arose=date(2025)))
    undated = m.query(blank, [survives])[survives]
    equal("Liability alone", (before, after, "needs" in ambiguous, undated),
          ("enforceLiabilityAsBefore", "noPriorItemShown", True, "not_holds"))

    m = modules["17034"]
    express = {"express": {"window": dict(clock="taxableYearBeginning", first=date(2025), before=None)}}
    facts = dict(partAffected="personalIncome", provisionChanged=0, yearBegins=date(2025),
                 effective=date(2025, 6, 15), event=date(2025, 6, 14), actProvides="absent")
    for year, override in product([2024, 2025, 2026], [True, False]):
        value = tax.calc("17034", dict(facts, change="computation", effective=date(year, 6, 15),
                                      actProvides=express if override else "absent"))
        if override:
            equal("Express retroactive window", value["special"]["value"]["reaches"], True)
        applies = False if override else value["ordinary"]["value"]["reaches"]
        m.compare(dict(provision_affects_tax_imposition_or_computation_additions_penalties_or_credits=True,
                       taxable_year_begins_on_or_after_default_tax_application_date=2025 >= year,
                       act_specifically_provides_other_application=override),
                  {"tax_affecting_act_provision_applies_to_taxable_year": applies})
    for day in [14, 15, 16]:
        result = tax.calc("17034", dict(facts, change="other", event=date(2025, 6, day)))
        on = f"2025-06-{day}"
        m.compare(dict(provision_otherwise_affects_this_part=True, day_is_on_or_after_act_effective_date=day >= 15,
                       act_specifically_provides_other_application=False),
                  {"other_act_provision_applies_on_day": result["ordinary"]["value"]["reaches"]},
                  dict(period_kind="custom", name="day", start=on, end=on))
    return {"17029Liability": dict(before=before, after=after, noSequence=ambiguous, rulespec=undated)}


def residence(tax, m):
    facts = tax.template("17014")["facts"]
    leg = facts["leg"]
    job = leg["departure"]["employed"]["job"]
    leg["departure"] = "other"
    office = "california_domiciliary_outside_state_for_temporary_or_transitory_purpose_due_to_federal_service"
    appointive = "federal_executive_appointive_office_qualifies_for_temporary_absence"
    conditions = dict(presidential=True, senateConfirmationRequired=True, atPleasure=True,
                      armedForces=False, careerForeignService=False)
    other = dict(domiciled_in_california=True, holds_elective_office_of_united_states_government=False,
                 employed_on_staff_of_united_states_legislative_branch_elective_officer=False,
                 spouse_has_qualifying_federal_service_under_this_subdivision=False,
                 holds_appointive_office_in_federal_executive_branch=False, appointment_was_by_president=False,
                 appointment_was_subject_to_senate_confirmation=False, tenure_is_at_pleasure_of_president=False,
                 holds_armed_forces_office=False, is_career_appointee_in_united_states_foreign_service=False)
    for exception in [None, *conditions]:
        post = dict(conditions)
        if exception is not None:
            post[exception] = not post[exception]
        leg["applicableUSPostOfSelfOrSpouse"] = {"executive": post}
        result = tax.calc("17014", facts)
        officer = next(iter(result.values()))["value"]["reason"] == "office"
        m.compare(dict(other, holds_appointive_office_in_federal_executive_branch=True,
                       appointment_was_by_president=post["presidential"],
                       appointment_was_subject_to_senate_confirmation=post["senateConfirmationRequired"],
                       tenure_is_at_pleasure_of_president=post["atPleasure"],
                       holds_armed_forces_office=post["armedForces"],
                       is_career_appointee_in_united_states_foreign_service=post["careerForeignService"]),
                  {office: officer, appointive: officer})
    spouse_service = "spouse_has_qualifying_federal_service_under_this_subdivision"
    for value, key in [("electedUS", "holds_elective_office_of_united_states_government"),
                       ("legislativeStaffOfUSElected", "employed_on_staff_of_united_states_legislative_branch_elective_officer"),
                       ("electedUS", spouse_service)]:
        leg["applicableUSPostOfSelfOrSpouse"] = value
        result = tax.calc("17014", facts)
        m.compare({**other, key: True}, {office: result["special"]["value"]["reason"] == "office"})

    leg["applicableUSPostOfSelfOrSpouse"] = "none"
    leg["departure"] = {"employed": {"job": job}}
    job["allYears"][0]["personalIntangibleIncomeCents"] = 0
    year = job["allYears"][1]
    money = "income_from_intangible_personal_property"
    exception = "employment_contract_intangible_income_exception_applies"
    qualifies = "outside_state_for_other_than_temporary_or_transitory_purpose_under_employment_contract"
    base = dict(domiciled_in_california=True, absent_from_california_under_employment_related_contract=True)
    for days, visits, cents, avoiding in [
        (545, 45, 20000000, False), (547, 45, 20000000, False), (546, 44, 20000000, False),
        (546, 46, 20000000, False), (546, 45, 20000000, True),
        (546, 45, 20000001, False), (546, 45, 19999999, False), (546, 45, 20000000, False)
    ]:
        first = datetime.date(2025, 12, 31) - datetime.timedelta(days=days - 1)
        job["span"]["first"] = date(first.year, first.month, first.day)
        job["principalPurposeAvoidingTax"] = avoiding
        # All return visits in this schedule start August 1.
        year["allReturnVisits"][0]["last"] = date(2025, 9, visits - 31)
        year["personalIntangibleIncomeCents"] = cents
        attrs = dict(consecutive_absence_days=days, california_return_days_during_taxable_year=visits,
                     principal_purpose_of_absence_is_to_avoid_tax_imposed_by_this_part=avoiding)
        attrs[money] = Decimal(cents) / 100
        result = tax.calc("17014", facts)
        outcome = next(iter(result.values()))["value"]["reason"]
        matches = {qualifies: outcome == "safeHarbor"}
        if days >= 546 and visits <= 45 and not avoiding:
            matches[exception] = outcome != "safeHarbor"
        m.compare(dict(base, **attrs), matches)

    # Combine the spouse's federal service with the filer's qualifying contract.
    leg["applicableUSPostOfSelfOrSpouse"] = "electedUS"
    overlap = tax.calc("17014", facts)
    both = m.query({**other, spouse_service: True, **base, **attrs}, [office, qualifies])
    equal("§17014(b)/(d) overlap", ("needs" in overlap, both), (True, {office: "holds", qualifies: "holds"}))
    leg["applicableUSPostOfSelfOrSpouse"] = "none"
    # Keep the final qualifying facts and vary the preceding year's income alone.
    job["allYears"][0]["personalIntangibleIncomeCents"] = 20000001
    result = tax.calc("17014", facts)["ordinary"]["value"]["reason"]
    current_year_only = m.query(dict(base, **attrs), [qualifies])[qualifies]
    equal("Earlier contract year exceeded limit", (result, current_year_only), ("continues", "holds"))
    m.compare({**base, **attrs, money: Decimal("200000.01")}, {qualifies: result == "safeHarbor"})
    job["allYears"][0]["personalIntangibleIncomeCents"] = 0
    worker = copy.deepcopy(job)
    leg["departure"] = {"accompanying": {"workerDomiciled": True, "job": worker, "joint": job}}
    spouse = dict(absent_from_california_to_accompany_spouse=True,
                  spouse_is_considered_outside_state_for_other_than_temporary_or_transitory_purpose_under_this_subdivision=True)
    for cents in [20000000, 20000001]:
        year["personalIntangibleIncomeCents"] = cents
        result = tax.calc("17014", facts)
        m.compare({**spouse, **attrs, money: Decimal(cents) / 100},
                  {"spouse_" + qualifies: next(iter(result.values()))["value"]["reason"] == "safeHarbor"})
    return dict(officeAndContract=dict(taxlaw=overlap, rulespec=both),
                earlierYearOverLimit=dict(taxlaw="continues", rulespecWithCurrentYearOnly=current_year_only))


def credits(tax, modules):
    m = modules["17052"]
    for itin, requested, received in product([False, True], repeat=3):
        rows = tax.paragraphs("17052", dict(usesItin=itin, requestedItinDocuments=requested, receivedSSN=received))
        m.compare(dict(individual_uses_federal_individual_taxpayer_identification_number=itin,
                       franchise_tax_board_requested_identifying_documents=requested,
                       individual_received_valid_social_security_number=received),
                  dict(itin_user_must_provide_requested_identifying_documents="enacted" in rows[63][0],
                       itin_user_must_notify_franchise_tax_board_after_valid_ssn_received="enacted" in rows[66][0]))
    nominal = m.query({}, ["investment_income_limit"])["investment_income_limit"]
    limits = []
    for interest in [4814, 4815]:
        f = tax.template("17052")["facts"]
        f["investmentItems"]["interestAndDividendsIncluding8814"] = interest
        limits.append(tax.calc("17052", f))

    m = modules["17054"]
    person = dict(ageAtClose=30, claimedForThatCalendarYear=False, sight=None)
    family = dict(status="single", federalAGI=10000, first=person, spouse=None, separateSpouseNoGrossIncome=False,
                  splitResidentJoint=False, qualifyingDependents=[], normal540NRshare=None)
    for acuity, tenths in product([999, 1000, 1001], [199, 200, 201]):
        person["sight"] = dict(betterEyeWithCorrectionNumerator=acuity, denominator=10000,
                               widestFieldTenthsOfDegree=tenths)
        rows = tax.paragraphs("17054", dict(annual2025=family))
        m.compare(dict(better_eye_central_visual_acuity_with_correcting_lenses=Decimal(acuity) / 10000,
                       widest_visual_field_diameter_angle=Decimal(tenths) / 10),
                  {"individual_is_blind": "enacted" in rows[14][0]})
    person["sight"] = None
    current = [dollars(cell) for cell in rows[19]]
    unit = m.query({}, ["base_individual_personal_exemption_credit", "dependent_personal_exemption_credit_amount"])
    # RTC §17054(h) and Form 540, line 6 test whether the credit is allowable to another taxpayer.
    for someone_else in [True, False]:
        person["claimedForThatCalendarYear"] = someone_else
        rows = tax.paragraphs("17054", dict(annual2025=family))
        m.compare(dict(credit_under_this_section_allowable_to_another_taxpayer_for_taxable_year_beginning_in_same_calendar_year=someone_else,
                       personal_exemption_credit_amount_before_subdivision_h=current[0]),
                  {"individual_personal_exemption_credit_zero_due_to_another_taxpayer": dollars(rows[0][0])})

    rows = tax.paragraphs("17054.7", {})
    factor = rows[3][0]["enacted"]["effect"]["rate"]
    modules["17054.7"].compare(
        dict(california_consumer_price_index_percentage_change_modified_for_rental_equivalent_home_ownership_all_items=Decimal("0.03"),
             immediately_preceding_taxable_year_adjusted_gross_income_limitation=95779),
        dict(adjusted_gross_income_inflation_adjustment_factor=Decimal(factor["numerator"]) / factor["denominator"],
             recomputed_adjusted_gross_income_limit=dollars(rows[4][0])))

    for approved, pay in product([True, False], [1, 15, 20040]):
        rows = tax.paragraphs("17053.6", dict(directorAgreement2717=approved, wagesEachPrisonerInProgram=[pay]))
        fraction = rows[0][1].get("enacted") if isinstance(rows[0][1], dict) else None
        if fraction:
            balance = fraction["effect"]["rationalDollars"]
            credit = Decimal(balance["numerator"]) / balance["denominator"]
        else:
            credit = dollars(rows[0][2])
        modules["17053.6"].compare(
            dict(person_is_prisoner=True, person_is_employed_in_joint_venture_program_established_under_penal_code_article_1_5=True,
                 employment_is_through_agreement_with_director_of_corrections=approved, wages_paid_or_incurred_during_taxable_year=pay),
            dict(wages_qualify_for_prisoner_joint_venture_credit=bool(fraction), prisoner_joint_venture_wage_credit=credit))
    return {"17052": dict(statutoryParameter=nominal, taxlawAt4814And4815=limits),
            "17054": dict(statutoryParameters=unit, indexed2025=current)}


def disability(tax, m):
    award = "unemployment_insurance_section_1176_refund_credit"
    refund = "unemployment_insurance_section_1176_excess_credit_tax_refund"
    final = "franchise_tax_board_action_on_section_credit_or_refund_final"
    remedies = "remedies_under_this_part_available_for_disallowed_section_credit_or_refund_claim"
    for claim, due, denied, protest in [(0, 300, False, False), (500, 300, False, False), (500, 500, False, False),
                                       (500, 501, False, False), (500, 300, True, False), (500, 300, True, True)]:
        rows = tax.paragraphs("17061", dict(entitlementUnderUIC1176=claim, taxAfterOther=due,
                                            deniedByFTB=denied, protestedUnderUIC1176_5=protest))
        attrs = dict(entitled_to_refund_under_unemployment_insurance_code_section_1176=claim > 0,
                     refund_amount_under_unemployment_insurance_code_section_1176=500,
                     tax_due_after_deduction_of_any_other_credit_under_this_part=due,
                     franchise_tax_board_disallows_section_credit_or_refund=denied,
                     claimant_files_protest_with_director_of_employment_development_under_unemployment_insurance_code_section_1176_5=protest)
        if denied:
            m.compare(attrs, {final: "enacted" in rows[1][1], remedies: "enacted" not in rows[1][0]})
            equal("FTB disallowance", rows[0], ["unmet", "unmet"])
            equal("Undiscounted potential entitlement", m.query(attrs, [award, refund]), {award: 500, refund: 200})
        else:
            applied, cash = map(dollars, rows[0])
            m.compare(attrs, {award: applied + cash, refund: cash})


def statutes(tax, engine):
    rtc = engine.specroot / "us-ca/statutes/rtc"
    modules, fixtures = {}, {}
    for path in sorted(rtc.rglob("*.yaml")):
        if path.name.endswith(".test.yaml"):
            continue
        section = ".".join(path.relative_to(rtc).with_suffix("").parts)
        if section == "17062.1":
            equal("AMT deferred", yaml.safe_load(path.read_text())["rules"], [])
            continue
        modules[section] = spec = Program(engine, path)
        fixtures[section] = spec.fixtures(yaml.safe_load(path.with_suffix(".test.yaml").read_text()),
                                           "has no formula version at 198" if section == "17038" else None)
    equal("Historical 1983 and 1984 cases", len(fixtures["17038"]["failed"]), 2)
    other = geographic_and_time(tax, modules)
    other["17014"] = residence(tax, modules["17014"])
    other.update(credits(tax, modules))
    disability(tax, modules["17061"])
    regular = tax.paragraphs("17041", {})[11][0]["enacted"]["effect"]["instruction"]["text"]
    equal("§17041(f)", regular, "Treat the levy as regular income tax.")
    modules["17041"].compare({}, {"tax_imposed_by_this_part_is_surtax": False})
    for number, spec in modules.items():
        active = {k for k, r in spec.rules.items() if r["kind"] == "derived"}
        equal(number + " outputs compared", set(spec.checked), active)
    return dict(fixtures=fixtures, examples=other, compared={n: m.checked for n, m in modules.items()},
                matchedCases=sum(m.compared for m in modules.values()),
                matchedOutputs=sum(sum(m.checked.values()) for m in modules.values()))


PILOT = "pilot_liability_pipeline"
HOLD = "2026_resident_liability_source_hold"
CA_POLICY = Path("us-ca/policies/income_tax")


def policy_program(engine, name, text, variant):
    root = engine.workdir / variant / "rulespec-us"
    adapted = root / CA_POLICY / (name + ".yaml")
    adapted.parent.mkdir(parents=True, exist_ok=True)
    adapted.write_text(text)
    return Program(Engine(root, engine.executable, root.parent / "compiled"), adapted)


def policies(engine):
    """Keep the official compiler failures separate from adapted executions."""
    report = {}
    for name in [HOLD, PILOT]:
        path = engine.specroot / CA_POLICY / (name + ".yaml")
        try:
            engine.compile(path)
        except RuntimeError as exc:
            if "removed plural `corpus_citation_paths`" not in str(exc):
                raise
        else:
            raise ValueError(f"Expected citation schema error in {name}")
        raw = path.read_text()
        text, n = re.subn(r"    corpus_citation_paths:\n      - (.+)\n(?:      - .+\n)+",
                          r"    corpus_citation_path: \1\n", raw, count=1)
        equal(name + " singular citation", n, 1)
        equal(name + " unchanged rules and inputs", text[text.index("\nrules:"):], raw[raw.index("\nrules:"):])
        spec = policy_program(engine, name, text, "citation")
        cases = yaml.safe_load(path.with_suffix(".test.yaml").read_text())
        summary = spec.fixtures(cases, "has no value for key" if name == PILOT else None)
        report[name] = dict(original="plural citation rejected", citationOnly=summary)
        if name == HOLD:
            mixed = dict(ca_pit_2026_is_full_year_california_resident_return=True,
                         ca_pit_2026_filing_status_single=False,
                         ca_pit_2026_filing_status_married_separate=False,
                         ca_pit_2026_filing_status_joint_or_surviving_spouse=True,
                         ca_pit_2026_filing_status_head_of_household=True)
            valid = "ca_pit_2026_filing_status_is_valid"
            equal("Joint and head of household", spec.query(mixed, [valid], calendar(2026))[valid], "not_holds")

    # Eager evaluation looks up missing terminal keys even in a branch not selected.
    # Supply each value from the published *_top_bracket_base output.
    equal("Policy to adapt", name, PILOT)
    totals = {}
    for series in "xyz":
        prefix = f"ca_pit_pilot_schedule_{series}"
        key = prefix + "_top_bracket_base"
        amount = spec.query({}, [key], calendar(2026))[key]
        index = len(spec.rules[prefix + "_base"]["versions"][0]["values"])
        start = text.index("  - name: " + prefix + "_base\n")
        close = text.index("}", text.index("values: {", start))
        text = text[:close] + f", {index}: {amount}" + text[close:]
        totals[series] = amount
    padded = policy_program(engine, PILOT, text, "terminal")
    report[PILOT]["topBases"] = totals
    report[PILOT]["filledTerminalKeys"] = padded.fixtures(cases)
    return spec, padded, report


def whole(amount):
    return int(amount.quantize(Decimal(1), rounding=ROUND_HALF_UP))


def schedules(tax, citation_only, filled):
    """Form 540-ES (2026) uses the 2025 resident schedules at line 4."""
    valid = "ca_pit_pilot_rate_schedule_applicable"
    rate = "ca_pit_pilot_estimated_tax_rate_schedule_amount"
    health = "ca_pit_pilot_behavioral_health_services_tax"
    total = "ca_pit_pilot_estimated_tax_schedule_branch_total"
    outputs = [valid, rate, health, total]
    matched, table, needs_index, rounding = Counter(), {}, Counter(), []
    samples, health_by_income = {}, {}
    for filing, group in [("single", "x"), ("mfj", "y"), ("hoh", "z"), ("mfs", "x"), ("qss", "y")]:
        amounts = {100100}
        if filing not in ("mfs", "qss"):
            amounts.update([100000, 100001, 125000, 999999, 1000000, 1000001, 1000049, 1000050, 1000051])
            upper = citation_only.rules[f"ca_pit_pilot_schedule_{group}_upper"]["versions"][0]["values"]
            amounts.update(int(x) + d for x in upper.values() for d in [-1, 0, 1])
        for income in sorted(amounts):
            inputs = dict(ca_pit_pilot_supplied_completed_taxable_income=income,
                          ca_pit_pilot_filing_status_joint_or_qualifying_surviving_spouse=group == "y",
                          ca_pit_pilot_filing_status_head_of_household=group == "z")
            values = filled.query(inputs, outputs, calendar(2026))
            try:
                observed = citation_only.query(inputs, outputs, calendar(2026))
            except RuntimeError as exc:
                if "has no value for key" not in str(exc):
                    raise
                needs_index[filing] += 1
            else:
                equal(f"{filing} {income} citation-only pilot", values, observed)
            deduction = 5706 if group == "x" else 11412
            base = dict(kind=dict(person=dict(filing=filing, accountingChangeShortYear=False, lumpSum17504b=False)),
                        agiAsResidentIncludingPriorYears=income + deduction, apportionedIncome=None,
                        child3800=None, incomesElected3803=[], itemizing=False, fullDeduction=deduction)
            amount = tax.calc("17041", base)["ordinary"]["value"]["wholeTax"]
            if income <= 100000:
                equal("Schedule sentinel", (values[valid], values[rate]), ("not_holds", 0))
                table[filing] = amount
                continue
            if income not in health_by_income:
                answer = tax.calc("17043", {"resident540": {"taxableLine19": income}})
                if income <= 1000000:
                    equal("§17043 lower bound", answer, "outside")
                    cents, surcharge = 0, 0
                else:
                    raw = answer["ordinary"]["value"]["surcharge"]["assessment"]
                    cents, surcharge = raw["addedCents"], raw["wholeDollarsOnReturn"]
                health_by_income[income] = (cents, surcharge)
            cents, surcharge = health_by_income[income]
            equal(f"{filing} {income} lines 31 and 62",
                  (values[valid], whole(values[rate]), values[health] * 100, whole(values[health])),
                  ("holds", amount, cents, surcharge))
            equal("Unrounded total", values[total], values[rate] + values[health])
            matched[filing] += 1
            if whole(values[total]) != amount + surcharge:
                rounding.append([filing, income, values[rate], values[health], whole(values[total]), amount + surcharge])
            if filing == "single" and income in [100100, 1000001, 1000050]:
                samples[str(income)] = [values[rate], values[health], amount, surcharge]
    mixed = dict(ca_pit_pilot_supplied_completed_taxable_income=125000,
                 ca_pit_pilot_filing_status_joint_or_qualifying_surviving_spouse=True,
                 ca_pit_pilot_filing_status_head_of_household=True)
    selected = citation_only.query(mixed, [rate, "ca_pit_pilot_schedule_y_tax"], calendar(2026))
    equal("Pilot prioritizes Y when both flags are true", selected[rate], selected["ca_pit_pilot_schedule_y_tax"])
    return dict(matched=matched, neededTerminalKeys=needs_index, tableAt100000=table, mixedStatus=selected[rate],
                roundTotalVersusRoundLines=rounding, singleExamples=samples)


def check(project, root, executable, work):
    paths = [*(root / "us-ca/statutes/rtc").rglob("*.yaml"), *(root / CA_POLICY).rglob("*.yaml")]
    tax = TaxLaw(project)
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="rulespec-", dir=work) as tmp:
        # The pinned engine requires a rulespec-us root and rejects unrelated programs/.
        staged = Path(tmp) / "rulespec-us"
        digest = hashlib.sha256()
        for path in sorted(paths):
            name = path.relative_to(root)
            data = path.read_bytes()
            digest.update(name.as_posix().encode() + b"\0" + data + b"\0")
            target = staged / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        equal("RuleSpec California source digest", digest.hexdigest(), CALIFORNIA_SHA256)
        engine = Engine(staged, executable, Path(tmp) / "artifacts")
        readings = statutes(tax, engine)
        citation_only, filled, comparisons = policies(engine)
        amounts = schedules(tax, citation_only, filled)
    print(json.dumps(dict(rulespec=REVISION, engine=ENGINE_SHA256, rtc=readings,
                          policyFixtures=comparisons, schedules=amounts, leanCalculations=tax.counts),
                     default=str, indent=2, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path, help="built Lean project")
    parser.add_argument("--rulespec", required=True, type=Path, help=f"rulespec-us checkout at {REVISION}")
    parser.add_argument("--engine", required=True, type=Path, help="Linux x86_64 axiom-rules-engine v0.2.2")
    parser.add_argument("--work", required=True, type=Path, help="parent of temporary build directories")
    args = parser.parse_args()
    check(args.project.resolve(), args.rulespec.resolve(), args.engine.resolve(), args.work.resolve())
