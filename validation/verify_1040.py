"""Reconcile the 16 discrepant 2025 Form 1040 totals from the synthetic run.

The formulas below are restricted to these households and IRS table bands.
Read facts, never calculated amounts, as inputs. See CROSS_VALIDATION.md for
the form lines, filing assumptions, and the two independent rounding choices.
"""
import argparse
from fractions import Fraction as F
import json
from math import ceil
from pathlib import Path

from compare_emmilco import FIELDS, UPSTREAM, dollars, households

CASES = {
    'student-edge.485', 'senior-edge.487', 'business.474',
    'surtax.61', 'surtax.124', 'surtax.125', 'surtax.187', 'surtax.250',
    'surtax.310', 'surtax.313', 'surtax.314',
    'gain.499', 'gain.511', 'gain.523', 'gain.535', 'gain.547',
}


def rounded(amount, scale):
    """Nearest nonnegative 1/scale, halves up. No binary floating point."""
    if amount < 0:
        raise ValueError('Negative line outside the audited examples')
    return F((amount * scale + F(1, 2)) // 1, scale)


def income_tax(filing, x):
    # IRS 1040 instructions pp. 76, 79–80. Only the rows used here.
    if filing == 'single' and 66_700 <= x < 66_800:
        return 9_594 if x < 66_750 else 9_605
    if filing in ('mfj', 'qss'):
        if 99_950 <= x < 100_000:
            return 11_823
        if 100_000 <= x <= 206_700:
            return x * F(22, 100) - 10_172
        if 206_700 < x <= 394_600:
            return x * F(24, 100) - 14_306
    else:
        head = filing == 'hoh'
        if 103_350 < x <= 197_300:
            return x * F(24, 100) - (8_892 if head else 7_153)
        if 197_300 < x <= (250_500 if head else 250_525):
            return x * F(32, 100) - (24_676 if head else 22_937)
    raise ValueError(f'Outside selected tax rows: {filing} {x}')


def worksheet(c, scale, three_places):
    def line(amount):
        return rounded(amount, scale)

    filing, wages = c['status'], c['wages']
    joint = filing == 'mfj'
    joint_rates = joint or filing == 'qss'
    standard = 31_500 if joint_rates else (23_625 if filing == 'hoh' else 15_750)
    # Both age-65 spouses in the senior fixture itemize more than $34,700.
    deduction = max(standard + (3_200 if c['age'] == 65 else 0), c['salt'])

    # Schedule 1 line 21, Schedule SE lines 4a, 9–13 and Form 8995.
    ratio = F(max(0, wages - 85_000), 15_000) if c['loan'] else 0
    loan = line(c['loan'] * (1 - (rounded(ratio, 1000) if three_places else ratio)))
    earnings = line(c['profit'] * F(9235, 10000))
    social = line(min(earnings, max(0, 176_100 - wages)) * F(124, 1000))
    se = social + line(earnings * F(29, 1000))
    half = line(se / 2)
    investment = c['dividends'] + c['longGain'] + c['shortGain'] + c['interest']
    agi = wages + c['profit'] + investment - loan - half
    qbi = line(min(c['profit'] - half, agi - deduction) / 5)
    # Schedule 1-A lines 34–37 are separate reported amounts.
    senior = 2 * (6_000 - line((agi - 150_000) * F(6, 100))) if c['age'] == 65 else 0
    total_deductions = deduction + qbi + senior
    taxable = agi - total_deductions

    # Schedule D and Qualified Dividends and Capital Gain Tax Worksheet.
    special = c['dividends'] + min(c['longGain'], c['shortGain'] + c['longGain'])
    ordinary = taxable - special
    zero = 96_700 if joint_rates else (64_750 if filing == 'hoh' else 48_350)
    upper = 600_050 if joint_rates else 300_000  # conservative bound for other statuses
    if special and not (zero <= ordinary <= taxable <= upper):
        raise ValueError('Gains outside the audited 15% bracket')
    regular = line(min(income_tax(filing, taxable),
                       income_tax(filing, ordinary) + special * F(15, 100)))
    # Form 6251: no preferences other than adding back reported deductions.
    # Here AMTI <= AGI, the exemption is intact and even 28% cannot exceed tax.
    exempt = 137_000 if joint_rates else (68_500 if filing == 'mfs' else 88_100)
    if agi > 626_350 or max(0, agi - exempt) * F(28, 100) >= regular:
        raise ValueError('A full AMT calculation is needed')
    # Schedule 8812 lines 5–14. No other credits in these particular returns.
    over = max(0, agi - (400_000 if joint else 200_000))
    child = min(regular, max(0, c['children'] * 2_200 - 50 * ceil(F(over, 1_000))))
    # Forms 8959 and 8960 use different thresholds for a surviving spouse.
    med_start = 250_000 if joint else (125_000 if filing == 'mfs' else 200_000)
    niit_start = 250_000 if joint_rates else med_start
    med = line(max(0, wages + earnings - med_start) * F(9, 1_000))
    niit = line(min(investment, max(0, agi - niit_start)) * F(38, 1_000))
    other = se + med + niit
    rows = {'6b': 0, '11b': agi, '12e': deduction, 's1a_deductions': senior,
            'qbi_deduction': qbi, '14': total_deductions, '15': taxable,
            '16': regular, '19': child, '21': child, '22': regular - child,
            '23': other, '24': regular - child + other, '27a': 0, '28': 0, '32': 0,
            'amt': 0, 'med': med, 'niit': niit}
    return {k: v * scale for k, v in rows.items()}


def verify(data):
    inputs = households()
    rows = data['returns']
    if data['commit'] != UPSTREAM or [r['facts'] for r in rows] != inputs:
        raise ValueError('Unexpected comparison version or household data')
    differences = {r['facts']['id']: r for r in rows
                   if r['ours']['24'] != dollars(r['upstreamCents']['24'])}
    if set(differences) != CASES:
        raise ValueError(f'Review changed discrepancies: {set(differences) ^ CASES}')
    for key, row in differences.items():
        c = row['facts']
        for side, scale, short in [('ours', 1, False), ('upstreamCents', 100, True)]:
            expected = worksheet(c, scale, short)
            for k in FIELDS + (['amt', 'med', 'niit'] if side == 'ours' else []):
                actual = row[side][k]
                if type(actual) is not int or actual != expected[k]:
                    raise ValueError(f'{key} {side} {k}: got {actual}, expected {expected[k]}')
        print(key, c['status'], row['ours']['24'], row['upstreamCents']['24'], sep='\t')
    c = differences['student-edge.485']['facts']
    for scale in (1, 100):
        for short in (False, True):
            r = worksheet(c, scale, short)
            print('Loan sensitivity', scale, '3 places' if short else 'exact', r['15'], r['24'])
    print(f'{len(differences)} returns verified, {2 * len(FIELDS) * len(differences)} line amounts')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('comparison', type=Path)
    verify(json.loads(parser.parse_args().comparison.read_text()))
