// Run from a built, pinned emmilco/us-tax-model checkout.
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { pathToFileURL } from 'node:url'

const moduleAt = name => import(pathToFileURL(resolve('engine/dist', name + '.js')))
const { loadCanonical } = await moduleAt('canonical')
const { defaultTable, resolveInputs } = await moduleAt('fixture-inputs')
const { evaluate } = await moduleAt('eval')
const data = loadCanonical('canonical/2025')
const defaults = defaultTable('federal')

function household(c) {
  const joint = c.status === 'mfj'
  const children = Array.from({length: c.children}, (_, k) => 'kid' + k)
  const a = {
    'f1040.status': c.status,
    '$person': joint ? ['taxpayer', 'spouse'] : ['taxpayer'],
    'household.married_dec31': joint || c.status === 'mfs',
    'household.home_cost': c.status === 'hoh' || c.status === 'qss',
    'household.considered_unmarried': c.status === 'hoh',
    'household.qss_eligible': c.status === 'qss',
    'person[taxpayer].birth_year': 2025 - c.age,
    'person[taxpayer].blind': c.blind,
    '$dependent': children,
  }
  if (joint) a['person[spouse].birth_year'] = 2025 - c.spouseAge
  for (const k of children) {
    a['dependent[' + k + '].age'] = c.childAge
    a['dependent[' + k + '].months'] = 12
    a['dependent[' + k + '].lived_all_year'] = true
    a['dependent[' + k + '].own_child'] = true
  }
  const ssWages = Math.min(176100, c.wages)
  a['$w2@person[taxpayer]'] = ['job']
  a['person[taxpayer].w2[job].box1'] = 100 * c.wages
  const otherWages = Math.min(176100, c.wages - c.tips)
  a['person[taxpayer].w2[job].box3'] = 100 * otherWages
  a['person[taxpayer].w2[job].box7'] = 100 * (ssWages - otherWages)
  a['person[taxpayer].w2[job].box4'] = Math.floor((620 * ssWages + 50) / 100)
  a['person[taxpayer].w2[job].box5'] = 100 * c.wages
  a['person[taxpayer].w2[job].box6'] = Math.floor((145 * c.wages + 90 * Math.max(c.wages - 200000, 0) + 50) / 100)
  if (c.interest) {
    a['$interest'] = ['bank']
    a['interest[bank].amount'] = 100 * c.interest
  }
  if (c.dividends) {
    a['div.any'] = true
    a['sb.ordinary_dividends'] = 100 * c.dividends
    a['f1040.line3a'] = 100 * c.dividends
  }
  if (c.shortGain || c.longGain) {
    a['$sales'] = ['short', 'long']
    for (const [name, box, gain] of [['short', 'A', c.shortGain], ['long', 'D', c.longGain]]) {
      a['sales[' + name + '].box'] = box
      a['sales[' + name + '].reported_basis'] = 1000000
      a['sales[' + name + '].proceeds'] = 1000000 + gain * 100
    }
  }
  if (c.benefits) {
    a['ssb.any'] = true
    a['ssb.benefits'] = 100 * c.benefits
  }
  if (c.profit) {
    a['$sc@person[taxpayer]'] = ['shop']
    a['person[taxpayer].sc[shop].line1'] = 100 * c.profit
  }
  if (c.loan) {
    a['sli.any'] = true
    a['sli.interest'] = 100 * c.loan
  }
  if (c.ot) {
    a['s1a.overtime'] = true
    a['$otjob@person[taxpayer]'] = ['job']
    a['person[taxpayer].otjob[job].flsa'] = true
    a['person[taxpayer].otjob[job].method'] = 'premium'
    a['person[taxpayer].otjob[job].statement'] = 100 * c.ot
  }
  if (c.tips) {
    a['s1a.tips'] = true
    a['$tipjob@person[taxpayer]'] = ['job']
    a['person[taxpayer].tipjob[job].listed'] = true
    a['person[taxpayer].tipjob[job].tips'] = 100 * c.tips
  }
  if (c.car) {
    a['s1a.carloan'] = true
    a['$carloan'] = ['loan']
    a['carloan[loan].requirements'] = true
    a['carloan[loan].vehicle'] = true
    a['carloan[loan].interest'] = 100 * c.car
  }
  if (c.salt) {
    a['sa.state_tax_any'] = true
    a['sa.line5a'] = 100 * c.salt
    a['sa.elect_itemize'] = true
  }
  if (c.hsaPaid || c.hsaDraw) {
    a['$f8889@person[taxpayer]'] = ['hsa']
    const h = 'person[taxpayer].f8889[hsa].'
    a[h + 'line2'] = 100 * c.hsaPaid
    a[h + 'coverage_year'] = 'changed'
    a[h + 'months_eligible'] = 12
    a[h + 'dec_coverage'] = 'self_only'
    a[h + 'line14a'] = 100 * c.hsaDraw
    a[h + 'medical'] = 100 * c.medical
  }
  return resolveInputs(a, data, c.id, 'federal', defaults)
}

const fields = ['1z', '6b', '11b', '12e', '14', '15', '16', '19', '21', '22',
                '23', '24', '27a', '28', '32']
const targets = fields.map(n => 'f1040.line' + n)
targets.push('f1040.qbi_deduction', 'f1040.s1a_deductions')
for (const c of JSON.parse(readFileSync(process.argv[2], 'utf8'))) {
  const inputs = household(c)
  const {values} = evaluate(data, inputs, targets)
  const out = {id: c.id, inputs}
  for (const k of targets) {
    const v = values.get(k)
    out[k.slice(6).replace(/^line/, '')] = v?.kind === 'money' ? v.cents : v
  }
  console.log(JSON.stringify(out))
}
