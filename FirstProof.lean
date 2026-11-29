import Incorporated

namespace FirstProof
open TaxLaw Incorporation SupportReading

-- 本例用加州 §17091 两款正文对应的模型。
-- 适用范围、优先规则、资格、引用版本和日期均需凭据。
theorem spousal_income (f : SupportReading.Facts)
    (within : covered Incorporated.payee f)
    (ruleA : f.context.higher Incorporated.payee.base.source = some false)
    (ruleB : f.context.higher Incorporated.payee.second = some false)
    (vintage : f.context.confirmedDate = some 20150101)
    (ok : Alimony.eligible f.agreement.document f.payment)
    (after2018 : 20181231 < f.agreement.executed.stamp)
    (effective : f.agreement.executed.stamp ≤ f.payment.day.stamp)
    (by2025 : f.payment.day.stamp ≤ 20251231) :
    outcome Incorporated.payee f = .refer 20150101 ∧
    Alimony.taxable f.agreement false f.payment = 0 ∧
    Alimony.taxable f.agreement true f.payment = Alimony.spousal f.payment := by
  obtain ⟨us, ca⟩ := Alimony.split_window f.agreement f.payment.day after2018 effective by2025
  constructor
  · simp [outcome, overrides, disputed, ending, within, ca,
      exception, ordinary, Directive.source, ruleA, ruleB, specified,
      Incorporated.payee.express, vintage]
  · simp [Alimony.taxable, us, ca, ok]

-- 缺少正确版本，模型不允许得出任何日期的援引结论。
theorem needs_2015 (f : SupportReading.Facts) (day : Nat)
    (missing : f.context.confirmedDate ≠ some 20150101) :
    outcome Incorporated.payee f ≠ .refer day := by
  intro refers
  obtain ⟨whenEq, checked, _⟩ := actual_payment Incorporated.payee f day refers
  exact missing (whenEq ▸ checked)

-- 下例假设加州 §17072 在本次申报适用，参考版本已确认。
-- 输入依次为 §62 后面的款项路径，以及是否有更高优先级规则。
def teacherInquiry (path : List String) (priority : Option Bool) : Incorporation.Context where
  regime := .individual
  address := ⟨"62",path,[]⟩
  confirmedDate := some 20250101
  operative := fun k => k.key.startsWith (Incorporated.block17072.version.key ++ "/")
  holds := fun _ _ => false
  higher := fun _ => priority

-- 同一条既援引 §62，又明确排除 §62(a)(2)(D) 和 §62(a)(21)。
-- 排除覆盖 D(i)，不波及同层的 A，优先顺序未知时保留疑问。
set_option maxRecDepth 100000 in
theorem teacher_exception :
    let read := fun p h => References.resolve Incorporated.block17072 (teacherInquiry p h)
    read ["a","2","D","i"] (some false) = .excludedHere ∧
    read ["a","21"] (some false) = .excludedHere ∧
    read ["a","2","A"] (some false) = .refer 20250101 ∧
    read ["a","2","D"] none = .reviewPriority := by decide +kernel

end FirstProof
