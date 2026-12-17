import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国增值税法》第8条第2款、第9条第1款、
第11条、第12条、第14条、第21条、第23条第1款 ·
小规模纳税人标准与应纳税额计算

2026-01-01 施行。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S067），全法共38条。

本专题只核七处：第9条第1款小规模纳税人标准（年应征
增值税销售额未超过五百万元）；第8条第2款、第11条与
第14条第2款简易计税（销售额乘以百分之三征收率）；
第14条第1款一般计税余额与第21条当期进项税额大于
销项税额部分的结转或者退还选择；第14条第3款进口货物
组成计税价格与应纳税额；第12条两项以上应税交易涉及
不同税率、征收率未分别核算时从高适用税率；第23条
第1款小规模纳税人销售额未达到起征点免征、达到起征点
全额计算缴纳。第10条税率已有既有登记，第24条免税项目
另有在审专题，本专题不重证、不触碰。

金额以人民币元精确有理数计，销售额、税额等金额入参为负
属非法输入，不产生结果。一般计税余额可为负（进项大于
销项），本专题按条文公式如实给出负余额并单列超出部分，
不钳制为零；结转下期继续抵扣或者申请退还的选择及国务院
规定不在模型内。第9条第3款国务院调整小规模纳税人标准、
第23条第2款起征点标准由国务院规定，均属外部事项：
本专题按条文五百万元标准建模，起征点以外部参数给出。
资格未定时不给出确定结果；条文不适用的情形返回无结果，
不编码为零税额或者结论否定。
-/

namespace CnLaw.Semantics.Economic.ValueAddedTax.SmallScaleAndComputation
open CnLaw CnLaw.Organization

/-- 第9条第1款小规模纳税人标准：年应征增值税销售额
未超过五百万元（恰为五百万元仍在内）的为小规模纳税人，
超过的不是；销售额为负属非法输入，不产生结果。 -/
@[legal_model] def smallScaleStatus :
    LegalModel (Rat → Option FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_067", "2026-01-01", 9, "1"⟩,
        "本法所称小规模纳税人，是指年应征增值税销售额未超过五百万元的纳税人。"⟩
     methods := [.literal]
     conclusion := "年应征增值税销售额未超过五百万元的纳税人是小规模纳税人，超过的不是。"
     scopeNote := "只核第9条第1款五百万元标准；第9条第3款国务院调整标准的情形不在模型内，年应征增值税销售额的核定口径由外部给出。"
     externalFacts := ["年应征增值税销售额（人民币元，精确有理数）"] },
   fun annualSales =>
     if annualSales < 0 then none
     else if annualSales ≤ 5000000 then some .established
     else some .negated⟩

theorem smallScaleStatus_established_iff (annualSales : Rat) :
    smallScaleStatus.expected annualSales = some .established ↔
      0 ≤ annualSales ∧ annualSales ≤ 5000000 := by
  simp only [smallScaleStatus]
  split
  · simp; grind
  · split
    · simp; grind
    · simp; grind

theorem smallScaleStatus_negated_iff (annualSales : Rat) :
    smallScaleStatus.expected annualSales = some .negated ↔
      5000000 < annualSales := by
  simp only [smallScaleStatus]
  split
  · simp; grind
  · split
    · simp; grind
    · simp; grind

theorem smallScaleStatus_negative_none (annualSales : Rat)
    (h : annualSales < 0) :
    smallScaleStatus.expected annualSales = none := by
  simp [smallScaleStatus, h]

theorem smallScaleStatus_boundary :
    smallScaleStatus.expected 5000000 = some .established ∧
      smallScaleStatus.expected (5000000 + 1 / 100) =
        some .negated ∧
      smallScaleStatus.expected 0 = some .established := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [smallScaleStatus] <;> grind

/-- 第8条第2款、第11条与第14条第2款简易计税：
小规模纳税人可以按照销售额和征收率计算应纳税额的
简易计税方法计算缴纳增值税，征收率为百分之三，
应纳税额为当期销售额乘以征收率。非小规模纳税人
本方法不适用，不产生结果（不编码为零）；小规模
资格未定或者销售额为负时亦不产生结果。 -/
@[legal_model] def simplifiedTax :
    LegalModel (FactStatus → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_067", "2026-01-01", 14, "2"⟩,
        "按照简易计税方法计算缴纳增值税的，应纳税额为当期销售额乘以征收率。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_067", "2026-01-01", 8, "2"⟩,
       "小规模纳税人可以按照销售额和征收率计算应纳税额的简易计税方法，计算缴纳增值税。"⟩,
       .relatedProvision, "简易计税方法限于小规模纳税人。"⟩,
       ⟨⟨⟨.registered "cn_05_067", "2026-01-01", 11, "1"⟩,
       "适用简易计税方法计算缴纳增值税的征收率为百分之三。"⟩,
       .relatedProvision, "征收率固定为百分之三。"⟩]
     conclusion := "小规模纳税人简易计税应纳税额等于当期销售额乘以百分之三。"
     scopeNote := "只核简易计税公式与征收率；小规模纳税人登记选择一般计税（第9条第2款）与起征点免征（第23条）另行建模或者不在本模型内，销售额核定由外部给出。"
     externalFacts := ["是否为小规模纳税人",
       "当期销售额（人民币元，精确有理数）"] },
   fun smallScale sales =>
     match smallScale with
     | .established =>
       if 0 ≤ sales then some (sales * (3 / 100)) else none
     | .negated => none
     | .undetermined => none⟩

theorem simplifiedTax_formula (sales : Rat) (h : 0 ≤ sales) :
    simplifiedTax.expected .established sales =
      some (sales * (3 / 100)) := by
  simp [simplifiedTax, h]

theorem simplifiedTax_not_applicable (sales : Rat) :
    simplifiedTax.expected .negated sales = none ∧
      simplifiedTax.expected .undetermined sales = none :=
  ⟨rfl, rfl⟩

theorem simplifiedTax_negative_none (sales : Rat)
    (h : sales < 0) :
    simplifiedTax.expected .established sales = none := by
  simp only [simplifiedTax]
  rw [ite_eq_right (by grind)]

theorem simplifiedTax_zero_iff (sales : Rat) (h : 0 ≤ sales) :
    simplifiedTax.expected .established sales = some 0 ↔
      sales = 0 := by
  rw [simplifiedTax_formula sales h]
  simp; grind

theorem simplifiedTax_monotone (salesA salesB : Rat)
    (hA : 0 ≤ salesA) (h : salesA ≤ salesB) :
    ∃ taxA taxB,
      simplifiedTax.expected .established salesA = some taxA ∧
      simplifiedTax.expected .established salesB = some taxB ∧
      taxA ≤ taxB := by
  refine ⟨salesA * (3 / 100), salesB * (3 / 100),
    simplifiedTax_formula salesA hA,
    simplifiedTax_formula salesB (by grind), by grind⟩

theorem simplifiedTax_example :
    simplifiedTax.expected .established 10000 = some 300 := by
  simp [simplifiedTax]; grind

/-- 第14条第1款与第21条一般计税：应纳税额为当期
销项税额抵扣当期进项税额后的余额；当期进项税额
大于当期销项税额的部分，纳税人可以按照国务院的
规定选择结转下期继续抵扣或者申请退还。余额与超出
部分分列：余额可为负，超出部分在进项不大于销项时
为零。销项、进项任一为负不产生结果。 -/
@[legal_model] structure GeneralResult where
  /-- 当期销项税额抵扣当期进项税额后的余额，可为负。 -/
  taxPayableBalance : Rat
  /-- 当期进项税额大于当期销项税额的部分，可选择结转或者退还。 -/
  excessInputTax : Rat
deriving Repr, DecidableEq

@[legal_model] def generalTax :
    LegalModel (Rat → Rat → Option GeneralResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_067", "2026-01-01", 14, "1"⟩,
        "按照一般计税方法计算缴纳增值税的，应纳税额为当期销项税额抵扣当期进项税额后的余额。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_067", "2026-01-01", 21, "1"⟩,
       "当期进项税额大于当期销项税额的部分，纳税人可以按照国务院的规定选择结转下期继续抵扣或者申请退还。"⟩,
       .relatedProvision, "进项超出销项的部分单列，供结转或者退还选择。"⟩]
     conclusion := "一般计税余额等于当期销项税额减当期进项税额，进项超出部分单列。"
     scopeNote := "只核余额公式与超出部分；结转下期继续抵扣或者申请退还的选择、国务院规定与不得抵扣进项税额（第22条）不在模型内，销项与进项税额核定由外部给出。"
     externalFacts := ["当期销项税额（人民币元，精确有理数）",
       "当期进项税额（人民币元，精确有理数）"] },
   fun outputTax inputTax =>
     if 0 ≤ outputTax ∧ 0 ≤ inputTax then
       some ⟨outputTax - inputTax,
         if inputTax ≤ outputTax then 0
         else inputTax - outputTax⟩
     else
       none⟩

theorem generalTax_formula (outputTax inputTax : Rat)
    (h : 0 ≤ outputTax ∧ 0 ≤ inputTax) :
    generalTax.expected outputTax inputTax =
      some ⟨outputTax - inputTax,
        if inputTax ≤ outputTax then 0
        else inputTax - outputTax⟩ := by
  simp [generalTax, h]

theorem generalTax_conservation (outputTax inputTax : Rat)
    (result : GeneralResult)
    (h : generalTax.expected outputTax inputTax = some result) :
    result.taxPayableBalance + inputTax = outputTax ∧
      0 ≤ outputTax ∧ 0 ≤ inputTax := by
  simp only [generalTax] at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    subst h; exact ⟨by grind, hv.1, hv.2⟩
  · simp at h

theorem generalTax_excess_positive_iff (outputTax inputTax : Rat)
    (h : 0 ≤ outputTax ∧ 0 ≤ inputTax) :
    (∃ result, generalTax.expected outputTax inputTax =
        some result ∧ 0 < result.excessInputTax) ↔
      outputTax < inputTax := by
  rw [generalTax_formula outputTax inputTax h]
  constructor
  · rintro ⟨result, hr, hpos⟩
    simp only [Option.some.injEq] at hr
    subst hr
    split at hpos
    · grind
    · grind
  · intro hlt
    refine ⟨_, rfl, ?_⟩
    simp only
    rw [ite_eq_right (by grind)]; grind

theorem generalTax_negative_balance_iff (outputTax inputTax : Rat)
    (h : 0 ≤ outputTax ∧ 0 ≤ inputTax) :
    (∃ result, generalTax.expected outputTax inputTax =
        some result ∧ result.taxPayableBalance < 0) ↔
      outputTax < inputTax := by
  rw [generalTax_formula outputTax inputTax h]
  constructor
  · rintro ⟨result, hr, hneg⟩
    simp only [Option.some.injEq] at hr
    subst hr; simp only at hneg; grind
  · intro hlt
    exact ⟨_, rfl, by simp only; grind⟩

theorem generalTax_equal_boundary (amount : Rat)
    (h : 0 ≤ amount) :
    generalTax.expected amount amount = some ⟨0, 0⟩ := by
  rw [generalTax_formula amount amount ⟨h, h⟩]
  simp; grind

theorem generalTax_negative_input_none (outputTax inputTax : Rat)
    (h : outputTax < 0 ∨ inputTax < 0) :
    generalTax.expected outputTax inputTax = none := by
  simp only [generalTax]
  rw [ite_eq_right (by grind)]

/-- 第14条第3款进口货物：按照组成计税价格乘以适用
税率计算缴纳增值税，组成计税价格为关税计税价格加上
关税和消费税。组成计税价格与应纳税额分列，适用税率
由外部按第10条等规定给出；任一金额或者税率为负
不产生结果。 -/
@[legal_model] structure ImportResult where
  /-- 组成计税价格：关税计税价格加上关税和消费税。 -/
  composedPrice : Rat
  /-- 应纳税额：组成计税价格乘以适用税率。 -/
  taxPayable : Rat
deriving Repr, DecidableEq

@[legal_model] def importTax :
    LegalModel (Rat → Rat → Rat → Rat → Option ImportResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_067", "2026-01-01", 14, "3"⟩,
        "进口货物，按照本法规定的组成计税价格乘以适用税率计算缴纳增值税。组成计税价格，为关税计税价格加上关税和消费税；国务院另有规定的，从其规定。"⟩
     methods := [.literal]
     conclusion := "进口货物组成计税价格等于关税计税价格加关税加消费税，应纳税额等于组成计税价格乘以适用税率。"
     scopeNote := "只核组成计税价格与乘税率公式；适用税率档次（第10条已有登记）、关税与消费税核定及国务院另有规定不在模型内。"
     externalFacts := ["关税计税价格、关税、消费税（人民币元，精确有理数）",
       "适用税率（精确有理数）"] },
   fun customsPrice duty consumptionTax rate =>
     if 0 ≤ customsPrice ∧ 0 ≤ duty ∧ 0 ≤ consumptionTax ∧
         0 ≤ rate then
       some ⟨customsPrice + duty + consumptionTax,
         (customsPrice + duty + consumptionTax) * rate⟩
     else
       none⟩

theorem importTax_formula (customsPrice duty consumptionTax
    rate : Rat)
    (h : 0 ≤ customsPrice ∧ 0 ≤ duty ∧ 0 ≤ consumptionTax ∧
      0 ≤ rate) :
    importTax.expected customsPrice duty consumptionTax rate =
      some ⟨customsPrice + duty + consumptionTax,
        (customsPrice + duty + consumptionTax) * rate⟩ := by
  simp [importTax, h]

theorem importTax_composed_ge_components (customsPrice duty
    consumptionTax rate : Rat)
    (h : 0 ≤ customsPrice ∧ 0 ≤ duty ∧ 0 ≤ consumptionTax ∧
      0 ≤ rate) :
    ∃ result, importTax.expected customsPrice duty
        consumptionTax rate = some result ∧
      customsPrice ≤ result.composedPrice ∧
      duty ≤ result.composedPrice ∧
      consumptionTax ≤ result.composedPrice := by
  refine ⟨_, importTax_formula _ _ _ _ h, ?_, ?_, ?_⟩ <;>
    simp only <;> grind

theorem importTax_zero_rate (customsPrice duty
    consumptionTax : Rat)
    (h : 0 ≤ customsPrice ∧ 0 ≤ duty ∧ 0 ≤ consumptionTax) :
    ∃ result, importTax.expected customsPrice duty
        consumptionTax 0 = some result ∧
      result.taxPayable = 0 ∧
      result.composedPrice =
        customsPrice + duty + consumptionTax := by
  refine ⟨_, importTax_formula _ _ _ _ ⟨h.1, h.2.1, h.2.2,
    (by grind)⟩, by simp, by simp⟩

theorem importTax_negative_none (customsPrice duty
    consumptionTax rate : Rat)
    (h : customsPrice < 0 ∨ duty < 0 ∨ consumptionTax < 0 ∨
      rate < 0) :
    importTax.expected customsPrice duty consumptionTax rate =
      none := by
  simp only [importTax]
  rw [ite_eq_right (by grind)]

theorem importTax_example :
    importTax.expected 100000 10000 0 (13 / 100) =
      some ⟨110000, 14300⟩ := by
  simp [importTax]; grind

/-- 第12条混合税率从高：纳税人发生两项以上应税交易
涉及不同税率、征收率的，应当分别核算适用不同税率、
征收率的销售额；未分别核算的，从高适用税率。两项
税率或者征收率以外部参数给出，从高结果为二者较高者；
已分别核算、本条情形不成立或者任一事实未定的，
不给出单一适用税率；税率为负不产生结果。 -/
@[legal_model] def mixedRate :
    LegalModel (FactStatus → FactStatus → Rat → Rat →
      Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_067", "2026-01-01", 12, "1"⟩,
        "纳税人发生两项以上应税交易涉及不同税率、征收率的，应当分别核算适用不同税率、征收率的销售额；未分别核算的，从高适用税率。"⟩
     methods := [.literal]
     conclusion := "两项以上应税交易涉及不同税率、征收率且未分别核算的，从高适用税率。"
     scopeNote := "只核两项税率或者征收率的从高结果；更多项情形取全体最高者不在本模型内，是否分别核算与各交易适用税率档次由外部核定。"
     externalFacts := ["是否发生两项以上应税交易涉及不同税率、征收率",
       "是否已分别核算适用不同税率、征收率的销售额",
       "两项税率或者征收率（精确有理数）"] },
   fun applicable separatelyAccounted rateA rateB =>
     match applicable, separatelyAccounted with
     | .established, .negated =>
       if 0 ≤ rateA ∧ 0 ≤ rateB then
         some (max rateA rateB)
       else
         none
     | _, _ => none⟩

theorem mixedRate_formula (rateA rateB : Rat)
    (h : 0 ≤ rateA ∧ 0 ≤ rateB) :
    mixedRate.expected .established .negated rateA rateB =
      some (max rateA rateB) := by
  simp [mixedRate, h]

theorem mixedRate_ge_each (rateA rateB : Rat)
    (h : 0 ≤ rateA ∧ 0 ≤ rateB) :
    ∃ rate, mixedRate.expected .established .negated rateA
        rateB = some rate ∧ rateA ≤ rate ∧ rateB ≤ rate ∧
      (rate = rateA ∨ rate = rateB) := by
  refine ⟨max rateA rateB, mixedRate_formula rateA rateB h,
    by grind, by grind, by grind⟩

theorem mixedRate_not_applicable (rateA rateB : Rat) :
    mixedRate.expected .negated .negated rateA rateB = none ∧
      mixedRate.expected .established .established rateA rateB =
        none ∧
      mixedRate.expected .undetermined .negated rateA rateB =
        none ∧
      mixedRate.expected .established .undetermined rateA
        rateB = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem mixedRate_negative_none (rateA rateB : Rat)
    (h : rateA < 0 ∨ rateB < 0) :
    mixedRate.expected .established .negated rateA rateB =
      none := by
  simp only [mixedRate]
  rw [ite_eq_right (by grind)]

theorem mixedRate_example :
    mixedRate.expected .established .negated (6 / 100)
        (13 / 100) = some (13 / 100) ∧
      mixedRate.expected .established .negated (9 / 100)
        (9 / 100) = some (9 / 100) := by
  constructor <;> simp [mixedRate] <;> grind

/-- 第23条第1款起征点：小规模纳税人发生应税交易，
销售额未达到起征点的，免征增值税；达到起征点的，
依照本法规定全额计算缴纳增值税。起征点标准由国务院
规定（第23条第2款），以外部参数给出且须为正；
非小规模纳税人本条不适用，不产生结果（不编码为
不免征）；资格未定、销售额为负或者起征点非正时
亦不产生结果。 -/
@[legal_model] def thresholdExemption :
    LegalModel (FactStatus → Rat → Rat → Option FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_067", "2026-01-01", 23, "1"⟩,
        "小规模纳税人发生应税交易，销售额未达到起征点的，免征增值税；达到起征点的，依照本法规定全额计算缴纳增值税。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_067", "2026-01-01", 23, "2"⟩,
       "前款规定的起征点标准由国务院规定，报全国人民代表大会常务委员会备案。"⟩,
       .relatedProvision, "起征点标准是外部参数。"⟩]
     conclusion := "小规模纳税人销售额未达到起征点的免征增值税，达到起征点的全额计算缴纳。"
     scopeNote := "只核起征点两侧的免征与全额计算分界；起征点标准数值、销售额期间口径由外部给出，全额计算的税额公式见简易计税模型。"
     externalFacts := ["是否为小规模纳税人",
       "销售额（人民币元，精确有理数）",
       "起征点标准（人民币元，精确有理数）"] },
   fun smallScale sales threshold =>
     match smallScale with
     | .established =>
       if 0 ≤ sales ∧ 0 < threshold then
         if sales < threshold then some .established
         else some .negated
       else
         none
     | .negated => none
     | .undetermined => none⟩

theorem thresholdExemption_established_iff (sales threshold : Rat) :
    thresholdExemption.expected .established sales threshold =
        some .established ↔
      0 ≤ sales ∧ sales < threshold := by
  simp only [thresholdExemption]
  split
  · rename_i hv
    split
    · simp; grind
    · simp; grind
  · simp; grind

theorem thresholdExemption_negated_iff (sales threshold : Rat) :
    thresholdExemption.expected .established sales threshold =
        some .negated ↔
      0 < threshold ∧ threshold ≤ sales := by
  simp only [thresholdExemption]
  split
  · rename_i hv
    split
    · simp; grind
    · simp; grind
  · simp; grind

theorem thresholdExemption_not_applicable (sales threshold : Rat) :
    thresholdExemption.expected .negated sales threshold =
        none ∧
      thresholdExemption.expected .undetermined sales threshold =
        none :=
  ⟨rfl, rfl⟩

theorem thresholdExemption_boundary (threshold : Rat)
    (h : 0 < threshold) :
    thresholdExemption.expected .established threshold
        threshold = some .negated ∧
      thresholdExemption.expected .established
        (threshold / 2) threshold = some .established := by
  constructor
  · rw [thresholdExemption_negated_iff]
    exact ⟨h, by grind⟩
  · rw [thresholdExemption_established_iff]
    constructor <;> grind

theorem thresholdExemption_cliff (threshold : Rat)
    (h : 0 < threshold) :
    thresholdExemption.expected .established
        (threshold - threshold / 100) threshold =
        some .established ∧
      simplifiedTax.expected .established threshold =
        some (threshold * (3 / 100)) ∧
      0 < threshold * (3 / 100) := by
  refine ⟨?_, simplifiedTax_formula threshold (by grind),
    by grind⟩
  rw [thresholdExemption_established_iff]
  constructor <;> grind

end CnLaw.Semantics.Economic.ValueAddedTax.SmallScaleAndComputation
