import Init.Omega
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国烟叶税法》第1至8条 · 纳税人、征税对象、计税依据与税率

2018-07-01 施行（第10条），同时废止《中华人民共和国烟叶税暂行条例》。
全国目录按施行日定位 cn_05_050。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S050）。

本专题只核正面规则：纳税人三要件（境内、依照烟草专卖法收购、单位）的
三态门控，烟叶范围两类（烤烟叶、晾晒烟叶），计税依据为收购实际支付的
价款总额，税率百分之二十，应纳税额为价款总额乘以税率，以及向烟叶收购地
主管税务机关申报缴纳的管辖地确定。第9条按月计征与十五日申报缴纳期限
已有既有专题登记（StatutoryPeriods.Fiscal），本专题不重证；第10条施行与
废止仅作版本定位。价款总额的具体构成（收购价款、价外补贴等配套口径）
作为外部核定事实输入，不在本专题内确定。
-/

namespace CnLaw.Semantics.TobaccoLeafTax
open CnLaw CnLaw.Organization

/-- 法定烟叶种类（第2条）。 -/
@[legal_model, legal_non_action] inductive LeafKind where
  | flueCured
  | airSunCured
  deriving DecidableEq

@[legal_model] def leafKinds : LegalModel (List LeafKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_050", "2018-07-01"⟩ 2 "1"
        "本法所称烟叶，是指烤烟叶、晾晒烟叶。"
     methods := [.literal]
     conclusion := "烟叶税征税对象只有烤烟叶、晾晒烟叶两类。"
     scopeNote := "具体收购品级与是否属于该两类的认定由外部事实核定。" },
   [.flueCured, .airSunCured]⟩

@[legal_model] def leafKindsMapping : LegalModel.EnumerationMapping leafKinds where
  entries := [("烤烟叶", [.flueCured]), ("晾晒烟叶", [.airSunCured])]

theorem leafKinds_count : leafKinds.expected.length = 2 := rfl

/-- 纳税人地位三态门控（第1条）：境内、依照烟草专卖法规定收购烟叶、
收购者为单位，三要件以强克莱尼合取组合——任一被否定即非纳税人，
无被否定而有未定则未定，不把未定当作不成立。 -/
@[legal_model] def taxpayerStatus :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_050", "2018-07-01"⟩ 1 "1"
        "在中华人民共和国境内，依照《中华人民共和国烟草专卖法》的规定收购烟叶的单位为烟叶税的纳税人。纳税人应当依照本法规定缴纳烟叶税。"
     methods := [.literal]
     conclusion := "纳税人须同时满足境内、依照烟草专卖法规定收购烟叶、收购者为单位三要件。"
     scopeNote := "三要件的事实认定（收购行为是否合规、主体性质）由外部核定；未定不推定为纳税人或非纳税人。"
     externalFacts := ["收购行为发生地", "收购是否依照烟草专卖法规定", "收购者是否为单位"] },
   fun inChina perMonopolyLaw isUnit =>
     (inChina.and perMonopolyLaw).and isUnit⟩

theorem taxpayer_iff (a b c : FactStatus) :
    taxpayerStatus.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem taxpayer_negated_of_any_negated (a b c : FactStatus)
    (h : a = .negated ∨ b = .negated ∨ c = .negated) :
    taxpayerStatus.expected a b c = .negated := by
  cases a <;> cases b <;> cases c <;> simp_all [taxpayerStatus, FactStatus.and]

theorem taxpayer_undetermined_propagates (a b c : FactStatus)
    (h : (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) ∧
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated) :
    taxpayerStatus.expected a b c = .undetermined := by
  cases a <;> cases b <;> cases c <;> simp_all [taxpayerStatus, FactStatus.and]

/-- 应纳税额分子（第3至5条）：计税依据为收购烟叶实际支付的价款总额，
税率百分之二十，应纳税额为价款总额乘以税率。价款以分计，本函数返回
以百分之一分为单位的精确分子 `priceFen * 20`，实际税额为该值除以 100
分，不作舍入。 -/
@[legal_model] def taxDueNumerator : LegalModel (Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_050", "2018-07-01"⟩ 5 "1"
        "烟叶税的应纳税额按照纳税人收购烟叶实际支付的价款总额乘以税率计算。"
     supporting :=
       [⟨.inEdition ⟨"cn_05_050", "2018-07-01"⟩ 3 "1"
          "烟叶税的计税依据为纳税人收购烟叶实际支付的价款总额。",
         .relatedProvision, "计税依据是实际支付的价款总额。"⟩,
        ⟨.inEdition ⟨"cn_05_050", "2018-07-01"⟩ 4 "1"
          "烟叶税的税率为百分之二十。",
         .relatedProvision, "税率固定为百分之二十，无幅度。"⟩]
     methods := [.literal]
     conclusion := "应纳税额恒为实际支付价款总额的百分之二十，以百分之一分为单位精确计分子。"
     scopeNote := "价款总额构成与申报舍入的配套口径另核；本模型不作舍入。"
     externalFacts := ["收购烟叶实际支付的价款总额（分）"] },
   fun priceFen => priceFen * 20⟩

theorem taxDue_zero : taxDueNumerator.expected 0 = 0 := rfl

theorem taxDue_twenty_percent (p : Nat) :
    taxDueNumerator.expected p * 5 = p * 100 ∧
      taxDueNumerator.expected p = p * 20 := by
  constructor <;> simp [taxDueNumerator] <;> omega

theorem taxDue_mono (p q : Nat) (h : p ≤ q) :
    taxDueNumerator.expected p ≤ taxDueNumerator.expected q := by
  simp only [taxDueNumerator]
  exact Nat.mul_le_mul_right 20 h

theorem taxDue_additive (p q : Nat) :
    taxDueNumerator.expected (p + q) =
      taxDueNumerator.expected p + taxDueNumerator.expected q := by
  simp only [taxDueNumerator]
  omega

/-- 申报缴纳管辖（第6、7条）：烟叶税由税务机关征收管理，纳税人向
烟叶收购地的主管税务机关申报缴纳。收购地标识为空属非法输入返回
`none`；收购地不同则主管机关标识不同。 -/
@[legal_model] def competentAuthority : LegalModel (String → Option String) :=
  ⟨{ source := .inEdition ⟨"cn_05_050", "2018-07-01"⟩ 7 "1"
        "纳税人应当向烟叶收购地的主管税务机关申报缴纳烟叶税。"
     supporting :=
       [⟨.inEdition ⟨"cn_05_050", "2018-07-01"⟩ 6 "1"
          "烟叶税由税务机关依照本法和《中华人民共和国税收征收管理法》的有关规定征收管理。",
         .relatedProvision, "征收管理机关为税务机关，程序适用税收征收管理法。"⟩]
     methods := [.literal]
     conclusion := "申报缴纳的主管税务机关由烟叶收购地确定；收购地未确定时无从确定主管机关。"
     scopeNote := "收购地标识须由调用方规范化填写；跨地区收购的分别申报口径另核。"
     externalFacts := ["烟叶收购地"] },
   fun acquisitionPlace =>
     if acquisitionPlace = "" then none else some acquisitionPlace⟩

theorem competentAuthority_of_place (s : String) (h : s ≠ "") :
    competentAuthority.expected s = some s := by
  simp [competentAuthority, h]

theorem competentAuthority_empty_none :
    competentAuthority.expected "" = none := rfl

theorem competentAuthority_injective (s t : String)
    (hs : s ≠ "") (ht : t ≠ "")
    (h : competentAuthority.expected s = competentAuthority.expected t) :
    s = t := by
  rw [competentAuthority_of_place s hs, competentAuthority_of_place t ht] at h
  exact Option.some.inj h

/-- 纳税义务发生时间（第8条）：收购烟叶的当日。模型以收购日序号为
输入，义务发生日恒等于收购日，且不早于收购日、不晚于收购日。 -/
@[legal_model] def obligationDay : LegalModel (Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_050", "2018-07-01"⟩ 8 "1"
        "烟叶税的纳税义务发生时间为纳税人收购烟叶的当日。"
     methods := [.literal]
     conclusion := "纳税义务在收购烟叶当日发生，无提前或递延。"
     scopeNote := "收购日的认定（交付、付款时点）由外部事实核定；第9条申报期限已有既有专题登记。"
     externalFacts := ["收购烟叶的日期"] },
   fun acquisitionDay => acquisitionDay⟩

theorem obligationDay_eq_acquisition (d : Nat) :
    obligationDay.expected d = d ∧
      ¬ obligationDay.expected d < d ∧ ¬ d < obligationDay.expected d := by
  simp [obligationDay]

/-! ## 回归断言 -/

example : leafKinds.expected = [.flueCured, .airSunCured] := rfl
example : taxpayerStatus.expected .established .established .established
    = .established := rfl
example : taxpayerStatus.expected .established .undetermined .established
    = .undetermined := rfl
example : taxpayerStatus.expected .established .established .negated
    = .negated := rfl
example : taxDueNumerator.expected 10000 = 200000 := rfl
example : taxDueNumerator.expected 1 = 20 := rfl
example : competentAuthority.expected "acquisition-place"
    = some "acquisition-place" := rfl
example : obligationDay.expected 5 = 5 := rfl

end CnLaw.Semantics.TobaccoLeafTax
