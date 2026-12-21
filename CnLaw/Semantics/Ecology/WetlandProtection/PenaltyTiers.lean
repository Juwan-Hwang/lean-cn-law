import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国湿地保护法》第52条至第62条 · 罚则档次与处罚触发

2021年12月24日通过，2022年6月1日起施行（版本键
2022-06-01），全法共65条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Ecology.S020）。

本专题只核十一条：第52条建设项目擅自占用国家
重要湿地的按面积罚款与申请人民法院强制执行
触发；第53条建设项目占用重要湿地未恢复、重建
的限期恢复重建、逾期委托代履行费用承担与按
面积罚款；第54条开（围）垦、擅自填埋自然湿地与
排干自然湿地、永久性截断水源的没收违法所得
与罚款档次；第55条向湿地违法引进或者放生外来
物种依照生物安全法等法律法规处理、处罚的
转致触发；第56条红树林湿地内挖塘的按面积
罚款与补种树木株数区间、投放种植妨碍红树林
生长物种的罚款档次；第57条违反本法开采泥炭的按体积
罚款与泥炭沼泽湿地违法向外排水（防灾减灾
需要排放除外）的罚款档次；
第58条依法负有修复方案义务者未编制修复方案或者未按照修复方案修复
湿地造成破坏的罚款；第59条未按期限或者未按
修复方案修复的委托代履行与因被宣告破产等
丧失修复能力时县级以上人民政府组织修复触发；
第60条拒绝、阻碍监督检查的罚款与情节严重
可以责令停产停业整顿的裁量触发；第61条造成
生态环境损害时国家规定的机关与法律规定的组织
请求修复、赔偿的触发；第62条治安管理处罚与
刑事责任触发。

既有登记第14、34、40、42、43条不重证；第63条
用语含义、第64条地方具体办法与第65条施行日期
不在本专题内，不另写本地日期比较。

金额与计量约定：罚款区间以整数分计，档次含
本数。按面积罚款的面积以百分之一平方米为
整数单位入参、按体积罚款的体积以百分之一
立方米为整数单位入参：本专题各档每平方米
或者每立方米费率折算到百分之一单位后恰为
整数分（如每平方米一千元即每百分之一平方米
一千分），故区间端点恒为整数分，不产生不足
一分的金额；面积、体积为零或者负数时区间
无结果，不编码为零罚款。补种株数区间以株计，
毁坏株数无法确定时以按相同区域同类树种生长
密度计算出的株数为外部事实入参。责令停止
违法行为、限期拆除、修复湿地、采取补救措施、
限期清理、责令改正不在本专题结论内；没收
违法所得、强制执行、代履行、转致处理处罚、
停产停业整顿、请求修复赔偿、治安管理处罚与
刑事责任只核触发。并列行为、并列主体逐项独立
入参，各行为的违法性与合法例外（擅自填埋、
引进的评估批准、开采的违法范围、防灾减灾
需要排放、修复方案义务适用）逐项拆分入参，
合法行为不触发处罚、例外未明保留未定；附加事实未定时，可能影响的区间或者触发
保留无结果或者未定，且不污染不依赖该事实的
区间或者触发。
-/

namespace CnLaw.Semantics.Ecology.WetlandProtection.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 补种株数区间：下限与上限，均以株计，含本数。 -/
@[legal_model] structure CountRange where
  floor : Nat
  ceiling : Nat
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项罚款区间与一项触发结论。 -/
@[legal_model] structure TwoFineTriggerResult where
  generalFine : Option FineRange
  nationalFine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与补种株数区间。 -/
@[legal_model] structure FineCountResult where
  fine : Option FineRange
  replant : Option CountRange
  deriving DecidableEq, Repr

/-- 一项触发结论。 -/
@[legal_model] structure TriggerResult where
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论。 -/
@[legal_model] structure TwoTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "按百分之一单位计量的面积或者体积罚款区间，计量为零或者负数时无结果"]
def perUnitFine (floorPerUnit ceilingPerUnit quantity : Int) :
    Option FineRange :=
  if 0 < quantity then
    some ⟨quantity * floorPerUnit, quantity * ceilingPerUnit⟩
  else none

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取否定条件，供并列行为否定刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article52 :
    LegalModel (FactStatus → Int → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 52 "1"
        "违反本法规定，建设项目擅自占用国家重要湿地的，由县级以上人民政府林业草原等有关主管部门按照职责分工责令停止违法行为，限期拆除在非法占用的湿地上新建的建筑物、构筑物和其他设施，修复湿地或者采取其他补救措施，按照违法占用湿地的面积，处每平方米一千元以上一万元以下罚款；"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 52 "1"
        "违法行为人不停止建设或者逾期不拆除的，由作出行政处罚决定的部门依法申请人民法院强制执行。",
       .relatedProvision, "同一条第二句的申请人民法院强制执行，与第一句按面积罚款并列核验。"⟩]
     methods := [.literal]
     conclusion := "建设项目擅自占用国家重要湿地的，按照违法占用湿地的面积处每平方米一千元以上一万元以下罚款；违法行为人不停止建设或者逾期不拆除的，触发由作出行政处罚决定的部门依法申请人民法院强制执行。"
     scopeNote := "只核第52条按面积罚款区间与申请人民法院强制执行触发；面积以百分之一平方米为整数单位，责令停止违法行为、限期拆除、修复湿地或者采取其他补救措施不在本结论内，不停止建设与逾期不拆除逐项独立入参。"
     externalFacts := ["建设项目是否擅自占用国家重要湿地",
       "违法占用湿地的面积（百分之一平方米）",
       "违法行为人是否不停止建设",
       "违法行为人是否逾期不拆除"] },
   fun occupy area notStop overdue =>
     ⟨match occupy with
      | .established => perUnitFine 1000 10000 area
      | _ => none,
      occupy.and (notStop.or overdue)⟩⟩

theorem article52_established :
    (article52.expected .established 250 .negated .negated).fine =
        some ⟨250000, 2500000⟩ ∧
      (article52.expected .established 250 .established
        .negated).trigger = .established ∧
      (article52.expected .established 250 .negated
        .established).trigger = .established := by
  decide
theorem article52_gates :
    (article52.expected .negated 250 .established
        .established).fine = none ∧
      (article52.expected .undetermined 250 .established
        .negated).fine = none ∧
      (article52.expected .undetermined 250 .established
        .negated).trigger = .undetermined ∧
      (article52.expected .established 0 .negated .negated).fine =
        none ∧
      (article52.expected .established (-100) .negated
        .negated).fine = none ∧
      (article52.expected .established 250 .undetermined
        .negated).fine = some ⟨250000, 2500000⟩ ∧
      (article52.expected .established 250 .undetermined
        .negated).trigger = .undetermined ∧
      (article52.expected .established 1 .undetermined
        .negated).fine = some ⟨1000, 10000⟩ ∧
      (article52.expected .established 1 .undetermined
        .negated).trigger = .undetermined := by
  decide
theorem article52_fine_characterization (occupy : FactStatus)
    (area : Int) (notStop overdue : FactStatus) (range : FineRange) :
    (article52.expected occupy area notStop overdue).fine =
        some range ↔
      occupy = .established ∧ 0 < area ∧
        range = ⟨area * 1000, area * 10000⟩ := by
  cases occupy <;> simp only [article52]
  · simp [perUnitFine]
    by_cases h : 0 < area <;> simp [h, eq_comm]
  · simp
  · simp
theorem article52_trigger_iff (occupy : FactStatus) (area : Int)
    (notStop overdue : FactStatus) :
    (article52.expected occupy area notStop overdue).trigger =
        .established ↔
      occupy = .established ∧
        (notStop = .established ∨ overdue = .established) := by
  change (occupy.and (notStop.or overdue)) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff]
theorem article52_trigger_negated_iff (occupy : FactStatus)
    (area : Int) (notStop overdue : FactStatus) :
    (article52.expected occupy area notStop overdue).trigger =
        .negated ↔
      occupy = .negated ∨
        (notStop = .negated ∧ overdue = .negated) := by
  cases occupy <;> cases notStop <;> cases overdue <;>
    simp [article52, FactStatus.and, FactStatus.or]
theorem article52_trigger_undetermined_iff (occupy : FactStatus)
    (area : Int) (notStop overdue : FactStatus) :
    (article52.expected occupy area notStop overdue).trigger =
        .undetermined ↔
      (occupy = .undetermined ∧
          ¬ (notStop = .negated ∧ overdue = .negated)) ∨
        (occupy = .established ∧
          ((notStop = .undetermined ∧ overdue ≠ .established) ∨
            (overdue = .undetermined ∧
              notStop ≠ .established))) := by
  cases occupy <;> cases notStop <;> cases overdue <;>
    simp [article52, FactStatus.and, FactStatus.or]

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → Int →
      FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 53 "1"
        "建设项目占用重要湿地，未依照本法规定恢复、重建湿地的，由县级以上人民政府林业草原主管部门责令限期恢复、重建湿地；逾期未改正的，由县级以上人民政府林业草原主管部门委托他人代为履行，所需费用由违法行为人承担，按照占用湿地的面积，处每平方米五百元以上二千元以下罚款。"
     methods := [.literal]
     conclusion := "建设项目占用重要湿地，未依照本法规定恢复、重建湿地的，触发责令限期恢复、重建湿地；逾期未改正的，触发委托他人代为履行且所需费用由违法行为人承担，并按照占用湿地的面积处每平方米五百元以上二千元以下罚款。"
     scopeNote := "只核第53条限期恢复重建触发、逾期委托代履行费用承担触发与按面积罚款区间；罚款按原文句式结构置于逾期未改正分句内建模，是否以逾期为罚款前提待法学复核，面积以百分之一平方米为整数单位。"
     externalFacts := ["建设项目是否占用重要湿地且未依照本法规定恢复、重建湿地",
       "是否逾期未改正",
       "占用湿地的面积（百分之一平方米）"] },
   fun occupy overdue area =>
     ⟨match occupy.and overdue with
      | .established => perUnitFine 500 2000 area
      | _ => none, occupy, occupy.and overdue⟩⟩

theorem article53_established :
    (article53.expected .established .established 400).fine =
        some ⟨200000, 800000⟩ ∧
      (article53.expected .established .negated 400).firstTrigger =
        .established ∧
      (article53.expected .established .established
        400).secondTrigger = .established := by
  decide
theorem article53_gates :
    (article53.expected .established .negated 400).fine = none ∧
      (article53.expected .established .undetermined 400).fine =
        none ∧
      (article53.expected .established .undetermined
        400).firstTrigger = .established ∧
      (article53.expected .established .undetermined
        400).secondTrigger = .undetermined ∧
      (article53.expected .negated .established 400).fine = none ∧
      (article53.expected .established .established 0).fine =
        none ∧
      (article53.expected .established .established (-1)).fine =
        none := by
  decide
theorem article53_fine_characterization (occupy overdue : FactStatus)
    (area : Int) (range : FineRange) :
    (article53.expected occupy overdue area).fine = some range ↔
      occupy = .established ∧ overdue = .established ∧ 0 < area ∧
        range = ⟨area * 500, area * 2000⟩ := by
  cases occupy <;> cases overdue <;>
    simp only [article53, FactStatus.and]
  · simp [perUnitFine]
    by_cases h : 0 < area <;> simp [h, eq_comm]
  all_goals simp
theorem article53_triggers_iff (occupy overdue : FactStatus)
    (area : Int) :
    ((article53.expected occupy overdue area).firstTrigger =
        .established ↔ occupy = .established) ∧
    ((article53.expected occupy overdue area).secondTrigger =
        .established ↔
      occupy = .established ∧ overdue = .established) := by
  change (occupy = .established ↔ occupy = .established) ∧
    ((occupy.and overdue) = .established ↔ _)
  rw [factStatus_and_established_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩
theorem article53_first_trigger_negated_iff
    (occupy overdue : FactStatus) (area : Int) :
    (article53.expected occupy overdue area).firstTrigger =
        .negated ↔ occupy = .negated := by
  cases occupy <;> simp [article53]
theorem article53_first_trigger_undetermined_iff
    (occupy overdue : FactStatus) (area : Int) :
    (article53.expected occupy overdue area).firstTrigger =
        .undetermined ↔ occupy = .undetermined := by
  cases occupy <;> simp [article53]
theorem article53_second_trigger_negated_iff
    (occupy overdue : FactStatus) (area : Int) :
    (article53.expected occupy overdue area).secondTrigger =
        .negated ↔
      occupy = .negated ∨ overdue = .negated := by
  cases occupy <;> cases overdue <;>
    simp [article53, FactStatus.and]
theorem article53_second_trigger_undetermined_iff
    (occupy overdue : FactStatus) (area : Int) :
    (article53.expected occupy overdue area).secondTrigger =
        .undetermined ↔
      (occupy = .undetermined ∧ overdue ≠ .negated) ∨
        (occupy ≠ .negated ∧ overdue = .undetermined) := by
  cases occupy <;> cases overdue <;>
    simp [article53, FactStatus.and]

@[legal_model] def article54Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Int → TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 54 "1"
        "违反本法规定，开（围）垦、填埋自然湿地的，由县级以上人民政府林业草原等有关主管部门按照职责分工责令停止违法行为，限期修复湿地或者采取其他补救措施，没收违法所得，并按照破坏湿地面积，处每平方米五百元以上五千元以下罚款；破坏国家重要湿地的，并按照破坏湿地面积，处每平方米一千元以上一万元以下罚款。"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 28 "1"
        "擅自填埋自然湿地",
       .relatedProvision, "第28条第1项禁止行为对填埋限定擅自，经依法批准的填埋不属本款违法填埋。"⟩,
      ⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 32 "2"
        "经依法批准的项目，应当同步实施生态保护修复，减轻对滨海湿地生态功能的不利影响。",
       .relatedProvision, "第32条承认经依法批准的围填项目，获准且合规的填埋不触发本款没收与罚款。"⟩]
     methods := [.literal]
     conclusion := "开（围）垦或者擅自填埋自然湿地的，触发没收违法所得，并按照破坏湿地面积处每平方米五百元以上五千元以下罚款；破坏国家重要湿地的，另按破坏湿地面积处每平方米一千元以上一万元以下罚款，两档分别呈现、不合并计算。经依法批准且合规的填埋不触发本款没收与罚款。"
     scopeNote := "只核第54条第1款没收违法所得触发与一般档、国家重要湿地档两项按面积罚款区间；开（围）垦与填埋逐项独立入参，填埋另须擅自（第28条第1项），经依法批准的围填项目（第32条）不触发，擅自与否未明时仅填埋一路保留未定、开（围）垦独立成立仍触发；破坏国家重要湿地为附加事实且未定不污染一般档，国家重要档替代还是并处待法学复核，面积以百分之一平方米为整数单位，责令停止违法行为、限期修复或者采取其他补救措施不在本结论内。"
     externalFacts := ["是否开（围）垦自然湿地",
       "是否填埋自然湿地",
       "填埋是否擅自（未经依法批准）",
       "是否破坏国家重要湿地",
       "破坏湿地面积（百分之一平方米）"] },
   fun reclaim fill fillUnauthorized national area =>
     let conduct := reclaim.or (fill.and fillUnauthorized)
     ⟨match conduct with
      | .established => perUnitFine 500 5000 area
      | _ => none,
      match conduct.and national with
      | .established => perUnitFine 1000 10000 area
      | _ => none, conduct⟩⟩

theorem article54_paragraph1_established :
    (article54Paragraph1.expected .established .negated .negated
        .negated 100).generalFine = some ⟨50000, 500000⟩ ∧
      (article54Paragraph1.expected .negated .established
        .established .established 100).nationalFine =
        some ⟨100000, 1000000⟩ ∧
      (article54Paragraph1.expected .negated .established
        .established .negated 100).trigger = .established := by
  decide
theorem article54_paragraph1_gates :
    (article54Paragraph1.expected .negated .negated .established
        .established 100).generalFine = none ∧
      (article54Paragraph1.expected .established .negated .negated
        .undetermined 100).generalFine = some ⟨50000, 500000⟩ ∧
      (article54Paragraph1.expected .established .negated .negated
        .undetermined 100).nationalFine = none ∧
      (article54Paragraph1.expected .established .negated .negated
        .negated 100).nationalFine = none ∧
      (article54Paragraph1.expected .undetermined .negated
        .established .established 100).generalFine = none ∧
      (article54Paragraph1.expected .established .negated .negated
        .established 0).generalFine = none ∧
      (article54Paragraph1.expected .established .negated .negated
        .established (-100)).nationalFine = none ∧
      (article54Paragraph1.expected .negated .established .negated
        .negated 100).generalFine = none ∧
      (article54Paragraph1.expected .negated .established .negated
        .established 100).nationalFine = none ∧
      (article54Paragraph1.expected .negated .established .negated
        .negated 100).trigger = .negated ∧
      (article54Paragraph1.expected .negated .established
        .undetermined .negated 100).generalFine = none ∧
      (article54Paragraph1.expected .negated .established
        .undetermined .negated 100).trigger = .undetermined ∧
      (article54Paragraph1.expected .established .established
        .negated .negated 100).generalFine =
        some ⟨50000, 500000⟩ := by
  decide
theorem article54_paragraph1_general_fine_characterization
    (reclaim fill fillUnauthorized national : FactStatus) (area : Int)
    (range : FineRange) :
    (article54Paragraph1.expected reclaim fill fillUnauthorized
        national area).generalFine = some range ↔
      (reclaim = .established ∨
          (fill = .established ∧
            fillUnauthorized = .established)) ∧
        0 < area ∧ range = ⟨area * 500, area * 5000⟩ := by
  cases reclaim <;> cases fill <;> cases fillUnauthorized <;>
    simp only [article54Paragraph1, FactStatus.or, FactStatus.and]
  all_goals
    first
      | (simp [perUnitFine]
         by_cases h : 0 < area <;> simp [h, eq_comm])
      | simp
theorem article54_paragraph1_national_fine_characterization
    (reclaim fill fillUnauthorized national : FactStatus) (area : Int)
    (range : FineRange) :
    (article54Paragraph1.expected reclaim fill fillUnauthorized
        national area).nationalFine = some range ↔
      (reclaim = .established ∨
          (fill = .established ∧
            fillUnauthorized = .established)) ∧
        national = .established ∧ 0 < area ∧
        range = ⟨area * 1000, area * 10000⟩ := by
  cases reclaim <;> cases fill <;> cases fillUnauthorized <;>
    cases national <;>
    simp only [article54Paragraph1, FactStatus.or, FactStatus.and]
  all_goals
    first
      | (simp [perUnitFine]
         by_cases h : 0 < area <;> simp [h, eq_comm])
      | simp
theorem article54_paragraph1_trigger_iff
    (reclaim fill fillUnauthorized national : FactStatus)
    (area : Int) :
    (article54Paragraph1.expected reclaim fill fillUnauthorized
        national area).trigger = .established ↔
      reclaim = .established ∨
        (fill = .established ∧
          fillUnauthorized = .established) := by
  change (reclaim.or (fill.and fillUnauthorized)) =
      .established ↔ _
  rw [factStatus_or_established_iff,
    factStatus_and_established_iff]
theorem article54_paragraph1_trigger_negated_iff
    (reclaim fill fillUnauthorized national : FactStatus)
    (area : Int) :
    (article54Paragraph1.expected reclaim fill fillUnauthorized
        national area).trigger = .negated ↔
      reclaim = .negated ∧
        (fill = .negated ∨ fillUnauthorized = .negated) := by
  cases reclaim <;> cases fill <;> cases fillUnauthorized <;>
    simp [article54Paragraph1, FactStatus.or, FactStatus.and]
theorem article54_paragraph1_trigger_undetermined_iff
    (reclaim fill fillUnauthorized national : FactStatus)
    (area : Int) :
    (article54Paragraph1.expected reclaim fill fillUnauthorized
        national area).trigger = .undetermined ↔
      ¬ (reclaim = .established ∨
          (fill = .established ∧
            fillUnauthorized = .established)) ∧
        ¬ (reclaim = .negated ∧
          (fill = .negated ∨ fillUnauthorized = .negated)) := by
  cases reclaim <;> cases fill <;> cases fillUnauthorized <;>
    simp [article54Paragraph1, FactStatus.or, FactStatus.and]

@[legal_model] def article54Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 54 "2"
        "违反本法规定，排干自然湿地或者永久性截断自然湿地水源的，由县级以上人民政府林业草原主管部门责令停止违法行为，限期修复湿地或者采取其他补救措施，没收违法所得，并处五万元以上五十万元以下罚款；造成严重后果的，并处五十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "排干自然湿地或者永久性截断自然湿地水源的，触发没收违法所得，并处五万元以上五十万元以下罚款；造成严重后果的，处五十万元以上一百万元以下罚款，两档在五十万元相接。"
     scopeNote := "只核第54条第2款没收违法所得触发与罚款档次；排干与永久性截断水源逐项独立入参，造成严重后果未定时罚款区间无结果且不污染没收触发，责令停止违法行为、限期修复或者采取其他补救措施不在本结论内。"
     externalFacts := ["是否排干自然湿地",
       "是否永久性截断自然湿地水源",
       "是否造成严重后果"] },
   fun drain cut serious =>
     let conduct := drain.or cut
     ⟨match conduct, serious with
      | .established, .negated => some ⟨5000000, 50000000⟩
      | .established, .established => some ⟨50000000, 100000000⟩
      | _, _ => none, conduct⟩⟩

theorem article54_paragraph2_established :
    (article54Paragraph2.expected .established .negated
        .negated).fine = some ⟨5000000, 50000000⟩ ∧
      (article54Paragraph2.expected .negated .established
        .established).fine = some ⟨50000000, 100000000⟩ ∧
      (article54Paragraph2.expected .established .negated
        .undetermined).trigger = .established := by
  decide
theorem article54_paragraph2_gates :
    (article54Paragraph2.expected .established .negated
        .undetermined).fine = none ∧
      (article54Paragraph2.expected .negated .negated
        .established).fine = none ∧
      (article54Paragraph2.expected .undetermined .negated
        .negated).fine = none ∧
      (article54Paragraph2.expected .undetermined .negated
        .negated).trigger = .undetermined := by
  decide
theorem article54_paragraph2_fine_characterization
    (drain cut serious : FactStatus) (range : FineRange) :
    (article54Paragraph2.expected drain cut serious).fine =
        some range ↔
      ((drain = .established ∨ cut = .established) ∧
          serious = .negated ∧ range = ⟨5000000, 50000000⟩) ∨
        ((drain = .established ∨ cut = .established) ∧
          serious = .established ∧
          range = ⟨50000000, 100000000⟩) := by
  cases drain <;> cases cut <;> cases serious <;>
    simp [article54Paragraph2, FactStatus.or, eq_comm]
theorem article54_paragraph2_trigger_iff
    (drain cut serious : FactStatus) :
    (article54Paragraph2.expected drain cut serious).trigger =
        .established ↔
      drain = .established ∨ cut = .established := by
  change (drain.or cut) = .established ↔ _
  rw [factStatus_or_established_iff]
theorem article54_paragraph2_trigger_negated_iff
    (drain cut serious : FactStatus) :
    (article54Paragraph2.expected drain cut serious).trigger =
        .negated ↔
      drain = .negated ∧ cut = .negated := by
  cases drain <;> cases cut <;>
    simp [article54Paragraph2, FactStatus.or]
theorem article54_paragraph2_trigger_undetermined_iff
    (drain cut serious : FactStatus) :
    (article54Paragraph2.expected drain cut serious).trigger =
        .undetermined ↔
      (drain = .undetermined ∧ cut ≠ .established) ∨
        (drain ≠ .established ∧ cut = .undetermined) := by
  cases drain <;> cases cut <;>
    simp [article54Paragraph2, FactStatus.or]

@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 55 "1"
        "违反本法规定，向湿地引进或者放生外来物种的，依照《中华人民共和国生物安全法》等有关法律法规的规定处理、处罚。"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 30 "4"
        "禁止向湿地引进和放生外来物种，确需引进的应当进行科学评估，并依法取得批准。",
       .relatedProvision, "第30条第4款确需引进经科学评估并依法取得批准者不属违法引进，单凭引进不触发转致；放生无此例外。"⟩]
     methods := [.literal]
     conclusion := "违反本法规定向湿地引进外来物种（确需引进未经科学评估、未依法取得批准或者未依批准实施），或者向湿地放生外来物种的，触发依照生物安全法等有关法律法规的规定处理、处罚。确需引进经科学评估、依法获批并依批准实施的，单凭引进不触发转致。"
     scopeNote := "只核第55条转致处理、处罚触发；引进与放生逐项独立入参，引进另须违反本法（第30条第4款评估批准例外），违法性未明时仅引进一路保留未定、放生独立成立仍触发，转致的生物安全法等法律法规的具体处理、处罚不在本结论内。"
     externalFacts := ["是否向湿地引进外来物种",
       "引进是否违反本法规定（未经科学评估、未依法取得批准或者未依批准实施）",
       "是否向湿地放生外来物种"] },
   fun introduce introduceUnlawful release =>
     ⟨(introduce.and introduceUnlawful).or release⟩⟩

theorem article55_established :
    (article55.expected .established .established
        .negated).trigger = .established ∧
      (article55.expected .negated .negated .established).trigger =
        .established := by
  decide
theorem article55_gates :
    (article55.expected .negated .negated .negated).trigger =
        .negated ∧
      (article55.expected .undetermined .established
        .negated).trigger = .undetermined ∧
      (article55.expected .established .established
        .undetermined).trigger = .established ∧
      (article55.expected .established .negated .negated).trigger =
        .negated ∧
      (article55.expected .established .undetermined
        .negated).trigger = .undetermined ∧
      (article55.expected .established .negated
        .established).trigger = .established := by
  decide
theorem article55_trigger_iff
    (introduce introduceUnlawful release : FactStatus) :
    (article55.expected introduce introduceUnlawful release).trigger =
        .established ↔
      (introduce = .established ∧
          introduceUnlawful = .established) ∨
        release = .established := by
  change ((introduce.and introduceUnlawful).or release) =
      .established ↔ _
  rw [factStatus_or_established_iff,
    factStatus_and_established_iff]
theorem article55_trigger_negated_iff
    (introduce introduceUnlawful release : FactStatus) :
    (article55.expected introduce introduceUnlawful release).trigger =
        .negated ↔
      (introduce = .negated ∨ introduceUnlawful = .negated) ∧
        release = .negated := by
  cases introduce <;> cases introduceUnlawful <;> cases release <;>
    simp [article55, FactStatus.and, FactStatus.or]
theorem article55_trigger_undetermined_iff
    (introduce introduceUnlawful release : FactStatus) :
    (article55.expected introduce introduceUnlawful release).trigger =
        .undetermined ↔
      ¬ ((introduce = .established ∧
            introduceUnlawful = .established) ∨
          release = .established) ∧
        ¬ ((introduce = .negated ∨
            introduceUnlawful = .negated) ∧
          release = .negated) := by
  cases introduce <;> cases introduceUnlawful <;> cases release <;>
    simp [article55, FactStatus.and, FactStatus.or]

@[legal_model] def article56Paragraph1 :
    LegalModel (FactStatus → Int → FactStatus → FactStatus → Nat →
      Nat → FineCountResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 56 "1"
        "违反本法规定，在红树林湿地内挖塘的，由县级以上人民政府林业草原等有关主管部门按照职责分工责令停止违法行为，限期修复湿地或者采取其他补救措施，按照破坏湿地面积，处每平方米一千元以上一万元以下罚款；对树木造成毁坏的，责令限期补种成活毁坏株数一倍以上三倍以下的树木，无法确定毁坏株数的，按照相同区域同类树种生长密度计算株数。"
     methods := [.literal]
     conclusion := "在红树林湿地内挖塘的，按照破坏湿地面积处每平方米一千元以上一万元以下罚款；对树木造成毁坏的，补种成活毁坏株数一倍以上三倍以下的树木，无法确定毁坏株数的按相同区域同类树种生长密度计算出的株数同样取一倍以上三倍以下。"
     scopeNote := "只核第56条第1款按面积罚款区间与补种株数区间；面积以百分之一平方米为整数单位，毁坏株数能否确定与按相同区域同类树种生长密度计算出的株数分别入参，株数为零时补种区间无结果，责令停止违法行为、限期修复或者采取其他补救措施不在本结论内。"
     externalFacts := ["是否在红树林湿地内挖塘",
       "破坏湿地面积（百分之一平方米）",
       "是否对树木造成毁坏",
       "毁坏株数是否能够确定",
       "毁坏株数（株）",
       "无法确定毁坏株数时按照相同区域同类树种生长密度计算出的株数（株）"] },
   fun dig area treeDamage countKnown destroyed densityCount =>
     ⟨match dig with
      | .established => perUnitFine 1000 10000 area
      | _ => none,
      match dig, treeDamage, countKnown with
      | .established, .established, .established =>
          if 0 < destroyed then some ⟨destroyed, 3 * destroyed⟩
          else none
      | .established, .established, .negated =>
          if 0 < densityCount then
            some ⟨densityCount, 3 * densityCount⟩
          else none
      | _, _, _ => none⟩⟩

theorem article56_paragraph1_established :
    (article56Paragraph1.expected .established 100 .negated
        .undetermined 0 0).fine = some ⟨100000, 1000000⟩ ∧
      (article56Paragraph1.expected .established 100 .established
        .established 10 0).replant = some ⟨10, 30⟩ ∧
      (article56Paragraph1.expected .established 100 .established
        .negated 0 7).replant = some ⟨7, 21⟩ := by
  decide
theorem article56_paragraph1_gates :
    (article56Paragraph1.expected .negated 100 .established
        .established 10 0).fine = none ∧
      (article56Paragraph1.expected .established 0 .established
        .established 10 0).fine = none ∧
      (article56Paragraph1.expected .established 100 .undetermined
        .established 10 0).fine = some ⟨100000, 1000000⟩ ∧
      (article56Paragraph1.expected .established 100 .undetermined
        .established 10 0).replant = none ∧
      (article56Paragraph1.expected .established 100 .established
        .undetermined 10 7).replant = none ∧
      (article56Paragraph1.expected .established 100 .established
        .established 0 7).replant = none ∧
      (article56Paragraph1.expected .established 100 .established
        .negated 10 0).replant = none := by
  decide
theorem article56_paragraph1_fine_characterization
    (dig : FactStatus) (area : Int) (treeDamage countKnown : FactStatus)
    (destroyed densityCount : Nat) (range : FineRange) :
    (article56Paragraph1.expected dig area treeDamage countKnown
        destroyed densityCount).fine = some range ↔
      dig = .established ∧ 0 < area ∧
        range = ⟨area * 1000, area * 10000⟩ := by
  cases dig <;> simp only [article56Paragraph1 ]
  · simp [perUnitFine]
    by_cases h : 0 < area <;> simp [h, eq_comm]
  · simp
  · simp
theorem article56_paragraph1_replant_characterization
    (dig : FactStatus) (area : Int) (treeDamage countKnown : FactStatus)
    (destroyed densityCount : Nat) (range : CountRange) :
    (article56Paragraph1.expected dig area treeDamage countKnown
        destroyed densityCount).replant = some range ↔
      (dig = .established ∧ treeDamage = .established ∧
          countKnown = .established ∧ 0 < destroyed ∧
          range = ⟨destroyed, 3 * destroyed⟩) ∨
        (dig = .established ∧ treeDamage = .established ∧
          countKnown = .negated ∧ 0 < densityCount ∧
          range = ⟨densityCount, 3 * densityCount⟩) := by
  cases dig <;> cases treeDamage <;> cases countKnown <;>
    simp only [article56Paragraph1 ]
  all_goals
    first
      | (by_cases h : 0 < destroyed <;> simp [h, eq_comm])
      | (by_cases h : 0 < densityCount <;> simp [h, eq_comm])
      | simp

@[legal_model] def article56Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 56 "2"
        "违反本法规定，在红树林湿地内投放、种植妨碍红树林生长物种的，由县级以上人民政府林业草原主管部门责令停止违法行为，限期清理，处二万元以上十万元以下罚款；造成严重后果的，处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "在红树林湿地内投放或者种植妨碍红树林生长物种的，处二万元以上十万元以下罚款；造成严重后果的，处十万元以上一百万元以下罚款，两档在十万元相接。"
     scopeNote := "只核第56条第2款罚款档次与行为触发；投放与种植逐项独立入参且物种限定妨碍红树林生长，造成严重后果未定时罚款区间无结果，责令停止违法行为、限期清理不在本结论内。"
     externalFacts := ["是否在红树林湿地内投放妨碍红树林生长物种",
       "是否在红树林湿地内种植妨碍红树林生长物种",
       "是否造成严重后果"] },
   fun release plant serious =>
     let conduct := release.or plant
     ⟨match conduct, serious with
      | .established, .negated => some ⟨2000000, 10000000⟩
      | .established, .established => some ⟨10000000, 100000000⟩
      | _, _ => none, conduct⟩⟩

theorem article56_paragraph2_established :
    (article56Paragraph2.expected .established .negated
        .negated).fine = some ⟨2000000, 10000000⟩ ∧
      (article56Paragraph2.expected .negated .established
        .established).fine = some ⟨10000000, 100000000⟩ := by
  decide
theorem article56_paragraph2_gates :
    (article56Paragraph2.expected .established .negated
        .undetermined).fine = none ∧
      (article56Paragraph2.expected .established .negated
        .undetermined).trigger = .established ∧
      (article56Paragraph2.expected .negated .negated
        .established).fine = none ∧
      (article56Paragraph2.expected .undetermined .negated
        .negated).fine = none := by
  decide
theorem article56_paragraph2_fine_characterization
    (release plant serious : FactStatus) (range : FineRange) :
    (article56Paragraph2.expected release plant serious).fine =
        some range ↔
      ((release = .established ∨ plant = .established) ∧
          serious = .negated ∧ range = ⟨2000000, 10000000⟩) ∨
        ((release = .established ∨ plant = .established) ∧
          serious = .established ∧
          range = ⟨10000000, 100000000⟩) := by
  cases release <;> cases plant <;> cases serious <;>
    simp [article56Paragraph2, FactStatus.or, eq_comm]
theorem article56_paragraph2_trigger_iff
    (release plant serious : FactStatus) :
    (article56Paragraph2.expected release plant serious).trigger =
        .established ↔
      release = .established ∨ plant = .established := by
  change (release.or plant) = .established ↔ _
  rw [factStatus_or_established_iff]
theorem article56_paragraph2_trigger_negated_iff
    (release plant serious : FactStatus) :
    (article56Paragraph2.expected release plant serious).trigger =
        .negated ↔
      release = .negated ∧ plant = .negated := by
  cases release <;> cases plant <;>
    simp [article56Paragraph2, FactStatus.or]
theorem article56_paragraph2_trigger_undetermined_iff
    (release plant serious : FactStatus) :
    (article56Paragraph2.expected release plant serious).trigger =
        .undetermined ↔
      (release = .undetermined ∧ plant ≠ .established) ∨
        (release ≠ .established ∧ plant = .undetermined) := by
  cases release <;> cases plant <;>
    simp [article56Paragraph2, FactStatus.or]

@[legal_model] def article57Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 57 "1"
        "违反本法规定开采泥炭的，由县级以上人民政府林业草原等有关主管部门按照职责分工责令停止违法行为，限期修复湿地或者采取其他补救措施，没收违法所得，并按照采挖泥炭体积，处每立方米二千元以上一万元以下罚款。"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 35 "3"
        "禁止在泥炭沼泽湿地开采泥炭或者擅自开采地下水；",
       .relatedProvision, "第35条第3款禁止在泥炭沼泽湿地开采泥炭，本法禁采范围外且无其他违法依据的开采不触发本款没收与罚款。"⟩]
     methods := [.literal]
     conclusion := "违反本法规定开采泥炭的，触发没收违法所得，并按照采挖泥炭体积处每立方米二千元以上一万元以下罚款。本法禁采范围外且无其他违法依据的开采不触发本款没收与罚款。"
     scopeNote := "只核第57条第1款没收违法所得触发与按体积罚款区间；开采另须违反本法（第35条第3款泥炭沼泽湿地禁采等），违法范围未明时没收保留未定且罚款无结果，体积以百分之一立方米为整数单位，责令停止违法行为、限期修复或者采取其他补救措施不在本结论内。"
     externalFacts := ["是否开采泥炭",
       "开采是否违反本法规定（如在泥炭沼泽湿地开采）",
       "采挖泥炭体积（百分之一立方米）"] },
   fun mining miningUnlawful volume =>
     let conduct := mining.and miningUnlawful
     ⟨match conduct with
      | .established => perUnitFine 2000 10000 volume
      | _ => none, conduct⟩⟩

theorem article57_paragraph1_established :
    (article57Paragraph1.expected .established .established
        50).fine = some ⟨100000, 500000⟩ ∧
      (article57Paragraph1.expected .established .established
        50).trigger = .established := by
  decide
theorem article57_paragraph1_gates :
    (article57Paragraph1.expected .negated .established 50).fine =
        none ∧
      (article57Paragraph1.expected .undetermined .established
        50).fine = none ∧
      (article57Paragraph1.expected .undetermined .established
        50).trigger = .undetermined ∧
      (article57Paragraph1.expected .established .established
        0).fine = none ∧
      (article57Paragraph1.expected .established .established
        (-50)).fine = none ∧
      (article57Paragraph1.expected .established .negated 50).fine =
        none ∧
      (article57Paragraph1.expected .established .negated
        50).trigger = .negated ∧
      (article57Paragraph1.expected .established .undetermined
        50).fine = none ∧
      (article57Paragraph1.expected .established .undetermined
        50).trigger = .undetermined := by
  decide
theorem article57_paragraph1_fine_characterization
    (mining miningUnlawful : FactStatus) (volume : Int)
    (range : FineRange) :
    (article57Paragraph1.expected mining miningUnlawful
        volume).fine = some range ↔
      mining = .established ∧ miningUnlawful = .established ∧
        0 < volume ∧ range = ⟨volume * 2000, volume * 10000⟩ := by
  cases mining <;> cases miningUnlawful <;>
    simp only [article57Paragraph1, FactStatus.and]
  all_goals
    first
      | (simp [perUnitFine]
         by_cases h : 0 < volume <;> simp [h, eq_comm])
      | simp
theorem article57_paragraph1_trigger_iff
    (mining miningUnlawful : FactStatus) (volume : Int) :
    (article57Paragraph1.expected mining miningUnlawful
        volume).trigger = .established ↔
      mining = .established ∧ miningUnlawful = .established := by
  change (mining.and miningUnlawful) = .established ↔ _
  rw [factStatus_and_established_iff]
theorem article57_paragraph1_trigger_negated_iff
    (mining miningUnlawful : FactStatus) (volume : Int) :
    (article57Paragraph1.expected mining miningUnlawful
        volume).trigger = .negated ↔
      mining = .negated ∨ miningUnlawful = .negated := by
  cases mining <;> cases miningUnlawful <;>
    simp [article57Paragraph1, FactStatus.and]
theorem article57_paragraph1_trigger_undetermined_iff
    (mining miningUnlawful : FactStatus) (volume : Int) :
    (article57Paragraph1.expected mining miningUnlawful
        volume).trigger = .undetermined ↔
      (mining = .undetermined ∧ miningUnlawful ≠ .negated) ∨
        (mining ≠ .negated ∧ miningUnlawful = .undetermined) := by
  cases mining <;> cases miningUnlawful <;>
    simp [article57Paragraph1, FactStatus.and]

@[legal_model] def article57Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 57 "2"
        "违反本法规定，从泥炭沼泽湿地向外排水的，由县级以上人民政府林业草原主管部门责令停止违法行为，限期修复湿地或者采取其他补救措施，没收违法所得，并处一万元以上十万元以下罚款；情节严重的，并处十万元以上一百万元以下罚款。"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 35 "3"
        "禁止将泥炭沼泽湿地蓄水向外排放，因防灾减灾需要的除外。",
       .relatedProvision, "第35条第3款防灾减灾需要排放为例外，例外成立不触发本款没收与罚款，例外未明保留未定。"⟩]
     methods := [.literal]
     conclusion := "违反本法规定从泥炭沼泽湿地向外排水（非因防灾减灾需要）的，触发没收违法所得，并处一万元以上十万元以下罚款；情节严重的，处十万元以上一百万元以下罚款，两档在十万元相接。因防灾减灾需要排放的，不触发本款没收与罚款。"
     scopeNote := "只核第57条第2款没收违法所得触发与罚款档次；排水另须非因防灾减灾需要（第35条第3款例外），防灾减灾需要成立时无档且不没收、需要未明时无档且没收保留未定，情节严重未定时罚款区间无结果且不污染没收触发，责令停止违法行为、限期修复或者采取其他补救措施不在本结论内。"
     externalFacts := ["是否从泥炭沼泽湿地向外排水",
       "排水是否因防灾减灾需要",
       "是否情节严重"] },
   fun drainage disasterNeed serious =>
     let conduct := drainage.and disasterNeed.not
     ⟨match conduct, serious with
      | .established, .negated => some ⟨1000000, 10000000⟩
      | .established, .established => some ⟨10000000, 100000000⟩
      | _, _ => none, conduct⟩⟩

theorem article57_paragraph2_established :
    (article57Paragraph2.expected .established .negated
        .negated).fine = some ⟨1000000, 10000000⟩ ∧
      (article57Paragraph2.expected .established .negated
        .established).fine = some ⟨10000000, 100000000⟩ ∧
      (article57Paragraph2.expected .established .negated
        .undetermined).trigger = .established := by
  decide
theorem article57_paragraph2_gates :
    (article57Paragraph2.expected .established .negated
        .undetermined).fine = none ∧
      (article57Paragraph2.expected .negated .negated
        .established).fine = none ∧
      (article57Paragraph2.expected .undetermined .negated
        .negated).fine = none ∧
      (article57Paragraph2.expected .undetermined .negated
        .negated).trigger = .undetermined ∧
      (article57Paragraph2.expected .established .established
        .negated).fine = none ∧
      (article57Paragraph2.expected .established .established
        .established).fine = none ∧
      (article57Paragraph2.expected .established .established
        .negated).trigger = .negated ∧
      (article57Paragraph2.expected .established .undetermined
        .negated).fine = none ∧
      (article57Paragraph2.expected .established .undetermined
        .established).fine = none ∧
      (article57Paragraph2.expected .established .undetermined
        .negated).trigger = .undetermined := by
  decide
theorem article57_paragraph2_fine_characterization
    (drainage disasterNeed serious : FactStatus)
    (range : FineRange) :
    (article57Paragraph2.expected drainage disasterNeed
        serious).fine = some range ↔
      (drainage = .established ∧ disasterNeed = .negated ∧
          serious = .negated ∧ range = ⟨1000000, 10000000⟩) ∨
        (drainage = .established ∧ disasterNeed = .negated ∧
          serious = .established ∧
          range = ⟨10000000, 100000000⟩) := by
  cases drainage <;> cases disasterNeed <;> cases serious <;>
    simp [article57Paragraph2, FactStatus.and, FactStatus.not,
      eq_comm]
theorem article57_paragraph2_trigger_iff
    (drainage disasterNeed serious : FactStatus) :
    (article57Paragraph2.expected drainage disasterNeed
        serious).trigger = .established ↔
      drainage = .established ∧ disasterNeed = .negated := by
  cases drainage <;> cases disasterNeed <;>
    simp [article57Paragraph2, FactStatus.and, FactStatus.not]
theorem article57_paragraph2_trigger_negated_iff
    (drainage disasterNeed serious : FactStatus) :
    (article57Paragraph2.expected drainage disasterNeed
        serious).trigger = .negated ↔
      drainage = .negated ∨ disasterNeed = .established := by
  cases drainage <;> cases disasterNeed <;>
    simp [article57Paragraph2, FactStatus.and, FactStatus.not]
theorem article57_paragraph2_trigger_undetermined_iff
    (drainage disasterNeed serious : FactStatus) :
    (article57Paragraph2.expected drainage disasterNeed
        serious).trigger = .undetermined ↔
      (drainage = .undetermined ∧
          disasterNeed ≠ .established) ∨
        (drainage ≠ .negated ∧ disasterNeed = .undetermined) := by
  cases drainage <;> cases disasterNeed <;>
    simp [article57Paragraph2, FactStatus.and, FactStatus.not]

@[legal_model] def article58 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 58 "1"
        "违反本法规定，未编制修复方案修复湿地或者未按照修复方案修复湿地，造成湿地破坏的，由省级以上人民政府林业草原主管部门责令改正，处十万元以上一百万元以下罚款。"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 42 "1"
        "修复重要湿地应当编制湿地修复方案。",
       .relatedProvision, "第42条第1款修复重要湿地应当编制修复方案，方案义务适用须先核定。"⟩,
      ⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 43 "1"
        "修复重要湿地应当按照经批准的湿地修复方案进行修复。",
       .relatedProvision, "第43条第1款修复重要湿地应当按照经批准的修复方案进行修复，方案义务适用须先核定。"⟩]
     methods := [.literal]
     conclusion := "依法负有修复方案义务者违反本法规定，未编制修复方案修复湿地或者未按照修复方案修复湿地，造成湿地破坏的，处十万元以上一百万元以下罚款。方案义务是否适用尚未核实时，不得直接断定违反本法。"
     scopeNote := "只核第58条罚款区间与行为触发；依法负有编制、按照修复方案修复义务（第42、43条重要湿地修复等）为先行入参，义务未明时触发保留未定且罚款无结果、义务不适用时不触发，未编制修复方案与未按照修复方案逐项独立入参，造成湿地破坏为合取要件，责令改正不在本结论内；不倒推一切一般湿地均免罚，义务适用由外部依法核定。"
     externalFacts := ["是否依法负有编制、按照修复方案修复湿地的义务",
       "是否未编制修复方案修复湿地",
       "是否未按照修复方案修复湿地",
       "是否造成湿地破坏"] },
   fun planDuty noPlan notPerPlan damage =>
     let conduct := planDuty.and ((noPlan.or notPerPlan).and damage)
     ⟨match conduct with
      | .established => some ⟨10000000, 100000000⟩
      | _ => none, conduct⟩⟩

theorem article58_established :
    (article58.expected .established .established .negated
        .established).fine = some ⟨10000000, 100000000⟩ ∧
      (article58.expected .established .negated .established
        .established).fine = some ⟨10000000, 100000000⟩ := by
  decide
theorem article58_gates :
    (article58.expected .established .established .negated
        .negated).fine = none ∧
      (article58.expected .established .negated .negated
        .established).fine = none ∧
      (article58.expected .established .established .negated
        .undetermined).fine = none ∧
      (article58.expected .established .established .undetermined
        .established).fine = some ⟨10000000, 100000000⟩ ∧
      (article58.expected .established .undetermined .negated
        .established).trigger = .undetermined ∧
      (article58.expected .undetermined .established .negated
        .established).fine = none ∧
      (article58.expected .undetermined .established .negated
        .established).trigger = .undetermined ∧
      (article58.expected .negated .established .negated
        .established).fine = none ∧
      (article58.expected .negated .established .negated
        .established).trigger = .negated := by
  decide
theorem article58_fine_characterization
    (planDuty noPlan notPerPlan damage : FactStatus)
    (range : FineRange) :
    (article58.expected planDuty noPlan notPerPlan damage).fine =
        some range ↔
      planDuty = .established ∧
        (noPlan = .established ∨ notPerPlan = .established) ∧
        damage = .established ∧ range = ⟨10000000, 100000000⟩ := by
  cases planDuty <;> cases noPlan <;> cases notPerPlan <;>
    cases damage <;>
    simp [article58, FactStatus.or, FactStatus.and, eq_comm]
theorem article58_trigger_iff
    (planDuty noPlan notPerPlan damage : FactStatus) :
    (article58.expected planDuty noPlan notPerPlan damage).trigger =
        .established ↔
      planDuty = .established ∧
        (noPlan = .established ∨ notPerPlan = .established) ∧
        damage = .established := by
  cases planDuty <;> cases noPlan <;> cases notPerPlan <;>
    cases damage <;>
    simp [article58, FactStatus.or, FactStatus.and]
theorem article58_trigger_negated_iff
    (planDuty noPlan notPerPlan damage : FactStatus) :
    (article58.expected planDuty noPlan notPerPlan damage).trigger =
        .negated ↔
      planDuty = .negated ∨ damage = .negated ∨
        (noPlan = .negated ∧ notPerPlan = .negated) := by
  cases planDuty <;> cases noPlan <;> cases notPerPlan <;>
    cases damage <;>
    simp [article58, FactStatus.or, FactStatus.and]
theorem article58_trigger_undetermined_iff
    (planDuty noPlan notPerPlan damage : FactStatus) :
    (article58.expected planDuty noPlan notPerPlan damage).trigger =
        .undetermined ↔
      ¬ (planDuty = .established ∧
          (noPlan = .established ∨ notPerPlan = .established) ∧
          damage = .established) ∧
        ¬ (planDuty = .negated ∨ damage = .negated ∨
          (noPlan = .negated ∧ notPerPlan = .negated)) := by
  cases planDuty <;> cases noPlan <;> cases notPerPlan <;>
    cases damage <;>
    simp [article58, FactStatus.or, FactStatus.and]

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 59 "1"
        "破坏湿地的违法行为人未按照规定期限或者未按照修复方案修复湿地的，由县级以上人民政府林业草原主管部门委托他人代为履行，所需费用由违法行为人承担；"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 59 "1"
        "违法行为人因被宣告破产等原因丧失修复能力的，由县级以上人民政府组织实施修复。",
       .relatedProvision, "同一条第二句的县级以上人民政府组织实施修复，与第一句委托代履行并列核验。"⟩]
     methods := [.literal]
     conclusion := "破坏湿地的违法行为人未按照规定期限或者未按照修复方案修复湿地的，触发委托他人代为履行且所需费用由违法行为人承担；违法行为人因被宣告破产等原因丧失修复能力的，触发由县级以上人民政府组织实施修复。"
     scopeNote := "只核第59条委托代履行费用承担与县级以上人民政府组织实施修复两项触发；未按照规定期限、未按照修复方案与因被宣告破产等原因丧失修复能力逐项独立入参，互不污染。"
     externalFacts := ["破坏湿地的违法行为人是否未按照规定期限修复湿地",
       "破坏湿地的违法行为人是否未按照修复方案修复湿地",
       "违法行为人是否因被宣告破产等原因丧失修复能力"] },
   fun overdue notPerPlan lostCapacity =>
     ⟨overdue.or notPerPlan, lostCapacity⟩⟩

theorem article59_established :
    (article59.expected .established .negated .negated).firstTrigger =
        .established ∧
      (article59.expected .negated .established
        .negated).firstTrigger = .established ∧
      (article59.expected .negated .negated
        .established).secondTrigger = .established := by
  decide
theorem article59_gates :
    (article59.expected .negated .negated .established).firstTrigger =
        .negated ∧
      (article59.expected .undetermined .negated
        .established).firstTrigger = .undetermined ∧
      (article59.expected .undetermined .negated
        .established).secondTrigger = .established ∧
      (article59.expected .established .negated
        .undetermined).secondTrigger = .undetermined := by
  decide
theorem article59_first_trigger_iff
    (overdue notPerPlan lostCapacity : FactStatus) :
    (article59.expected overdue notPerPlan lostCapacity).firstTrigger =
        .established ↔
      overdue = .established ∨ notPerPlan = .established := by
  change (overdue.or notPerPlan) = .established ↔ _
  rw [factStatus_or_established_iff]
theorem article59_second_trigger_iff
    (overdue notPerPlan lostCapacity : FactStatus) :
    (article59.expected overdue notPerPlan lostCapacity).secondTrigger =
        .established ↔ lostCapacity = .established := by
  change (lostCapacity = .established ↔ lostCapacity = .established)
  exact Iff.rfl
theorem article59_first_trigger_negated_iff
    (overdue notPerPlan lostCapacity : FactStatus) :
    (article59.expected overdue notPerPlan lostCapacity).firstTrigger =
        .negated ↔
      overdue = .negated ∧ notPerPlan = .negated := by
  cases overdue <;> cases notPerPlan <;>
    simp [article59, FactStatus.or]
theorem article59_first_trigger_undetermined_iff
    (overdue notPerPlan lostCapacity : FactStatus) :
    (article59.expected overdue notPerPlan lostCapacity).firstTrigger =
        .undetermined ↔
      (overdue = .undetermined ∧ notPerPlan ≠ .established) ∨
        (overdue ≠ .established ∧ notPerPlan = .undetermined) := by
  cases overdue <;> cases notPerPlan <;>
    simp [article59, FactStatus.or]
theorem article59_second_trigger_negated_iff
    (overdue notPerPlan lostCapacity : FactStatus) :
    (article59.expected overdue notPerPlan lostCapacity).secondTrigger =
        .negated ↔ lostCapacity = .negated := by
  cases lostCapacity <;> simp [article59]
theorem article59_second_trigger_undetermined_iff
    (overdue notPerPlan lostCapacity : FactStatus) :
    (article59.expected overdue notPerPlan lostCapacity).secondTrigger =
        .undetermined ↔ lostCapacity = .undetermined := by
  cases lostCapacity <;> simp [article59]

@[legal_model] def article60 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 60 "1"
        "违反本法规定，拒绝、阻碍县级以上人民政府有关部门依法进行的监督检查的，处二万元以上二十万元以下罚款；情节严重的，可以责令停产停业整顿。"
     methods := [.literal]
     conclusion := "拒绝或者阻碍县级以上人民政府有关部门依法进行的监督检查的，处二万元以上二十万元以下罚款；情节严重的，触发可以责令停产停业整顿的裁量。"
     scopeNote := "只核第60条罚款区间与可以责令停产停业整顿的裁量触发；拒绝与阻碍逐项独立入参且监督检查限定依法进行，情节严重未定不污染罚款区间，裁量是否实际行使不在本结论内。"
     externalFacts := ["是否拒绝县级以上人民政府有关部门依法进行的监督检查",
       "是否阻碍县级以上人民政府有关部门依法进行的监督检查",
       "是否情节严重"] },
   fun refuse obstruct serious =>
     let conduct := refuse.or obstruct
     ⟨match conduct with
      | .established => some ⟨2000000, 20000000⟩
      | _ => none, conduct.and serious⟩⟩

theorem article60_established :
    (article60.expected .established .negated .negated).fine =
        some ⟨2000000, 20000000⟩ ∧
      (article60.expected .negated .established .established).fine =
        some ⟨2000000, 20000000⟩ ∧
      (article60.expected .negated .established
        .established).trigger = .established := by
  decide
theorem article60_gates :
    (article60.expected .established .negated .undetermined).fine =
        some ⟨2000000, 20000000⟩ ∧
      (article60.expected .established .negated
        .undetermined).trigger = .undetermined ∧
      (article60.expected .negated .negated .established).fine =
        none ∧
      (article60.expected .undetermined .negated .established).fine =
        none ∧
      (article60.expected .established .negated .negated).trigger =
        .negated := by
  decide
theorem article60_fine_characterization
    (refuse obstruct serious : FactStatus) (range : FineRange) :
    (article60.expected refuse obstruct serious).fine =
        some range ↔
      (refuse = .established ∨ obstruct = .established) ∧
        range = ⟨2000000, 20000000⟩ := by
  cases refuse <;> cases obstruct <;> cases serious <;>
    simp [article60, FactStatus.or, FactStatus.and, eq_comm]
theorem article60_trigger_iff (refuse obstruct serious : FactStatus) :
    (article60.expected refuse obstruct serious).trigger =
        .established ↔
      (refuse = .established ∨ obstruct = .established) ∧
        serious = .established := by
  change (((refuse.or obstruct)).and serious) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff]
theorem article60_trigger_negated_iff
    (refuse obstruct serious : FactStatus) :
    (article60.expected refuse obstruct serious).trigger =
        .negated ↔
      (refuse = .negated ∧ obstruct = .negated) ∨
        serious = .negated := by
  cases refuse <;> cases obstruct <;> cases serious <;>
    simp [article60, FactStatus.or, FactStatus.and]
theorem article60_trigger_undetermined_iff
    (refuse obstruct serious : FactStatus) :
    (article60.expected refuse obstruct serious).trigger =
        .undetermined ↔
      ¬ ((refuse = .established ∨ obstruct = .established) ∧
          serious = .established) ∧
        ¬ ((refuse = .negated ∧ obstruct = .negated) ∨
          serious = .negated) := by
  cases refuse <;> cases obstruct <;> cases serious <;>
    simp [article60, FactStatus.or, FactStatus.and]

@[legal_model] def article61 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 61 "1"
        "违反本法规定，造成生态环境损害的，国家规定的机关或者法律规定的组织有权依法请求违法行为人承担修复责任、赔偿损失和有关费用。"
     methods := [.literal]
     conclusion := "造成生态环境损害的，国家规定的机关与法律规定的组织分别有权依法请求违法行为人承担修复责任、赔偿损失和有关费用。"
     scopeNote := "只核第61条两类请求主体的请求触发；国家规定的机关与法律规定的组织逐项独立入参，修复责任、赔偿损失和有关费用的具体数额不在本结论内。"
     externalFacts := ["是否违反本法规定造成生态环境损害",
       "请求主体是否为国家规定的机关",
       "请求主体是否为法律规定的组织"] },
   fun damage stateOrgan legalOrg =>
     ⟨damage.and stateOrgan, damage.and legalOrg⟩⟩

theorem article61_established :
    (article61.expected .established .established
        .negated).firstTrigger = .established ∧
      (article61.expected .established .negated
        .established).secondTrigger = .established ∧
      (article61.expected .established .established
        .established).secondTrigger = .established := by
  decide
theorem article61_gates :
    (article61.expected .negated .established
        .established).firstTrigger = .negated ∧
      (article61.expected .undetermined .established
        .negated).firstTrigger = .undetermined ∧
      (article61.expected .established .undetermined
        .established).firstTrigger = .undetermined ∧
      (article61.expected .established .undetermined
        .established).secondTrigger = .established := by
  decide
theorem article61_first_trigger_iff
    (damage stateOrgan legalOrg : FactStatus) :
    (article61.expected damage stateOrgan legalOrg).firstTrigger =
        .established ↔
      damage = .established ∧ stateOrgan = .established := by
  change (damage.and stateOrgan) = .established ↔ _
  rw [factStatus_and_established_iff]
theorem article61_second_trigger_iff
    (damage stateOrgan legalOrg : FactStatus) :
    (article61.expected damage stateOrgan legalOrg).secondTrigger =
        .established ↔
      damage = .established ∧ legalOrg = .established := by
  change (damage.and legalOrg) = .established ↔ _
  rw [factStatus_and_established_iff]
theorem article61_first_trigger_negated_iff
    (damage stateOrgan legalOrg : FactStatus) :
    (article61.expected damage stateOrgan legalOrg).firstTrigger =
        .negated ↔
      damage = .negated ∨ stateOrgan = .negated := by
  cases damage <;> cases stateOrgan <;>
    simp [article61, FactStatus.and]
theorem article61_first_trigger_undetermined_iff
    (damage stateOrgan legalOrg : FactStatus) :
    (article61.expected damage stateOrgan legalOrg).firstTrigger =
        .undetermined ↔
      (damage = .undetermined ∧ stateOrgan ≠ .negated) ∨
        (damage ≠ .negated ∧ stateOrgan = .undetermined) := by
  cases damage <;> cases stateOrgan <;>
    simp [article61, FactStatus.and]
theorem article61_second_trigger_negated_iff
    (damage stateOrgan legalOrg : FactStatus) :
    (article61.expected damage stateOrgan legalOrg).secondTrigger =
        .negated ↔
      damage = .negated ∨ legalOrg = .negated := by
  cases damage <;> cases legalOrg <;>
    simp [article61, FactStatus.and]
theorem article61_second_trigger_undetermined_iff
    (damage stateOrgan legalOrg : FactStatus) :
    (article61.expected damage stateOrgan legalOrg).secondTrigger =
        .undetermined ↔
      (damage = .undetermined ∧ legalOrg ≠ .negated) ∨
        (damage ≠ .negated ∧ legalOrg = .undetermined) := by
  cases damage <;> cases legalOrg <;>
    simp [article61, FactStatus.and]

@[legal_model] def article62 :
    LegalModel (FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_020", "2022-06-01"⟩ 62 "1"
        "违反本法规定，构成违反治安管理行为的，由公安机关依法给予治安管理处罚"
     supporting := [⟨.inEdition ⟨"cn_07_020", "2022-06-01"⟩ 62 "1"
        "构成犯罪的，依法追究刑事责任。",
       .relatedProvision, "同一条第二句的刑事责任，与第一句治安管理处罚并列核验。"⟩]
     methods := [.literal]
     conclusion := "构成违反治安管理行为的，触发由公安机关依法给予治安管理处罚；构成犯罪的，触发依法追究刑事责任，两路独立。"
     scopeNote := "只核第62条治安管理处罚与刑事责任两项触发；构成违反治安管理行为与构成犯罪逐项独立入参，原文未以尚不构成犯罪限定治安管理处罚，两路衔接待法学复核。"
     externalFacts := ["是否违反本法规定构成违反治安管理行为",
       "是否违反本法规定构成犯罪"] },
   fun publicSecurity crime => ⟨publicSecurity, crime⟩⟩

theorem article62_established :
    (article62.expected .established .negated).firstTrigger =
        .established ∧
      (article62.expected .negated .established).secondTrigger =
        .established ∧
      (article62.expected .established .established).firstTrigger =
        .established := by
  decide
theorem article62_gates :
    (article62.expected .undetermined .established).firstTrigger =
        .undetermined ∧
      (article62.expected .undetermined .established).secondTrigger =
        .established ∧
      (article62.expected .established .undetermined).secondTrigger =
        .undetermined ∧
      (article62.expected .negated .negated).firstTrigger =
        .negated ∧
      (article62.expected .undetermined .negated).firstTrigger =
        .undetermined ∧
      (article62.expected .undetermined .negated).secondTrigger =
        .negated ∧
      (article62.expected .undetermined .undetermined).firstTrigger =
        .undetermined ∧
      (article62.expected .undetermined .undetermined).secondTrigger =
        .undetermined := by
  decide
theorem article62_first_trigger_iff (publicSecurity crime : FactStatus) :
    (article62.expected publicSecurity crime).firstTrigger =
        .established ↔ publicSecurity = .established := by
  change (publicSecurity = .established ↔
    publicSecurity = .established)
  exact Iff.rfl
theorem article62_second_trigger_iff (publicSecurity crime : FactStatus) :
    (article62.expected publicSecurity crime).secondTrigger =
        .established ↔ crime = .established := by
  change (crime = .established ↔ crime = .established)
  exact Iff.rfl
theorem article62_triggers_eq (publicSecurity crime : FactStatus) :
    (article62.expected publicSecurity crime).firstTrigger =
        publicSecurity ∧
      (article62.expected publicSecurity crime).secondTrigger =
        crime := by
  exact ⟨rfl, rfl⟩
theorem article62_first_trigger_negated_iff
    (publicSecurity crime : FactStatus) :
    (article62.expected publicSecurity crime).firstTrigger =
        .negated ↔ publicSecurity = .negated := by
  cases publicSecurity <;> simp [article62]
theorem article62_first_trigger_undetermined_iff
    (publicSecurity crime : FactStatus) :
    (article62.expected publicSecurity crime).firstTrigger =
        .undetermined ↔ publicSecurity = .undetermined := by
  cases publicSecurity <;> simp [article62]
theorem article62_second_trigger_negated_iff
    (publicSecurity crime : FactStatus) :
    (article62.expected publicSecurity crime).secondTrigger =
        .negated ↔ crime = .negated := by
  cases crime <;> simp [article62]
theorem article62_second_trigger_undetermined_iff
    (publicSecurity crime : FactStatus) :
    (article62.expected publicSecurity crime).secondTrigger =
        .undetermined ↔ crime = .undetermined := by
  cases crime <;> simp [article62]

end CnLaw.Semantics.Ecology.WetlandProtection.PenaltyTiers
