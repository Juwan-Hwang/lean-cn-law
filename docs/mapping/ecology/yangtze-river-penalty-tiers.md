## 长江保护法罚款档次与处罚触发

《中华人民共和国长江保护法》 · cn_07_019 · 2020-12-26 通过、2021-03-01 施行 · 核对 2026-12-21

模块 `CnLaw.Semantics.Ecology.YangtzeRiver.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Ecology.YangtzeRiver.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 83 | 列举行为确立时警告、记过、记大过或者降级处分触发成立；造成严重后果时撤职或者开除处分与主要负责人引咎辞职触发同时成立，严重后果未定不污染一般处分触发。列举项原文镜像未逐项给出，以单一外部事实入参。 | `article83_established`, `article83_gates`, `article83_firstTrigger_iff`, `article83_severe_triggers_iff` |
| 85 | 在开放水域养殖或者投放外来物种等种质资源时处十万元以下罚款，该档只明示上限、区间下限零仅为数值包络，不能认定零元可罚、可不罚或者可免罚，不罚须另有法定依据；造成严重后果时处十万元以上一百万元以下罚款，两档仅在十万元一点相接；严重后果未定时区间无结果。任一养殖或者投放成立时（任意严重程度）代为捕回触发完整等于逾期不捕回三态，仅投放成立时逾期为成立、未定、否定期触发依次同值且罚款不变。 | `article85_established`, `article85_gates`, `article85_fine_characterization`, `article85_trigger_iff`, `article85_trigger_eq_overdue_of_established`, `article85_release_only_trigger_cases` |
| 87 | 非法侵占河湖水域或者违法利用、占用河湖岸线任一确立时并处五万元以上五十万元以下罚款并触发责令停止、限期拆除恢复原状（本专题命令触发只在此条核上述两项）；一类未定而另一类确立时区间仍成立。 | `article87_established`, `article87_gates`, `article87_fine_characterization`, `article87_trigger_iff` |
| 89 | 磷矿开采加工、磷肥和含磷农药制造等企业超过排放标准或者总量控制指标排放含磷水污染物时，企业处二十万元以上二百万元以下罚款、责任人员处五万元以上十万元以下罚款；主体不符或者两项超标均否定不产生区间，情节严重未定不污染区间。主体适格且任一超标成立时停产整顿或者责令关闭触发完整等于情节严重三态，仅超总量成立时严重为成立、未定、否定期触发依次同值且双区间不变。 | `article89_established`, `article89_gates`, `article89_fines_characterization`, `article89_trigger_iff`, `article89_trigger_eq_serious_of_established`, `article89_total_only_trigger_cases` |
| 90 | 水上运输剧毒化学品或者禁止内河运输的其他危险化学品任一确立时处二十万元以上二百万元以下罚款、责任人员处五万元以上十万元以下罚款，企业区间与第89条相同；情节严重未定不污染区间。任一禁运成立时停业整顿或者吊销许可证触发完整等于情节严重三态，仅其他禁运危化品成立时严重为成立、未定、否定期触发依次同值且双区间不变；该触发只返回严重措施，非严重时触发否定不能读作无需责令改正。引文半角分号按镜像保留。 | `article90_established`, `article90_gates`, `article90_fines_characterization`, `article90_trigger_iff`, `article90_trigger_eq_serious_of_established`, `article90_prohibited_only_trigger_cases` |
| 91 | 未依法取得许可采砂或者在禁止采砂区和禁止采砂期采砂时，货值不足十万元（含零）并处二十万元以上二百万元以下罚款，货值恰十万元落二倍至二十倍档且区间同为二十万元至二百万元，货值超过十万元按二倍至二十倍；货值为负区间无结果。任一禁采成立时（任意货值）吊销触发完整等于已持证三态，仅禁采成立、货值10000001分时已持证为成立、未定、否定期触发依次同值且罚款不变。 | `article91_established`, `article91_gates`, `article91_fine_characterization`, `article91_trigger_iff`, `article91_trigger_eq_licensed_of_established`, `article91_banned_only_trigger_cases` |
| 92 | 破坏自然资源、污染环境、损害生态系统三类违法行为任一确立且确认本法没有相应行政处罚规定时转致触发成立；本法已作规定时不转致，是否已作规定未定时保留未定。 | `article92_established`, `article92_gates`, `article92_established_iff`, `article92_negated_iff` |
| 93.1 | 污染长江流域环境或者破坏长江流域生态并造成他人损害时侵权责任触发成立；无损害或者两类行为均否定则不成立。 | `article93Paragraph1_established`, `article93Paragraph1_gates`, `article93Paragraph1_established_iff`, `article93Paragraph1_negated_iff` |
| 93.2 | 违反国家规定造成生态环境损害且请求主体属于国家规定的机关或者法律规定的组织时，修复、赔偿请求权触发成立；主体两类均否定则不成立。 | `article93Paragraph2_established`, `article93Paragraph2_gates`, `article93Paragraph2_established_iff`, `article93Paragraph2_negated_iff` |
| 94 | 违反本法规定且构成犯罪时刑事责任触发成立；任一否定则不成立，均未否定且至少一项未定时才保留未定。 | `article94_established`, `article94_gates`, `article94_established_iff`, `article94_negated_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S019），全法共96条。既有登记第26、27、28、30、31、51、53、84、86、88条不重证；第95、96条不在本专题内，第96条施行日期不另写本地日期比较。第83条列举行为镜像规范层未逐项给出原文，以单一外部事实入参、引文止于冒号。罚款与货值金额以整数分计、档次含本数；第85条普通档只明示十万元上限，区间下限零仅为数值包络，不能认定零元可罚、可不罚或者可免罚，不罚须另有法定依据；货值为负区间无结果。命令触发只在第87条核责令停止、限期拆除恢复原状触发；其余责令停止、责令改正、限期捕回与没收不在结论内，第90条触发只返回严重措施、非严重时触发否定不能读作无需责令改正，处分、代为捕回、停产整顿、停业整顿、责令关闭、吊销许可证与转致只核触发或者资格。待法学复核：第83条列举项补齐拆分、货值金额核定与零货值处理、情节严重与严重后果口径、第89条「等企业」主体范围、第92条转致与本法已有罚则的竞合。
