import Std

/-!
# 技術文書の構成と推敲

文の役割、見出し、用語、話題のつながりを、読み手に即して記述する。
各判定は、呼び出し側が与えた役割、対応関係、前提知識に基づく。
-/

/-! ## 役割の順序と隣接 -/

namespace Writing
open List

variable {α β : Type} [BEq α]

def advance : List α → α → List α
  | [], _ => []
  | y :: ys, x => if y == x then ys else y :: ys

/-- 列 xs を読み終えた時点で、パターン p のうち、これから必要になる部分を返す。 -/
def need (p xs : List α) : List α := xs.foldl advance p

/-- 途中にほかの要素があっても、指定された順に出現すれば成立する。 -/
def ordered (p xs : List α) : Bool := (need p xs).isEmpty

/-- 注釈を付けた要素の列で、指定された並びが連続しているかを調べる。 -/
def adjacent (p : List α) : List α → Bool
  | [] => p.isEmpty
  | x :: xs => p.isPrefixOf (x :: xs) || adjacent p xs

/-- 各要素のラベルを照合し、パターンに沿って順に選べた要素を返す。 -/
def pick (label : β → α) (p : List α) : List β → List β
  | [] => []
  | x :: xs =>
    match p with
    | [] => []
    | y :: ys => if y == label x then x :: pick label ys xs else pick label p xs

end Writing

/-! ## 文が果たす役割とその符号化 -/

namespace Writing

/-- 文または文の一部が果たす役割。各項目の和名は Move.ja で取得できる。 -/
inductive Move where
  | question
  | goal
  | define
  | signature
  | condition
  | reason
  | example
  | contrast
  | action
  | result
  | check
  | limit
  | guide
  | problem
  | measure
  | followUp
  deriving Repr, DecidableEq, Inhabited

abbrev Plan := List Move

def Move.code : Move → Char
  | .question => 'Q'
  | .goal => 'G'
  | .define => 'D'
  | .signature => 'S'
  | .condition => 'C'
  | .reason => 'W'
  | .example => 'E'
  | .contrast => 'T'
  | .action => 'A'
  | .result => 'R'
  | .check => 'V'
  | .limit => 'L'
  | .guide => 'N'
  | .problem => 'P'
  | .measure => 'M'
  | .followUp => 'F'

def Move.ja : Move → String
  | .question => "問い"
  | .goal => "目的"
  | .define => "定義"
  | .signature => "形式"
  | .condition => "条件"
  | .reason => "理由・原理"
  | .example => "具体例"
  | .contrast => "対比"
  | .action => "操作・施策"
  | .result => "結果・挙動"
  | .check => "確認"
  | .limit => "例外・限界"
  | .guide => "推奨・規則"
  | .problem => "課題・症状"
  | .measure => "数量的根拠"
  | .followUp => "今後の対策"

def readMove : Char → Option Move
  | 'Q' => some .question
  | 'G' => some .goal
  | 'D' => some .define
  | 'S' => some .signature
  | 'C' => some .condition
  | 'W' => some .reason
  | 'E' => some .example
  | 'T' => some .contrast
  | 'A' => some .action
  | 'R' => some .result
  | 'V' => some .check
  | 'L' => some .limit
  | 'N' => some .guide
  | 'P' => some .problem
  | 'M' => some .measure
  | 'F' => some .followUp
  | _ => none

def encode (p : Plan) : String := String.mk (p.map Move.code)

def decode (s : String) : Option Plan := s.toList.mapM readMove

def names (p : Plan) : String := String.intercalate " → " (p.map Move.ja)

end Writing

/-! ## 文章の区間と構成パターン -/

namespace Writing
open List

inductive Genre where
  | explanation | howto | reference | guidance | report
  deriving Repr, DecidableEq, Inhabited

inductive Split where | study | check
  deriving Repr, DecidableEq, Inhabited

inductive Tier where | core | local | extended
  deriving Repr, DecidableEq, Inhabited

structure Pattern where
  key : String
  title : String
  genre : Genre
  tier : Tier
  shape : Plan
  deriving Repr, Inhabited

/-- 段落番号 block は 1 始まり。段落内の文字の範囲は 0 始まりで、lo を含み hi を含まない。 -/
structure Mark where
  block : Nat
  lo : Nat
  hi : Nat
  role : Move
  deriving Repr, DecidableEq, Inhabited

def Mark.valid (size : Nat) (m : Mark) : Bool :=
  0 < m.block && m.block ≤ size && m.lo < m.hi

def Mark.before (a b : Mark) : Bool :=
  a.block < b.block || (a.block == b.block && a.hi ≤ b.lo)

/-- 各区間が互いに重ならず、出現順に並んでいるかを調べる。 -/
def separated : List Mark → Bool
  | [] => true
  | a :: xs => xs.all (a.before ·) && separated xs

structure Paper where
  id : Nat
  source : String
  genre : Genre
  split : Split
  nBlocks : Nat
  marks : List Mark
  deriving Repr, Inhabited

def Paper.trace (d : Paper) : Plan := d.marks.map Mark.role

def Paper.valid (d : Paper) : Bool :=
  !d.marks.isEmpty && d.marks.all (Mark.valid d.nBlocks) && separated d.marks

def Paper.locations (d : Paper) (p : Plan) := pick Mark.role p d.marks

abbrev Corpus := List Paper

def matching (p : Plan) (ds : Corpus) : Corpus :=
  ds.filter fun d => ordered p d.trace

/-- 各文書は、その中での一致回数にかかわらず一度だけ数える。 -/
def support (p : Plan) (ds : Corpus) : Nat := (matching p ds).length

def adjacentSupport (p : Plan) (ds : Corpus) : Nat :=
  (ds.filter fun d => adjacent p d.trace).length

def covered (ps : List Pattern) (d : Paper) : Bool :=
  ps.any fun q => ordered q.shape d.trace

end Writing

/-! ## 用途別の構成パターン -/

namespace Writing
namespace Pattern

def A1 : Pattern :=
  ⟨"A1", "何が分からないかまで言う", .explanation, .core, [.define, .reason, .limit]⟩

def A2 : Pattern :=
  ⟨"A2", "仕組みを一場面で見せる", .explanation, .core, [.define, .reason, .example]⟩

def A3 : Pattern :=
  ⟨"A3", "例の読み方を教える", .explanation, .core, [.define, .example, .check]⟩

def B1 : Pattern :=
  ⟨"B1", "到達状態を伝える", .howto, .core, [.goal, .action, .result]⟩

def B2 : Pattern :=
  ⟨"B2", "完了を読者が確認する", .howto, .core, [.goal, .action, .check]⟩

def B3 : Pattern :=
  ⟨"B3", "成功したときの表示を添える", .howto, .core, [.action, .check, .result]⟩

def C1 : Pattern :=
  ⟨"C1", "呼び出しと結果を対にする", .reference, .core, [.signature, .result, .example]⟩

def C2 : Pattern :=
  ⟨"C2", "入力条件を例に落とす", .reference, .core, [.signature, .condition, .example]⟩

def C3 : Pattern :=
  ⟨"C3", "通常の挙動から例外へ", .reference, .core, [.signature, .result, .limit]⟩

def D1 : Pattern :=
  ⟨"D1", "指針を理由と例で支える", .guidance, .core, [.guide, .reason, .example]⟩

def D2 : Pattern :=
  ⟨"D2", "利用者の目的から規則を導く", .guidance, .core, [.goal, .guide, .reason]⟩

def D3 : Pattern :=
  ⟨"D3", "条件で選び分ける", .guidance, .core, [.condition, .guide, .example]⟩

def E1 : Pattern :=
  ⟨"E1", "困りごとから変化まで追う", .report, .core, [.problem, .action, .result]⟩

def E2 : Pattern :=
  ⟨"E2", "原因から施策を選ぶ", .report, .core, [.problem, .reason, .action]⟩

def E3 : Pattern :=
  ⟨"E3", "施策の後に数量を示す", .report, .core, [.problem, .action, .measure]⟩

def E4 : Pattern :=
  ⟨"E4", "影響・原因から再発防止へ", .report, .local, [.problem, .reason, .followUp]⟩

def A4 : Pattern :=
  ⟨"A4", "原理から導ける結論と限界", .explanation, .extended, [.define, .reason, .result, .limit]⟩

def B4 : Pattern :=
  ⟨"B4", "確認結果まで書き切る", .howto, .extended, [.goal, .action, .check, .result]⟩

def C4 : Pattern :=
  ⟨"C4", "条件・結果・例を揃える", .reference, .extended, [.signature, .condition, .result, .example]⟩

def D4 : Pattern :=
  ⟨"D4", "目的から例まで一続きにする", .guidance, .extended, [.goal, .guide, .reason, .example]⟩

def E5 : Pattern :=
  ⟨"E5", "原因を踏まえて測定を報告", .report, .extended, [.problem, .reason, .action, .measure]⟩

/-- 説明、手順、参照、指針、報告で使う構成の一覧。一つの文書で複数の構成を併用できる。 -/
def catalog : List Pattern :=
  [A1, A2, A3, B1, B2, B3, C1, C2, C3, D1, D2, D3, E1, E2, E3, E4, A4, B4, C4, D4, E5]

end Pattern
end Writing

/-! ## 役割の有無と段落間の距離 -/

namespace Writing
open List

def present (p xs : Plan) : Bool := p.all (xs.contains ·)

def inside (start k : Nat) (m : Mark) : Bool :=
  start ≤ m.block && m.block < start + k

/-- 連続する k 段落の範囲に必要な役割が順に現れるかを調べる。 -/
def nearby (k : Nat) (p : Plan) (d : Paper) : Bool :=
  d.marks.any fun a =>
    ordered p ((d.marks.filter (inside a.block k)).map Mark.role)

end Writing

/-! ## 文書の用途による絞り込み -/

namespace Writing.Sample

def sameGenre (p : Pattern) (ds : Corpus) : Corpus :=
  ds.filter (fun d => d.genre == p.genre)

end Writing.Sample

/-! ## 日本語の文末、接続表現、語句の順序 -/

namespace Writing.Phrasing
open List

def following (word : List Char) : List Char → Option (List Char)
  | [] => none
  | c :: cs => if word.isPrefixOf (c :: cs)
    then some ((c :: cs).drop word.length)
    else following word cs

def restAfter (s word : String) : Option String :=
  match word.toList with
  | [] => none
  | c :: cs => (following (c :: cs) s.toList).map String.mk

inductive Cue where
  | opens (forms : List String)
  | contains (forms : List String)
  | before (left right : List String)
  | either (a b : Cue)
  deriving Repr, Inhabited

def Cue.test (s : String) : Cue → Bool
  | .opens xs => xs.any (fun x => x.toList.isPrefixOf s.toList)
  | .contains xs => xs.any (fun x => (restAfter s x).isSome)
  | .before xs ys => xs.any fun x =>
    match restAfter s x with
    | none => false
    | some suffix => ys.any (fun y => (restAfter suffix y).isSome)
  | .either a b => a.test s || b.test s

structure Frame where
  key : String
  cue : Cue
  deriving Repr, Inhabited

def frames : List Frame := [
  ⟨"F1", .either (.before ["とは、", "とは「", "とは，"] ["です", "である", "いいます", "指します", "呼びます"])
                 (.contains ["と呼びます", "といいます", "と定義します", "を指します"])⟩,
  ⟨"F2", .before ["場合", "ときは", "ときに"] ["ます", "ません", "ください", "できる", "必要", "となる", "べき"]⟩,
  ⟨"F3", .contains ["例えば", "たとえば", "例として", "以下の例", "次の例", "この例では", "例を示"]⟩,
  ⟨"F4", .before ["ため", "ので"] ["ください", "しましょう", "必要が", "推奨", "べき", "望まし", "方がよい"]⟩,
  ⟨"F5", .opens ["ただし", "しかし", "一方", "ところが", "逆に"]⟩,
  ⟨"F6", .before ["かどうか", "ことを", "かを", "か、", "を"] ["確認し", "確認でき", "確かめ", "検証し", "チェックし"]⟩,
  ⟨"F7", .opens ["まず", "次に", "続いて", "最後に"]⟩
]

/-- 表現上の手掛かりに一致した項目を返す。文の意味や正確さは別に確認する。 -/
def scan (s : String) : List String := (frames.filter (fun f => f.cue.test s)).map Frame.key

def segments (s : String) : List String :=
  ((s.split fun c => c == '。' || c == '？' || c == '！').map String.trim).filter (!·.isEmpty)

end Writing.Phrasing

/-! ## 題名が表す範囲と書き出しの整合性 -/
def String.trimJP (s : String) : String :=
  let space := fun c : Char => c.isWhitespace || c == '　'
  String.mk ((((s.toList.dropWhile space).reverse).dropWhile space).reverse)

namespace Title

inductive Job where
  | explain | doTask | lookup | advise | compare | report | compose | interpret | list
  deriving Repr, DecidableEq, Inhabited

inductive Level where
  | book | chapter | section | entry
  deriving Repr, DecidableEq, Inhabited

inductive Form where
  | noun | predicate | question | ellipsis | identifier
  deriving Repr, DecidableEq, Inhabited

/-- 主題、読者の目的、文書内での階層を合わせて題名の役割を指定する。 -/
structure Focus where
  topic : String
  job : Job
  level : Level
  deriving Repr, DecidableEq, Inhabited

inductive Stat where
  | percentile (rank : Fin 101) | mean | maximum | median
  deriving Repr, DecidableEq, Inhabited

inductive Precision where
  | exact | approximate
  deriving Repr, DecidableEq, Inhabited

inductive Direction where
  | shorter | longer | increase | decrease
  deriving Repr, DecidableEq, Inhabited

/-- 変化の大きさを自然数と単位で記録する。方向、比較の基準、統計量を別に保持する。 -/
structure Change where
  target : String
  baseline : String
  version : String
  stat : Stat
  direction : Direction
  precision : Precision
  amount : Nat
  unit : String
  deriving Repr, DecidableEq, Inhabited

structure Link where
  src : String
  dst : String
  witness : String
  deriving Repr, DecidableEq, Inhabited

/-- 本文中の空でない根拠を使って、書き出しの話題から主題までたどれるという関係。 -/
inductive Grounded (edges : List Link) : String → String → List Link → Prop
  | here (s : String) : Grounded edges s s []
  | next {e : Link} {t : String} {xs : List Link} :
      e ∈ edges → e.witness.trimJP ≠ "" → Grounded edges e.dst t xs →
      Grounded edges e.src t (e :: xs)

def reaches (edges : List Link) (s t : String) : List Link → Bool
  | [] => decide (s = t)
  | e :: es => decide (e.src = s) && decide (e ∈ edges) && decide (e.witness.trimJP ≠ "") &&
      reaches edges e.dst t es

/-- 本文側で要求する限定事項、扱う範囲、裏付けのある数値、話題間のつながりを記録する。 -/
structure Brief where
  focus : Focus
  required : List String := []
  covered : List String := []
  facts : List Change := []
  links : List Link := []
  deriving Repr, DecidableEq, Inhabited

structure Heading where
  main : String
  sub : String := ""
  form : Form
  focus : Focus
  aspects : List String := []
  claims : List Change := []
  deriving Repr, DecidableEq, Inhabited

structure Opening where
  text : String
  topic : String
  via : List Link := []
  deriving Repr, DecidableEq, Inhabited

structure Draft where
  head : Heading
  lead : Opening
  deriving Repr, DecidableEq, Inhabited

inductive Issue where
  | blank | subject | purpose | level | missing | extra | unsupported | jump | repeated
  deriving Repr, DecidableEq, Inhabited

def Issue.message : Issue → String
  | .blank => "題か書き出し、または主題の識別名が空です。"
  | .subject => "題と本文が別の対象を指しています。"
  | .purpose => "題から予想する仕事と、本文でできることが違います。"
  | .level => "全体の題と個別の節の題を取り違えています。"
  | .missing => "読者が区別するために必要な限定が抜けています。"
  | .extra => "本文で扱わない範囲まで題に含めています。"
  | .unsupported => "本文の記録と一致しない測定結果があります。"
  | .jump => "書き出しから主題に戻る箇所を確認してください。"
  | .repeated => "同じ文言を主題と副題に重ねています。"

def tests (b : Brief) (d : Draft) : List (Issue × Bool) :=
  [(.blank, [d.head.main, d.lead.text, b.focus.topic, d.lead.topic].all (fun x => x.trimJP != "")),
   (.subject, decide (d.head.focus.topic = b.focus.topic)),
   (.purpose, decide (d.head.focus.job = b.focus.job)),
   (.level, decide (d.head.focus.level = b.focus.level)),
   (.missing, b.required.all (fun x => decide (x ∈ d.head.aspects))),
   (.extra, d.head.aspects.all (fun x => decide (x ∈ b.covered))),
   (.unsupported, d.head.claims.all (fun x => decide (x ∈ b.facts))),
   (.jump, reaches b.links d.lead.topic b.focus.topic d.lead.via),
   (.repeated, d.head.main.trimJP != d.head.sub.trimJP)]

/-- 題名と書き出しの組が満たさない条件を返す。各項目の説明は Issue.message で取得できる。 -/
def issues (b : Brief) (d : Draft) : List Issue :=
  ((tests b d).filter fun t => !t.2).map Prod.fst

def accepts (b : Brief) (d : Draft) : Bool := (tests b d).all Prod.snd

structure Fits (b : Brief) (d : Draft) : Prop where
  main : d.head.main.trimJP ≠ ""
  lead : d.lead.text.trimJP ≠ ""
  named : b.focus.topic.trimJP ≠ ""
  start : d.lead.topic.trimJP ≠ ""
  focus : d.head.focus = b.focus
  covers : b.required ⊆ d.head.aspects
  bounded : d.head.aspects ⊆ b.covered
  supported : d.head.claims ⊆ b.facts
  returns : Grounded b.links d.lead.topic b.focus.topic d.lead.via
  distinct : d.head.main.trimJP ≠ d.head.sub.trimJP

def keep (b : Brief) (xs : List Draft) : List Draft := xs.filter (accepts b)

end Title

/-! ## 日本語の動詞の活用と題名の候補 -/

namespace Title

inductive Row where
  | u | ku | gu | su | tsu | nu | bu | mu | ru
  deriving Repr, DecidableEq, Inhabited

def Row.final : Row → String
  | .u => "う" | .ku => "く" | .gu => "ぐ" | .su => "す" | .tsu => "つ"
  | .nu => "ぬ" | .bu => "ぶ" | .mu => "む" | .ru => "る"

def Row.i : Row → String
  | .u => "い" | .ku => "き" | .gu => "ぎ" | .su => "し" | .tsu => "ち"
  | .nu => "に" | .bu => "び" | .mu => "み" | .ru => "り"

inductive Verb where
  | ichidan (stem : String)
  | godan (stem : String) (row : Row)
  | suru (noun : String)
  deriving Repr, DecidableEq, Inhabited

def Verb.plain : Verb → String
  | .ichidan s => s ++ "る"
  | .godan s r => s ++ r.final
  | .suru n => n ++ "する"

def Verb.stem : Verb → String
  | .ichidan s => s
  | .godan s r => s ++ r.i
  | .suru n => n ++ "し"

def Verb.how (v : Verb) (o : String) : String :=
  match v with
  | .suru n => o ++ "の" ++ n ++ "方法"
  | _ => o ++ "の" ++ v.stem ++ "方"

inductive Voice where
  | method | action | question
  deriving Repr, DecidableEq, Inhabited

def Voice.say (o : String) (v : Verb) : Voice → String
  | .method => v.how o
  | .action => o ++ "を" ++ v.plain
  | .question => o ++ "をどう" ++ v.plain ++ "か"

def Voice.form : Voice → Form
  | .method => .noun | .action => .predicate | .question => .question

def voices : Level → List Voice
  | .book => [.method,.question,.action]
  | .chapter => [.question,.action,.method]
  | _ => [.action,.method,.question]

def Stat.say : Stat → String
  | .percentile rank => toString rank.val ++ "パーセンタイル"
  | .mean => "平均値"
  | .maximum => "最大値"
  | .median => "中央値"

def Precision.say : Precision → String
  | .approximate => "約"
  | .exact => ""

def Direction.say : Direction → String
  | .shorter => "短縮"
  | .longer => "延長"
  | .increase => "増加"
  | .decrease => "減少"

def Change.number (c : Change) : String :=
  c.precision.say ++ toString c.amount ++ c.unit

def Change.result (c : Change) : String :=
  let particle := match c.direction with
    | .shorter | .longer => "を"
    | .increase | .decrease => "が"
  c.target ++ "（" ++ c.stat.say ++ "）" ++ particle ++ c.number ++ c.direction.say

def Change.condition (c : Change) : String := c.baseline ++ "と" ++ c.version ++ "の比較"

inductive Frame where
  | writing (obj : String) (v : Verb)
  | task (obj : String) (v : Verb)
  | explain (term : String)
  | lookup (signature gloss : String)
  | advice (condition recommendation : String)
  | choice (left right : String)
  | report (change : Change)
  deriving Repr, DecidableEq, Inhabited

def Frame.job : Frame → Job
  | .writing .. => .compose
  | .task .. => .doTask
  | .explain .. => .explain
  | .lookup .. => .lookup
  | .advice .. => .advise
  | .choice .. => .compare
  | .report .. => .report

structure Request where
  topic : String
  level : Level
  frame : Frame
  deriving Repr, DecidableEq, Inhabited

def Request.focus (r : Request) : Focus := ⟨r.topic,r.frame.job,r.level⟩

structure Line where
  main : String
  form : Form
  sub : String := ""
  claims : List Change := []
  deriving Repr, DecidableEq, Inhabited

def Line.toHeading (x : Line) (r : Request) : Heading :=
  {main := x.main, sub := x.sub, form := x.form, focus := r.focus, claims := x.claims}

def activity (l : Level) (obj : String) (v : Verb) : List Line :=
  (voices l).map fun s => {main := s.say obj v, form := s.form}

def reportLines (c : Change) : List Line :=
  [{main := c.result, sub := c.condition, form := .noun, claims := [c]},
   {main := c.version ++ "で" ++ c.target ++ "はどう変わったか",
    sub := c.baseline ++ "との比較", form := .question},
   {main := c.target ++ "の変化", sub := c.condition, form := .noun}]

def realizations (l : Level) : Frame → List Line
  | .writing o v | .task o v => activity l o v
  | .explain s =>
    [{main := s ++ "とは", form := .ellipsis},
     {main := s, form := .noun},
     {main := s ++ "とは何か", form := .question}]
  | .lookup s g =>
    [{main := s, form := .identifier},
     {main := s, sub := g, form := .identifier}]
  | .advice c a =>
    [{main := c ++ "ときは、" ++ a, form := .predicate},
     {main := a, sub := c ++ "場合", form := .predicate}]
  | .choice x y =>
    [{main := x ++ "と" ++ y ++ "の使い分け", form := .noun},
     {main := x ++ "と" ++ y ++ "をどう使い分けるか", form := .question}]
  | .report c => reportLines c

def options (r : Request) : List Heading := (realizations r.level r.frame).map (·.toHeading r)

def combine (hs : List Heading) (os : List Opening) : List Draft :=
  hs.flatMap fun h => os.map fun o => ⟨h,o⟩

def licensed (b : Brief) : Frame → Bool
  | .report c => decide (c ∈ b.facts)
  | _ => true

/-- 題名の候補と書き出しを組み合わせ、本文の範囲や根拠に合う候補を返す。 -/
def propose (b : Brief) (r : Request) (os : List Opening) : List Draft :=
  if licensed b r.frame then keep b (combine (options r) os) else []

end Title

/-! ## 見出しの識別、限定句の表示、読み手に応じた呼称 -/

namespace Title

/-- 見出しが親の見出しと一緒に表示されるか、単独で表示されるかを区別する。 -/
inductive View where
  | inPlace | detached
  deriving Repr, DecidableEq, Inhabited

structure Node where
  parents : List String
  label : String
  deriving Repr, DecidableEq, Inhabited

def key (v : View) (n : Node) : List String × String :=
  (match v with | .inPlace => n.parents.map String.trimJP | .detached => [], n.label.trimJP)

def clear (v : View) (xs : List Node) : Bool := decide (xs.map (key v)).Nodup

structure Qualifier where
  tag : String
  words : String
  deriving Repr, DecidableEq, Inhabited

inductive Placement where
  | onTitle | onSubtitle | inherited
  deriving Repr, DecidableEq, Inhabited

structure Display where
  subtitle : Bool
  inherited : List String
  deriving Repr, DecidableEq, Inhabited

def display (where_ : Placement) (env : Display) (q : Qualifier) (h : Heading) : Heading :=
  if q.words.trimJP.isEmpty || q.tag.trimJP.isEmpty then h else
  match where_ with
  | .onTitle => {h with main := q.words ++ h.main, aspects := q.tag :: h.aspects}
  | .onSubtitle =>
    if env.subtitle && h.sub.trimJP.isEmpty then {h with sub := q.words, aspects := q.tag :: h.aspects}
    else h
  | .inherited =>
    if q.tag ∈ env.inherited then {h with aspects := q.tag :: h.aspects} else h

structure Gloss where
  name : String
  plain : String
  deriving Repr, DecidableEq, Inhabited

inductive Reader where
  | familiar | learning
  deriving Repr, DecidableEq, Inhabited

def terminology (a : Reader) (lookup : Bool) (g : Gloss) : String × String :=
  if lookup then (g.name, if a = .learning then g.plain else "")
  else if a = .learning then (g.plain,g.name) else (g.name,g.plain)

end Title

/-! ## 書き出しの組み立てと本文中の根拠 -/

namespace Title

inductive Approach where
  | definition (statement : String)
  | answer (response reason : String)
  | news (event turn : String)
  | previous (previous next : String)
  | byline (who boundary : String)
  | scene (prompt sample : String)
  | instruction (operation check result : String)
  deriving Repr, DecidableEq, Inhabited

inductive Part where
  | move (m : Writing.Move) | greeting | background | outlook
  deriving Repr, DecidableEq, Inhabited

def Part.move? : Part → Option Writing.Move
  | .move m => some m
  | _ => none

def Approach.parts : Approach → List (Part × String)
  | .definition s => [(.move .define,s)]
  | .answer r w => [(.move .result,r),(.move .reason,w)]
  | .news e t => [(.background,e),(.outlook,t)]
  | .previous a b => [(.move .result,a),(.move .goal,b)]
  | .byline a b => [(.greeting,a),(.outlook,b)]
  | .scene q e => [(.move .question,q),(.move .example,e)]
  | .instruction a v r => [(.move .action,a),(.move .check,v),(.move .result,r)]

def Approach.prose (a : Approach) : String := String.join (a.parts.map Prod.snd)

def Approach.opening (a : Approach) (topic : String) (via : List Link := []) : Opening :=
  ⟨a.prose,topic,via⟩

def located (body : List String) (o : Opening) : Bool :=
  Writing.ordered (o.via.map Link.witness) body

structure Entry where
  brief : Brief
  body : List String
  draft : Draft
  deriving Repr, DecidableEq, Inhabited

/-- 書き出しが本文の先頭にあり、話題を結び付ける根拠が本文中に順に現れることも求める。 -/
def Entry.ok (e : Entry) : Bool :=
  accepts e.brief e.draft && located e.body e.draft.lead &&
    decide (e.body.head? = some e.draft.lead.text)

def joint (e : Entry) (p : Writing.Pattern) (moves : Writing.Plan) : Bool :=
  e.ok && Writing.ordered p.shape moves

def verified (facts : List Change) (c : Change) : Bool := decide (c ∈ facts)

end Title

/-! ## 題名と本文の対応の比較 -/

namespace Title
namespace Study

inductive First where
  | preview | definition | background | scene | previous | greeting | answer
  deriving Repr, DecidableEq, Inhabited

structure Scores where
  total : Nat
  own : Nat
  others : List Nat
  deriving Repr, Inhabited

def Scores.valid (x : Scores) : Bool :=
  x.total > 0 && !x.others.isEmpty && x.own ≤ x.total && x.others.all (· ≤ x.total)

def unique (x : Scores) : Bool := x.others.all (· < x.own)

def tied (x : Scores) : Bool := !unique x && x.others.all (· ≤ x.own)

def beaten (x : Scores) : Bool := x.others.any (x.own < ·)

structure Article where
  id : String
  form : Form
  job : Job
  first : First
  sections : Nat
  short : Scores
  middle : Scores
  long : Scores
  deriving Inhabited

def wins (f : Article → Scores) (rs : List Article) : Nat :=
  (rs.filter (fun r => unique (f r))).length

def wellFormed (r : Article) : Bool := r.short.valid && r.middle.valid && r.long.valid

def countSections (rs : List Article) : Nat := (rs.map Article.sections).sum

def tally (rs : List Article) : List Nat :=
  [rs.length, countSections rs, wins Article.short rs, wins Article.middle rs, wins Article.long rs,
   (rs.filter (fun r => tied r.middle)).length,(rs.filter (fun r => beaten r.middle)).length]

def related (job : Job) (form : Form) (rs : List Article) : List Article :=
  rs.filter fun r => decide (r.job = job ∧ r.form = form)

end Study
end Title

/-! ## 観察できる情報から答えが一意に決まるか -/

namespace Title
namespace Question

variable {S V A : Type}

/-- 見えている情報が同じなら、求める答えも同じになるという条件。 -/
def Resolves (world : List S) (sees : S → V) (answer : S → A) : Prop :=
  ∀ x ∈ world, ∀ y ∈ world, sees x = sees y → answer x = answer y

def check [DecidableEq V] [DecidableEq A] (world : List S) (sees : S → V)
    (answer : S → A) : Bool :=
  world.all fun x => world.all fun y => decide (sees x = sees y → answer x = answer y)

/-- 同じ観察値を持つ最初の候補の答えを返す。一意性は check で別に検査する。 -/
def lookup [DecidableEq V] (world : List S) (sees : S → V)
    (answer : S → A) (v : V) : Option A :=
  (world.find? (fun s => decide (sees s = v))).map answer

end Question
end Title

/-! ## 話題の移行と各時点の前提知識 -/

namespace Discourse

inductive Start where
  | context | subject | purpose | literature | caseStudy | problem | roadmap
  deriving DecidableEq, Repr, Inhabited

inductive Relation where
  | narrow | explain | contrast | ground | consequence | plan | parallel
  deriving DecidableEq, Repr, Inhabited

inductive Fact where
  | meaning (term : String)
  | abbreviation (short full : String)
  | criterion (task : String)
  deriving DecidableEq, Repr, Inhabited

structure Context where
  topic : String
  known : List Fact := []
  deriving DecidableEq, Repr, Inhabited

structure Transition where
  source : String
  via : Relation
  reason : String
  deriving DecidableEq, Repr, Inhabited

/-- needs は各箇所を読む前に必要な知識、adds はその箇所を読んで得る知識を表す。 -/
structure Step where
  cue : String
  topic : String
  change : Option Transition := none
  needs : List Fact := []
  adds : List Fact := []
  deriving DecidableEq, Repr, Inhabited

def shortNeeds (a b : String) : List Fact :=
  [.meaning b, .abbreviation a b]

/-- 話題を変えるときには、直前の話題と移行の理由の両方を求める。 -/
def Step.linked (s : Step) (prev : String) : Bool :=
  match s.change with
  | none => s.topic == prev
  | some t => t.source == prev && !t.reason.trimJP.isEmpty

def Step.ready (s : Step) (c : Context) : Bool :=
  !s.cue.trimJP.isEmpty && !s.topic.trimJP.isEmpty && s.linked c.topic &&
  s.needs.all (fun n => decide (n ∈ c.known))

def advance (c : Context) (s : Step) : Context :=
  ⟨s.topic, s.adds ++ c.known⟩

def run (c : Context) : List Step → Bool
  | [] => true
  | s :: rest => s.ready c && run (advance c s) rest

def after (c : Context) (xs : List Step) : Context := xs.foldl advance c

structure Scope where
  title : String
  focus : String
  goals : List Fact
  deriving Repr, DecidableEq, Inhabited

/-- 読み進められること、最後に主題に戻ること、各目標が本文で扱われることを確認する。 -/
def complete (b : Scope) (c : Context) (xs : List Step) : Bool :=
  !b.title.trimJP.isEmpty && !xs.isEmpty && run c xs &&
  (after c xs).topic == b.focus &&
  b.goals.all (fun g => xs.any (fun s => decide (g ∈ s.adds)))

end Discourse

/-! ## 説明が欠けている前提の抽出 -/

namespace Discourse

def structureOK (previous : String) : List Step → Bool
  | [] => true
  | s :: rest =>
    !s.cue.trimJP.isEmpty && !s.topic.trimJP.isEmpty &&
    s.linked previous && structureOK s.topic rest

def assumptions : List Step → List Fact
  | [] => []
  | s :: rest => s.needs ++ (assumptions rest).filter fun f => decide (f ∉ s.adds)

def uniqueFacts : List Fact → List Fact
  | [] => []
  | f :: xs => if f ∈ xs then uniqueFacts xs else f :: uniqueFacts xs

/-- 本文で必要になる時点までに、読者が得られない前提を重複なく返す。 -/
def missing (c : Context) (xs : List Step) : List Fact :=
  uniqueFacts ((assumptions xs).filter fun f => decide (f ∉ c.known))

def supply (c : Context) (more : List Fact) : Context := ⟨c.topic, more ++ c.known⟩

end Discourse

/-! ## 初出の用語、意味、略称の対応 -/

namespace Gloss
open Discourse

inductive Part where
  | mention (term : String)
  | meaning (term : String)
  | pairing (short full : String)
  | requireMeaning (term : String)
  | useShort (short full : String)
  deriving DecidableEq, Repr, Inhabited

def mentions : Part → List String
  | .mention f => [f]
  | .pairing _ f => [f]
  | _ => []

def step (p : Part) : Step :=
  match p with
  | .mention f => ⟨f,"語",none,[],[]⟩
  | .meaning f => ⟨f,"語",none,[],[.meaning f]⟩
  | .pairing a b => ⟨a,"語",none,[],[.abbreviation a b]⟩
  | .requireMeaning f => ⟨f,"語",none,[.meaning f],[]⟩
  | .useShort a b => ⟨a,"語",none,shortNeeds a b,[]⟩

/-- 段落で初めて示す語には段落内で意味を補い、その意味や略称を使う時点までに必要な説明を済ませる。 -/
def localCheck (known : List Fact) (paragraph : List Part) : Bool :=
  let c : Context := ⟨"語",known⟩
  let ss := paragraph.map step
  run c ss &&
  (paragraph.flatMap mentions).all (fun w =>
      !w.trimJP.isEmpty && decide (Fact.meaning w ∈ (after c ss).known))

end Gloss

/-! ## 指示対象が一つに定まる表現の選択 -/

namespace Reference
open Discourse

variable {α : Type} [DecidableEq α]

/-- 条件を満たす候補があり、そのどれもが意図した対象を指すことを確認する。 -/
def clear (context : List α) (target : α) (fits : α → Bool) : Bool :=
  decide (target ∈ context) && fits target &&
    context.all fun x => !fits x || x == target

structure Phrase (α : Type) where
  words : String
  needs : List Fact
  fits : α → Bool

def eligible (xs : List α) (a : α) (known : List Fact) (e : Phrase α) : Bool :=
  !e.words.trimJP.isEmpty && e.needs.all (fun f => decide (f ∈ known)) && clear xs a e.fits

def select (xs : List α) (a : α) (known : List Fact) (candidates : List (Phrase α)) :=
  candidates.find? (eligible xs a known)

def render (xs : List α) (a : α) (known : List Fact) (choices : List (Phrase α)) :=
  (select xs a known choices).map (·.words)

end Reference

/-! ## 提示した問いと後続の回答 -/

namespace Forward
open Discourse

structure Passage where
  part : Step
  asks : List String := []
  answers : List String := []
  deriving Repr, Inhabited, DecidableEq

def flip (p : Passage) : Step :=
  ⟨p.part.cue,"問い",none,p.asks.map Fact.criterion,p.answers.map Fact.criterion⟩

def empty : Context := ⟨"問い",[]⟩

/-- 各問いに対応する回答が、その問いより後に少なくとも一度現れることを求める。 -/
def answered (xs : List Passage) : Bool := run empty (xs.reverse.map flip)

def openQuestions (xs : List Passage) : List Fact := missing empty (xs.reverse.map flip)

def checks (b : Scope) (reader : Context) (xs : List Passage) : Bool :=
  complete b reader (xs.map Passage.part) && answered xs

end Forward

/-! ## 目的を支える理由の有無 -/

namespace Motivation
open Forward Discourse

structure Statement where
  text : Passage
  warrants : List Fact := []
  deriving Repr, DecidableEq, Inhabited

def supported (xs : List Statement) : Bool :=
  xs.all fun s => s.warrants.all fun g => xs.any fun t => decide (g ∈ t.text.part.adds)

def valid (title : Scope) (reader : Context) (xs : List Statement) : Bool :=
  checks title reader (xs.map Statement.text) && supported xs

end Motivation

/-! ## 論文の題名における中心概念と着眼点 -/

namespace Doctoral
open Discourse

inductive Frame where
  | means | paired | domain | purpose | property | comparison | relation
  deriving Repr, DecidableEq, Inhabited

structure Framing where
  frame : Frame
  core : String
  angle : String
  deriving Repr, DecidableEq, Inhabited

def Framing.distinct (n : Framing) : Bool :=
  n.core.trimJP != "" && n.angle.trimJP != "" && n.core.trimJP != n.angle.trimJP

def Framing.offer (n : Framing) : Option String :=
  if n.distinct then
    let a := n.core.trimJP
    let b := n.angle.trimJP
    some <| match n.frame with
      | .means => b ++ "を用いた" ++ a
      | .paired => a ++ "と" ++ b
      | .domain => b ++ "における" ++ a
      | .purpose => b ++ "のための" ++ a
      | .property => b ++ "の" ++ a
      | .comparison => a ++ "と" ++ b ++ "の比較"
      | .relation => a ++ "と" ++ b ++ "の関係"
  else none

/-- 題名を構成する二つの概念が、どちらも本文の範囲内にある場合だけ候補を返す。 -/
def headline (n : Framing) (covered : List String) : Option String :=
  if n.core ∈ covered ∧ n.angle ∈ covered then n.offer else none

structure Observation where
  id : String
  framing : Framing
  entry : Start
  relation : Relation
  first : Nat
  next : Nat
  ending : Nat
  pages : Nat
  titleInFirst : Nat
  titleInShort : Nat
  titleInLong : Nat
  sharedNear : Nat
  unionNear : Nat
  sharedFar : Nat
  unionFar : Nat
  deriving Repr, Inhabited

def sound (r : Observation) : Bool :=
  0 < r.first && r.first < r.next && r.next < r.ending && r.ending ≤ r.pages &&
  0 < r.unionNear && 0 < r.unionFar && r.sharedNear ≤ r.unionNear && r.sharedFar ≤ r.unionFar

def moreLocal (r : Observation) : Bool := r.sharedNear * r.unionFar > r.sharedFar * r.unionNear

def relations (rows : List Observation) : List Nat :=
  [Relation.narrow,.explain,.contrast,.ground,.consequence,.plan,.parallel].map fun q =>
    rows.countP (·.relation == q)

def entries (rows : List Observation) : List Nat :=
  [Start.context,.subject,.purpose,.literature,.caseStudy,.problem,.roadmap].map fun q =>
    rows.countP (·.entry == q)

def frames (rows : List Observation) : List Nat :=
  [Frame.means,.paired,.domain,.purpose,.property,.comparison,.relation].map fun q =>
    rows.countP (·.framing.frame == q)

end Doctoral

/-! ## 論文の題名の末尾表現 -/

namespace Doctoral.Pool

structure Item where
  name : String
  deriving Inhabited, Repr

def conventional (x : Item) := "に関する研究".toList.reverse.isPrefixOf x.name.toList.reverse

def suffixResearch (x : Item) := "研究".toList.reverse.isPrefixOf x.name.toList.reverse

def counts (xs : List Item) := [xs.length, xs.countP conventional, xs.countP suffixResearch]

end Doctoral.Pool

/-! ## 題名と本文に現れる二つの語句の順序 -/

namespace Doctoral
namespace PhraseOrder

structure Pair where
  obs : Observation
  coreTitle : Nat
  angleTitle : Nat
  coreBody : Nat
  angleBody : Nat
  repeatedInTitle : Bool
  deriving Repr, Inhabited

inductive Outcome where
  | repeated | missing | sameOrder | reversed
  deriving Repr, Inhabited, DecidableEq

/-- 本文中の位置は 1 から数え、0 は該当する語句が見つからない場合に用いる。 -/
def comparePair (p : Pair) : Outcome :=
  if p.repeatedInTitle then .repeated
  else if p.coreBody == 0 || p.angleBody == 0 then .missing
  else if (p.coreTitle < p.angleTitle) ↔ (p.coreBody < p.angleBody) then .sameOrder
  else .reversed

def tally (xs : List Pair) : List Nat :=
  [Outcome.repeated,.missing,.sameOrder,.reversed].map fun q => xs.countP (fun p => comparePair p == q)

def swap (p : Pair) : Pair := { p with
  coreTitle := p.angleTitle, angleTitle := p.coreTitle
  coreBody := p.angleBody, angleBody := p.coreBody }

def ofFrame (a : Frame) (xs : List Pair) := xs.filter fun t => t.obs.framing.frame == a

end PhraseOrder
end Doctoral

/-! ## 話題の移り方と初出語の説明順 -/

namespace Doctoral.Reading

inductive Turn where
  | forecast | subject | own | pointer | chart
  deriving Repr, DecidableEq, Inhabited

structure Point where
  source : String
  next : Turn
  close : Turn
  linkedNext : Nat
  linkedClose : Nat
  uniqueStart : Bool
  uniqueLate : Bool
  uniqueClose : Bool
  deriving Inhabited, Repr

def turns (s : Point → Turn) (points : List Point) : List Nat :=
  [Turn.forecast,.subject,.own,.pointer,.chart].map fun t => points.countP (fun r => s r == t)

inductive Trigger where
  | definition | naming | short
  deriving Repr, DecidableEq, Inhabited

inductive Reading where
  | wordFirst | meaningFirst | alternate | nameOnly | notation | other
  deriving Repr, DecidableEq, Inhabited

structure Hit where
  source : String
  query : Trigger
  category : Reading
  pair : Bool
  duplicate : Bool
  term : String
  position : Nat
  first : Nat
  deriving Inhabited, Repr

def counts (xs : List Hit) : List Nat :=
  [Reading.wordFirst,.meaningFirst,.alternate,.nameOnly,.notation,.other].map fun t =>
    xs.countP (fun h => h.category == t)

def semantic (h : Hit) : Bool := h.category == .wordFirst || h.category == .meaningFirst

end Doctoral.Reading

/-! ## 章の切り替わりにおける予告と話題の継続 -/

namespace Doctoral.Supplement
open Doctoral.Reading Discourse

inductive Place where
  | heading | reprintedTitle | footnote | list | purpose | prose
  deriving Repr, DecidableEq

structure Mention where
  hit : Hit
  atFirst : Place
  firstPage : Nat
  chosenPage : Nat
  deriving Repr

inductive Lead where
  | particular | group | namesOnly | unconfirmed
  deriving Repr, DecidableEq

inductive FunctionHere where
  | narrow | explain | contrast | ground | consequence | plan | parallel | shift | answer | missing
  deriving Repr, DecidableEq

inductive Echo where
  | subject | writing | general | date | noneFound | noContext
  deriving Repr, DecidableEq

structure Boundary where
  doc : Observation
  turning : Point
  before : Lead
  announced : Nat
  simpleSearch : Bool
  page : Nat
  task : FunctionHere
  openingAgain : Bool
  shared : Nat
  earlierLength : Nat
  earlierHits : Nat
  deriving Repr

structure ReturnTo where
  boundary : Boundary
  echo : Echo
  hitNear : Nat
  hitFar : Nat
  tied : Nat
  above : Nat
  deriving Repr

def inRange (leadingPages leadingChars : Nat) (b : Boundary) :=
  b.doc.id == b.turning.source &&
  (if b.before == .unconfirmed then b.announced == 0
   else b.doc.first ≤ b.announced && b.announced < b.doc.next) &&
  (if b.task == .missing then b.page == 0
   else b.doc.first ≤ b.page && b.page < b.doc.first + leadingPages && b.page < b.doc.next) &&
  (if b.openingAgain then b.shared == b.doc.sharedNear else true) &&
  b.earlierLength ≤ leadingChars

def onPage (r : Mention) := r.firstPage == r.chosenPage

def far (distance : Nat) (r : Mention) := decide (r.hit.first + distance ≤ r.hit.position)

def advanceCounts (xs : List Boundary) : List Nat :=
    [Lead.particular,.group,.namesOnly,.unconfirmed].map fun c => xs.countP (·.before == c)

def byTask (xs : List Boundary) :=
  [FunctionHere.narrow,.explain,.consequence,.contrast,.ground,.parallel,.plan,.shift,.answer].map
    (fun t => xs.countP (·.task == t))

def unique (x : ReturnTo) := x.tied == 0 && x.above == 0

end Doctoral.Supplement

/-! ## 見出しの階層と主題の識別 -/

namespace Doctoral.Headings
open Supplement

inductive Label where
  | functionOnly | topic | border
  deriving Repr, DecidableEq, Inhabited

structure Node where
  wording : String
  kind : Label
  deriving Repr, DecidableEq, Inhabited

abbrev Path := List Node

structure Places where
  reading : Boundary
  initial : Path
  later : Path
  closing : Path
  deriving Repr

def text (p : Path) := p.map Node.wording

def last (p : Path) := (text p).getLast?

def topic (p : Path) := p.any (·.kind == .topic)

def near (p : Path) := p.getLast?.any (·.kind == .topic)

def count (xs : List Path) :=
  [xs.length, xs.flatten.length, xs.countP (·.length > 1), xs.countP near, xs.countP topic]

def pairs {α : Type} (same : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: rest => rest.countP (same x) + pairs same rest

def byEnd (xs : List Path) := pairs (fun p q => last p == last q) xs

def byAll (xs : List Path) := pairs (fun p q => text p == text q) xs

def pre (p : Places) := p.reading.before == .particular

def pointsAhead (p : Places) := pre p || topic p.later

end Doctoral.Headings

/-! ## 目的の前後に示された課題と利点 -/

namespace Doctoral.Aims

inductive Job where
  | aim | action | outline | other | heading | absent
  deriving Repr, DecidableEq

inductive Reason where
  | unavailable | noneMarked | gap | benefit
  deriving Repr, DecidableEq

def Reason.shows (c : Reason) := c == .gap || c == .benefit

structure Window where
  doc : Observation
  job : Job
  page : Nat
  left2 : Reason
  left1 : Reason
  atPoint : Reason
  right1 : Reason
  right2 : Reason
  deriving Repr

def Window.used (w : Window) := w.job == .aim || w.job == .action

def Window.both (w : Window) := w.left2 != .unavailable && w.right2 != .unavailable

def Window.clean (w : Window) : Bool :=
  (if w.job == .absent then w.page == 0 else w.doc.first ≤ w.page && w.page < w.doc.next) &&
  (if w.used then w.atPoint != .unavailable &&
     (w.left1 != .unavailable || w.left2 == .unavailable) &&
     (w.right1 != .unavailable || w.right2 == .unavailable)
   else [w.left2,w.left1,w.atPoint,w.right1,w.right2].all (· == .unavailable))

def marked (pred : Reason → Bool) (wide : Bool) (w : Window) : Bool × Bool × Bool :=
  (pred w.left1 || wide && pred w.left2, pred w.atPoint, pred w.right1 || wide && pred w.right2)

def found (p : Bool × Bool × Bool) : Bool := p.1 || p.2.1 || p.2.2

end Doctoral.Aims

/-! ## 語句の出現、意味の一致、周辺の説明 -/

namespace Doctoral.Usage
open PhraseOrder

inductive Sense where
  | same | different | uncertain | absent
  deriving Repr, Inhabited, DecidableEq

structure Occurrence where
  sense : Sense
  outside : Bool
  page : Nat
  deriving Repr, Inhabited

structure Use where
  pair : Pair
  core : Occurrence
  angle : Occurrence
  deriving Repr, Inhabited

def checkPlace (d : Observation) (pos : Nat) (x : Occurrence) : Bool :=
  if pos == 0 then x.sense == .absent && !x.outside && x.page == 0
  else x.sense != .absent && d.first ≤ x.page && x.page < d.next

def align (u : Use) : Bool :=
  checkPlace u.pair.obs u.pair.coreBody u.core && checkPlace u.pair.obs u.pair.angleBody u.angle

def including (x : Occurrence) : Bool := x.sense == .same || x.sense == .uncertain

def definite (x : Occurrence) : Bool := x.sense == .same

def inText (x : Occurrence) : Bool := definite x && !x.outside

def recount (xs : List Use) (q : Occurrence → Bool) : List Nat :=
  let ids := (xs.filter fun x => q x.core && q x.angle).map Use.pair
  [Outcome.sameOrder, .reversed].map fun z => ids.countP fun p => comparePair p == z

def table (xs : List Use) : List (List Nat) :=
  [recount xs (fun _ => true),recount xs including,recount xs definite,recount xs inText]

inductive Kind where
  | unseen | named | described | borderline
  deriving Repr, DecidableEq

structure Reading where
  literal : Nat
  kind : Kind
  found : Nat
  explanation : Nat
  deriving Repr

def Reading.sound (x : Reading) (length : Nat) : Bool :=
  x.literal ≤ length && x.found ≤ length && x.explanation ≤ length &&
  (if x.kind == .unseen then x.found == 0 else 0 < x.found) &&
  (if x.kind == .described then 0 < x.found && x.found ≤ x.explanation else x.explanation == 0)

structure Information where
  use : Bool
  description : Bool
  constraintHere : Bool
  deriving Repr

inductive Standalone where
  | named | depends | other
  deriving Repr, DecidableEq

structure Passage where
  doc : Observation
  firstPage : Nat
  before : Option Information
  current : Information
  next : Information
  byItself : Standalone
  referencePage : Nat
  deriving Repr

def around (p : Passage) : List Information := p.before.toList ++ [p.current,p.next]

def supplied (p : Passage) (f : Information → Bool) := (around p).any f

def fromOne (p : Passage) := p.byItself == .named

def hasUse (p : Passage) := supplied p Information.use

def hasDetail (p : Passage) := supplied p Information.description

def hasReason (p : Passage) := supplied p Information.constraintHere

def valid (p : Passage) : Bool :=
  p.doc.first ≤ p.firstPage && p.firstPage < p.doc.next &&
  (p.current.use == (p.byItself != .other)) &&
  (if hasDetail p then p.referencePage == 0
    else p.doc.first ≤ p.referencePage && p.referencePage ≤ p.doc.pages)

end Doctoral.Usage

/-! ## 指定範囲での語句の順序と補足説明 -/

namespace Doctoral.Replication
open Usage

inductive Sense where
  | topic | uncertain | outside | another | missing
  deriving Inhabited, DecidableEq, Repr

structure Hit where
  text : String
  start : Nat
  deriving Inhabited, Repr, DecidableEq

def Hit.inside (h : Hit) (n : Nat) : Bool :=
  decide (0 < h.start ∧ h.start + h.text.length ≤ n+1)

def Hit.valid (h : Hit) (size : Nat) : Bool :=
  !h.text.isEmpty && (h.start == 0 || h.inside size)

inductive Result where
  | early | late | methodOnly | objectOnly | neither
  deriving Repr, DecidableEq

def compareAt (a b : Hit) (n : Nat) : Result :=
  match a.inside n, b.inside n with
  | true,true => if a.start < b.start then .early else .late
  | true,false => .methodOnly
  | false,true => .objectOnly
  | false,false => .neither

structure Record where
  id : String
  title : String
  page : Nat
  a : Hit
  b : Hit
  subA : Hit
  subB : Hit
  sa : Sense
  sb : Sense

  before : Option Information
  current : Option Information
  following : Option Information
  deriving Repr, Inhabited

def ok (r : Record) (size limit : Nat) : Bool :=
  limit ≤ size &&
  [r.a,r.b,r.subA,r.subB].all (·.valid size) &&
  ((r.sa != .missing) == r.a.inside limit) && ((r.sb != .missing) == r.b.inside limit) &&
  (r.current.isSome == (r.sa == .topic || r.sa == .uncertain)) &&
  (r.current.isSome == r.following.isSome) &&
  (r.a.start == 0 || r.b.start == 0 || r.a.start != r.b.start) &&
  (r.subA.start == 0 || r.subB.start == 0 || r.subA.start != r.subB.start)

def two (r : Record) := r.sa == .topic && r.sb == .topic

def order (r : Record) (n : Nat) (brief : Bool) : Result :=
  if brief then compareAt r.subA r.subB n else compareAt r.a r.b n

def tally (rs : List Record) (n : Nat) (brief := false) :=
  [Result.early,.late,.methodOnly,.objectOnly,.neither].map fun z =>
    rs.countP fun r => order r n brief == z

def inThree (r : Record) (f : Information → Bool) : Bool :=
  r.before.any f || r.current.any f || r.following.any f

def counts (rs : List Record) : List Nat :=
  [rs.length,rs.countP (fun r => inThree r Information.use),
   rs.countP (fun r => inThree r Information.description),
   rs.countP (fun r => inThree r Information.constraintHere)]

def chosen (rs : List Record) := rs.filter (·.sa == .topic)

end Doctoral.Replication

/-! ## 読み手の作業に必要な用途、詳細、条件 -/

namespace Doctoral.Method
open Usage

inductive Question where
  | use | detail | condition
  deriving Repr, DecidableEq

def addresses (q : Question) (x : Information) : Bool :=
  match q with
  | .use => x.use
  | .detail => x.description
  | .condition => x.constraintHere

def available (prior : List Question) (text : List Information) (q : Question) : Bool :=
  decide (q ∈ prior) || text.any (addresses q)

/-- 読み手の予備知識や本文の説明でまだ答えられない問いを返す。 -/
def needed (prior : List Question) (text : List Information) (task : List Question) :=
  task.filter (fun q => !(available prior text q))

def window (x : Replication.Record) :=
  x.before.toList ++ x.current.toList ++ x.following.toList

def joint (cases : List (List Information)) : List Nat :=
  [(true,true),(true,false),(false,true),(false,false)].map fun v =>
    cases.countP (fun xs => (available [] xs .use, available [] xs .detail) == v)

def moment (x : Replication.Record) := x.before.toList ++ x.current.toList

end Doctoral.Method

/-! ## 前提の追加、参照、失効 -/

namespace Revision
namespace Trace

/-- 読む前に必要な情報、読むことで得る情報、そこで失効する情報を分けて記録する。 -/
structure Event (α : Type) where
  needs : List α := []
  adds : List α := []
  retires : List α := []
  deriving Repr, DecidableEq, Inhabited

variable {α : Type} [DecidableEq α]

/-- 失効する情報を取り除いてから、新しく得た情報を加える。 -/
def advance (known : List α) (x : Event α) :=
  x.adds ++ known.filter (fun t => decide (t ∉ x.retires))

def after (known : List α) (text : List (Event α)) := text.foldl advance known

def valid (known : List α) : List (Event α) → Bool
  | [] => true
  | x :: xs => x.needs.all (fun t => decide (t ∈ known)) && valid (advance known x) xs

def liftStep (x : Discourse.Step) : Event Discourse.Fact := ⟨x.needs,x.adds,[]⟩

structure Key where
  reader : String
  object : String
  aspect : String
  deriving DecidableEq, Repr, Inhabited

def answer (x : α) : Event α := ⟨[],[x],[]⟩

def require (x : α) : Event α := ⟨[x],[],[]⟩

def invalidate (x : α) : Event α := ⟨[],[],[x]⟩

end Trace
end Revision

/-! ## 読了時の目標から必要な前提を逆算する -/

namespace Revision
namespace Plan
open Trace

variable {α : Type} [DecidableEq α]

structure Need (α : Type) where
  possible : Bool
  prior : List α
  deriving DecidableEq, Repr

/-- 読了時の目標から逆にたどり、達成可能性と読み始めに必要な知識を求める。 -/
def backward (goals : List α) : List (Event α) → Need α
  | [] => ⟨true,goals⟩
  | x :: xs =>
    let d := backward goals xs
    let keep := d.prior.filter fun t => decide (t ∉ x.adds)
    ⟨d.possible && keep.all (fun t => decide (t ∉ x.retires)), x.needs ++ keep⟩

/-- 各段階で前提がそろい、読み終わった時点で目標を満たすかを調べる。 -/
def meets (before goals : List α) (xs : List (Event α)) :=
  valid before xs && goals.all fun t => decide (t ∈ Trace.after before xs)

end Plan
end Revision

/-! ## 判定の一致、不一致、保留 -/

namespace Revision
namespace Decision

variable {S A : Type} [DecidableEq A]

inductive Outcome where
  | silent | same | differs
  deriving Repr, DecidableEq

/-- 答えを出せない場合を、正解と異なる答えを出した場合から区別する。 -/
def compareOne (p : S → Option A) (truth : S → A) (s : S) : Outcome :=
  match p s with
  | none => .silent
  | some a => if a = truth s then .same else .differs

def tallies (ys : List Outcome) : Nat × Nat × Nat :=
  (ys.count .same, ys.count .differs, ys.count .silent)

end Decision
end Revision

/-! ## 根拠の範囲と判定結果の照合 -/

namespace Revision.Evidence
open Revision.Decision

inductive Kind where
  | number | observation | reader
  deriving DecidableEq, Repr

inductive Source where
  | constructed | exercise | workLog
  deriving DecidableEq, Repr

/-- 観測対象を識別する情報の型を呼び出し側で決める。 -/
structure Scope (I : Type) where
  source : Source
  kind : Kind
  observations : List I
  deriving DecidableEq, Repr

structure Line (I R : Type) where
  scope : Scope I
  criterion : R
  agreement : Nat
  mismatch : Nat
  undecided : Nat
  deriving DecidableEq, Repr

/-- 同じ観測対象に複数の判定規則を適用できるよう、正解と規則を分けて渡す。 -/
structure Trial (S I R A : Type) where
  source : Source
  kind : Kind
  rows : List S
  identify : S → I
  truth : S → A
  reads : R → S → Option A

variable {S I R A : Type}

def scopeOf (t : Trial S I R A) : Scope I :=
  ⟨t.source, t.kind, t.rows.map t.identify⟩

def reordered {α : Type} [DecidableEq α] (a b : List α) : Bool :=
  decide (List.Perm a b ∧ a ≠ b)

variable [DecidableEq A]

def computed (t : Trial S I R A) (rule : R) : Line I R :=
  let counts := tallies (t.rows.map (compareOne (t.reads rule) t.truth))
  ⟨scopeOf t, rule, counts.1, counts.2.1, counts.2.2⟩

def observes (t : Trial S I R A) (rules : List R) : List (Line I R) :=
  rules.map (computed t)

variable [DecidableEq I] [DecidableEq R]

def supported (t : Trial S I R A) (claim : Line I R) : Bool :=
  decide (computed t claim.criterion = claim)

/-- 同じ範囲の観測を異なる規則で判定し、双方が全件に答えた場合に比較する。 -/
def contrast (t : Trial S I R A) (a b : Line I R) : Bool :=
  supported t a && supported t b && a.criterion != b.criterion &&
    a.undecided == 0 && b.undecided == 0

def improves (t : Trial S I R A) (earlier later : R) : Bool :=
  let a := computed t earlier
  let b := computed t later
  contrast t a b && b.mismatch < a.mismatch

end Revision.Evidence

/-! ## 本文の位置、問いへの回答、説明の欠落 -/

namespace Revision
namespace Article
open Trace

structure Mark where
  page : Nat
  start : Nat
  stop : Nat
  extract : String
  deriving DecidableEq, Repr, Inhabited

def Mark.correct (a : Mark) : Bool :=
  a.page > 0 && a.start < a.stop && a.start + a.extract.length == a.stop

def earlier (a b : Mark) : Bool :=
  (a.page < b.page) || (a.page == b.page && a.stop ≤ b.start)

def arranged : List Mark → Bool
  | [] => true
  | m :: ms => m.correct && ms.all (earlier m) && arranged ms

structure Note where
  mark : Mark
  step : Event Key
  asks : List String := []
  answers : List String := []
  deriving DecidableEq, Repr, Inhabited

def Note.fwd (x : Note) : Forward.Passage :=
  ⟨⟨x.mark.extract,"本文",none,[],[]⟩,x.asks,x.answers⟩

def checked (reader goal : List Key) (nodes : List Note) : Bool :=
  arranged (nodes.map Note.mark) &&
  Forward.answered (nodes.map Note.fwd) &&
  Plan.meets reader goal (nodes.map Note.step)

def eraseAt {α : Type} (ls : List α) (i : Nat) := ls.take i ++ ls.drop (i+1)

/-- それぞれの注釈を一つずつ取り除いたときに検査を通らなくなる位置を 0 始まりで返す。 -/
def losses (reader goals : List Key) (nodes : List Note) :=
  (List.range nodes.length).filter fun j => !checked reader goals (eraseAt nodes j)

structure Term where
  mark : Mark
  part : Gloss.Part
  deriving Inhabited, Repr

def explained (known : List Discourse.Fact) (text : List Term) :=
  arranged (text.map Term.mark) && Gloss.localCheck known (text.map Term.part)

structure Sample where
  key : String
  parts : List (Mark × Writing.Move)
  pattern : Writing.Pattern
  deriving Repr, Inhabited

def Sample.valid (s : Sample) :=
  s.key == s.pattern.key && arranged (s.parts.map Prod.fst) &&
  decide (s.parts.map Prod.snd = s.pattern.shape)

end Article
end Revision

/-! ## 例の位置と役割、段落間で共通する語の比較 -/

namespace Revision
namespace Findings

inductive Position where
  | initial | medial | brackets | other | absent
  deriving DecidableEq, Repr

inductive FunctionOfExample where
  | items | how | prior | apply | limit | contrast | other | absent
  deriving DecidableEq, Repr

structure Paper where
  id : String
  n : Nat
  page : Nat
  pos : Position
  role : FunctionOfExample
  shared : Nat
  filtered : Nat
  otherTitle : Nat
  filteredOther : Nat
  deriving DecidableEq, Repr

def consistent (x : Paper) (others : Nat) : Bool :=
  (x.pos == .absent) == (x.role == .absent) &&
  (x.pos == .absent) == (x.n == 0) && (x.pos == .absent) == (x.page == 0) &&
  (x.pos == .other) == (x.role == .other) &&
  x.filtered ≤ x.shared && x.filteredOther ≤ x.otherTitle && x.otherTitle ≤ others

def among (ys : List Paper) (f : Paper → Bool) := (ys.filter f).length

/-- 段落間の関係。N は限定、E は詳述、T は対照、B は根拠、K は帰結、M は展開、A は併記、J は観点の移動、Q は問いへの応答を表す。 -/
inductive LinkKind where
  | N | E | T | B | K | M | A | J | Q
  deriving Repr, DecidableEq

structure Boundary where
  id : String
  words : Nat
  nouns : Nat
  grams : Nat
  link : LinkKind
  deriving Repr, DecidableEq

def counts (x : Boundary) := (x.words,x.nouns,x.grams)

def sides (xs : List Boundary) :=
  (xs.length,(xs.filter (·.words == 0)).length,(xs.filter (·.nouns == 0)).length,
    (xs.filter (·.grams == 0)).length)

structure Matched where
  key : String
  kind : LinkKind
  sameKind : Nat
  target : Nat
  reference : Nat
  deriving DecidableEq, Repr

def collect (q : List Matched) :=
  ((q.map Matched.sameKind).sum,(q.map Matched.target).sum,(q.map Matched.reference).sum)

def fits (papers : List Boundary) (r : Matched) : Bool :=
  r.sameKind == (papers.filter (·.link == r.kind)).length &&
  r.target ≤ r.sameKind && r.reference ≤ r.sameKind

def aligned (papers ys : List Boundary) (q : List Matched) :=
  (ys.map fun y => (y.id,y.link)) == (q.map fun r => (r.key,r.kind)) && q.all (fits papers)

end Findings
end Revision

/-! ## 原稿の推敲に使う判定規則 -/

namespace Review
open Discourse

/-- 各規則は、対象の箇所で読み取れることと、そこに求める内容を指定する。 -/
inductive Rule where
  | definition (term : String) (known : List String)
  | referent (target : String) (candidates : List String)
  | prerequisite (cue required : String) (known : List String)
  | assumptions (cue required : String) (known : List String)
  | connection (previous cue reason : String) (known : List String)
  | distinguish (cue expected : String) (readings : List String)
  | coverage (heading goal : String) (contents : List String)
  | answer (question : String) (answers : List String)
  | agreement (observed expected : String)
  deriving Repr, DecidableEq

def labels (xs : List String) : List Fact := xs.map Fact.criterion

def needs (cue required : String) : Step :=
  ⟨cue, "判断", none, [.criterion required], []⟩

def definition (term : String) (known : List String) : Bool :=
  Gloss.localCheck (known.map Fact.meaning) [.mention term, .requireMeaning term]

def referent (target : String) (candidates : List String) : Bool :=
  Reference.clear candidates target (fun _ => true)

/-- 同じ記述から得られる解釈が一つに定まるかを調べる。候補が空の場合は成立しない。 -/
def discriminate (cue : String) (readings : List String) : Bool :=
  !readings.isEmpty && Title.Question.check readings (fun _ => cue) id

def addresses (heading goal : String) (contents : List String) : Bool :=
  complete ⟨heading, "判断", [.criterion goal]⟩ ⟨"判断", []⟩
    [⟨heading, "判断", none, [], labels contents⟩]

def connected (previous cue reason : String) (known : List String) : Bool :=
  let first : Step := ⟨previous, "前提", none, [], labels known⟩
  let second : Step := { (needs cue reason) with change := some ⟨"前提", .ground, reason⟩ }
  run ⟨"前提", []⟩ [first, second]

def answers (question : String) (given : List String) : Bool :=
  let step := needs question question
  Forward.answered [⟨step, [question], []⟩, ⟨step, [], given⟩]

/-- 指定された規則を検査する。解釈と意図の一致も調べる場合は Apply.revised を用いる。 -/
def check : Rule → Bool
  | .definition t xs => definition t xs
  | .referent t xs => referent t xs
  | .prerequisite c t xs => (needs c t).ready ⟨"判断", labels xs⟩
  | .assumptions c t xs => (missing ⟨"判断", labels xs⟩ [needs c t]).isEmpty
  | .connection p c t xs => connected p c t xs
  | .distinguish c _ xs => discriminate c xs
  | .coverage h t xs => addresses h t xs
  | .answer q xs => answers q xs
  | .agreement observed expected => observed == expected

namespace Apply
open Revision Revision.Trace

inductive Test where
  | atUse | atEnd | distinguish | align
  deriving DecidableEq, Repr

def selection : Rule → Test
  | .definition .. | .prerequisite .. | .assumptions .. | .connection .. => .atUse
  | .coverage .. | .answer .. => .atEnd
  | .referent .. | .distinguish .. => .distinguish
  | .agreement .. => .align

/-- 候補があり、すべて同じ解釈を与える場合だけ、その解釈を返す。 -/
def reading {α : Type} [DecidableEq α] : List α → Option α
  | [] => none
  | h :: t => if t.all (fun v => decide (v = h)) then some h else none

def byUse (known : List String) (t : String) : Bool :=
  Plan.meets known [] [require t]

def byEnd (given : List String) (t : String) : Bool :=
  Plan.meets [] [t] [{ adds := given }]

def reference : Rule → String
  | .definition t _ | .referent t _ | .prerequisite _ t _ | .assumptions _ t _
  | .connection _ _ t _ | .distinguish _ t _ | .coverage _ t _ | .answer t _
  | .agreement _ t => t

def observed : Rule → Option String
  | .definition t xs | .prerequisite _ t xs | .assumptions _ t xs
  | .connection _ _ t xs => if byUse xs t then some t else none
  | .coverage _ t xs | .answer t xs => if byEnd xs t then some t else none
  | .referent _ xs | .distinguish _ _ xs => reading xs
  | .agreement actual _ => some actual

/-- 一意に読めるかどうかと、読み取った内容が意図に合うかどうかを区別する。 -/
def revised (rule : Rule) : Decision.Outcome :=
  Decision.compareOne observed reference rule

end Apply
end Review
