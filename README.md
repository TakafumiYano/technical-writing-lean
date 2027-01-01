# 技術文書の構成と推敲

[TechnicalWriting.lean](TechnicalWriting.lean) は、日本語の技術文書を読み手の立場から点検するための Lean 4 の定義集です。説明、手順、参照、指針、報告の5分野にわたる21の構成パターンを収録しています。

## 手順書の例

「ファイルを保存するには、［保存］をクリックします」と書くと、目的と操作は伝わります。保存が完了したかどうかは、どこを見れば分かるでしょうか。

> ファイルを保存するには、［保存］をクリックします。一覧にファイル名が表示されたら、保存は完了です。

この例では、後の一文が「確認」の役割を果たします。構成パターン [B2](TechnicalWriting.lean#L222-L223) は、目的、操作、確認がこの順に現れるかを調べるための型です。

## 実行方法

Lean 4.19.0 の標準ライブラリだけで動作します。Lean をインストールした環境で、リポジトリのディレクトリに移動し、次のコマンドで定義を検査できます。

```sh
lean TechnicalWriting.lean
```

macOS や Linux では、次の例をそのままターミナルで実行できます。

```sh
lean -o TechnicalWriting.olean TechnicalWriting.lean
LEAN_PATH=. lean --stdin <<'LEAN'
import TechnicalWriting
open Writing

#eval ordered Pattern.B2.shape [.goal, .action]
#eval ordered Pattern.B2.shape [.goal, .action, .check]
LEAN
```

最初の判定は `false`、次の判定は `true` です。`ordered` は途中に別の役割が入ることを許します。連続していることも求める場合は `adjacent` を使います。

## 定義の参照先

| 確認したいこと | 定義 |
|---|---|
| 用途に合う文章の組み立て方 | [Writing.Pattern.catalog](TechnicalWriting.lean#L205-L278) |
| 題名と本文の主題や範囲が一致するか | [Title.issues](TechnicalWriting.lean#L459-L505) |
| 必要な時点で読み手に欠けている前提は何か | [Discourse.missing](TechnicalWriting.lean#L930-L954) |
| 用語を使う時点で意味が分かるか | [Gloss.localCheck](TechnicalWriting.lean#L956-L990) |
| 指示語の候補が一つに絞れるか | [Reference.clear](TechnicalWriting.lean#L992-L1018) |
| 読み取れる内容と書き手の意図が一致するか | [Review.Apply.revised](TechnicalWriting.lean#L1972-L2013) |

文の役割、指示語が指す候補、読み手の予備知識などは、利用者が入力します。判定の対象は、その入力が指定した条件を満たすかどうかです。PDFの読み取り、文の役割の自動判定、ハイライトの追加はこのファイルの機能に含まれません。
