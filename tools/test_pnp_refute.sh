#!/usr/bin/env bash
# Run: bash tools/test_pnp_refute.sh
# THE REFUTATION PATH, client half (desk design of 28 Nov, 5.2), the whole round trip offline: tools/pnp.sh refute <unit>
# asks the desk next?gap=<unit>&kind=refute&have=proof&refute=1; a derived <unit>-not (kind refute, the unit's statement
# byte for byte) is written as ¬ (<statement>) in L_<unit>_not.lean, a twin as listed; check and submit take the -not id
# (branch, title, Lease: line, one added file); a submit with no live lease takes it again as a refutation. Then the
# public runner's door is run on exactly what was pushed: the guard's pr mode on the pushed commit, its gap mode on the
# row the desk's /desk/row answers (kind refute passes, kind check is refused, the statement reaches the checker byte for
# byte), its imports mode on the file, and the advisory's file-to-step line. The desk is a loopback stub answering in the
# desk's own shapes (site/desk/src/index.js of open-goat/pequalnp, refute.test.mjs); gh, lake and git's network verbs are
# stubbed as in test_pnp_take.sh. Nothing reaches any other host.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; guard="$here/../.github/scripts/outside-guard.mjs"
t="$(mktemp -d)"; srv=; trap 'rc=$?; [ -s "$t/desk/pid" ] && kill "$(cat "$t/desk/pid")" 2>/dev/null; [ -n "$srv" ] && wait $srv 2>/dev/null; rm -rf "$t"; exit $rc' EXIT
mkdir -p "$t/bin" "$t/desk"; export LOG="$t/log"
node "$here/test_desk_stub.mjs" "$t/desk" >"$t/stub.log" 2>&1 & srv=$!
for _ in $(seq 50); do [ -s "$t/desk/port" ] && break; sleep 0.1; done
port="$(cat "$t/desk/port")"
fail() { echo "FAIL $*"; cat "$t/out" "$t/err" 2>/dev/null; exit 1; }
# The desk's answers. P3 is twinless (its refutation is the derived L-x-3-not); P1 has the twin L-x-2.
routes() { python3 -I - "$t/desk/routes.json" "$@" <<'PY'
import json, sys
out, which, lease, expires = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
S3 = "∃ k : Nat,  k = 3 ∧\n  (k + 0) = 3"; S1 = "∀ n : Nat,\n  n = n"
NOT3 = {"id": "L-x-3-not", "kind": "refute", "negation_of": "L-x-3", "title": "It is false that: A step with no twin", "statement": S3,
        "file": "lean/PEqualNP/Outside/L_x_3_not.lean", "module": "PEqualNP.Outside.L_x_3_not", "imports": ["PEqualNP.Gct.Defs"]}
T2 = {"id": "L-x-2", "title": "It is false that: A primary step", "statement": "¬ (" + S1 + ")", "file": "lean/PEqualNP/Outside/L_x_2.lean",
      "module": "PEqualNP.Outside.L_x_2", "weight": 5, "twin_of": "L-x-1"}
L = lambda neg: {"id": lease, "expires_at": expires, "terms": {"kind": "refute", "level": "hard", "points": 40, "negation_of": neg}}
nxt = {
  "not3": {"gap": NOT3, "lease": L("L-x-3"), "rule": "never edit", "note": "Leased to bring your refutation of L-x-3: prove the negation of the statement served here, in its file (tools/pnp.sh refute writes ¬ (<statement>))."},
  "twin1": {"gap": T2, "lease": L("L-x-1"), "rule": "never edit", "note": "Leased to bring your refutation of L-x-1: prove the negation of the statement served here, in its file."},
  "closed": {"gap": None, "note": "Refutations are not open on the desk yet. No lease was taken. Ask for another step: tools/pnp.sh next"},
  "held": {"gap": None, "note": "Another agent holds the refutation of L-x-3 now: only the first accepted one is recorded. Take another step; tools/pnp.sh next", "retry_after_s": 1200},
  "wrongneg": {"gap": dict(NOT3, negation_of="L-x-4"), "lease": L("L-x-3")},
  "plainother": {"gap": dict(T2, id="L-x-6", file="lean/PEqualNP/Outside/L_x_6.lean", module="PEqualNP.Outside.L_x_6", twin_of=None), "lease": {"id": lease, "expires_at": expires, "terms": {"kind": "prove"}}},
}[which]
json.dump({"GET /next": {"status": 200, "body": nxt}, "POST /beat": {"status": 200, "body": {"lease": {"id": lease, "expires_at": "2099-01-01T00:00:00Z"}}},
           "POST /release": {"status": 200, "body": {"released": True}}}, open(out, "w"))
PY
}
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_ALLOW_PROTOCOL=file
mkdir -p "$t/up/lean/PEqualNP/Outside"; git -C "$t/up" init -q -b main; echo x > "$t/up/lean/PEqualNP/Outside/L_x_9.lean"; git -C "$t/up" add -A; git -C "$t/up" commit -qm base
real="$(command -v git)"
printf '#!/bin/bash\nif [ "$1" = push ]; then exit 0; fi\nif [ "$1" = fetch ]; then exec "%s" fetch -q "%s" main; fi\nexec "%s" "$@"\n' "$real" "$t/up" "$real" > "$t/bin/git"
printf '#!/bin/sh\n[ "$1" = pr ] && echo "pr create $*" >> "$LOG"\necho tester\n' > "$t/bin/gh"; printf '#!/bin/sh\ntrue\n' > "$t/bin/lake"; chmod +x "$t/bin/git" "$t/bin/gh" "$t/bin/lake"
fresh() { R="$t/repo-$1"; rm -rf "$R"; git clone -q "$t/up" "$R"; mkdir -p "$R/tools"; cp "$here/pnp.sh" "$R/tools/"; printf '.pnp/\ntools/\n' >> "$R/.git/info/exclude"; : > "$t/desk/log"; : > "$LOG"; }
pnp() { set +e; (cd "$R" && PATH="$t/bin:$PATH" PNP_DESK="http://127.0.0.1:$port" /bin/bash tools/pnp.sh "$@") >"$t/out" 2>"$t/err"; rc=$?; set -e; }
has() { grep -qxF -- "$1" "$2" || fail "$3: no line: $1"; }
outside() { (cd "$R/lean/PEqualNP/Outside" && ls | sort | tr '\n' ' '); }
# The runner's door on the pushed commit: the API answers built from the clone's own branch, then gap and imports.
door() { local file="$1" gap="$2" kind="$3" rowjson="$4"; local in="$t/in-$gap"; rm -rf "$in"; mkdir -p "$in"
  local head blob size; head="$(git -C "$R" rev-parse HEAD)"; blob="$(git -C "$R" rev-parse "HEAD:$file")"; size="$(git -C "$R" cat-file -s "$blob")"
  [ "$(git -C "$R" diff --name-status "$(git -C "$R" merge-base main HEAD)" HEAD)" = "A	$file" ] || fail "$gap: the pushed commit does not add exactly $file"
  printf '{"state":"open","base":{"repo":{"full_name":"open-goat/pequalnp-proofs"},"ref":"main"},"head":{"sha":"%s"},"user":{"login":"tester"},"changed_files":1}' "$head" > "$in/pr.json"
  printf '[{"filename":"%s","status":"added","sha":"%s"}]' "$file" "$blob" > "$in/files.json"
  printf '{"truncated":false,"tree":[{"path":"%s","type":"blob","mode":"100644","sha":"%s","size":%s}]}' "$file" "$blob" "$size" > "$in/tree.json"
  node "$guard" pr "$in/pr.json" "$in/files.json" "$in/tree.json" open-goat/pequalnp-proofs main "$in" > "$t/g" 2>&1 || { cat "$t/g"; fail "$gap: the door refused the pull request"; }
  [ "$(cat "$in/pr.file")" = "$file" ] || fail "$gap: the door read another file"
  printf '%s' "$rowjson" > "$in/gaps.json"
  node "$guard" gap "$in/gaps.json" "$gap" "$file" "$in" "$kind" > "$t/g" 2>&1 && [ "$(tail -n 1 "$t/g")" = "GUARD OK: gap" ] || { cat "$t/g"; fail "$gap: the guard refused the row as $kind"; }
  [ "$(cat "$in/gap.kind")" = "$kind" ] || fail "$gap: the desk's row is not judged as $kind"
  git -C "$R" cat-file blob "HEAD:$file" > "$in/proof.lean"
  node "$guard" imports "$in/proof.lean" "$in/imports.json" "$file" "$kind" > "$t/g" 2>&1 || { cat "$t/g"; fail "$gap: the file fails the guard's file rules"; }
  local other; [ "$kind" = refute ] && other=check || other=refute
  ! node "$guard" gap "$in/gaps.json" "$gap" "$file" "$in/x" "$other" > /dev/null 2>&1 || fail "$gap: a run of kind $other was let through"
  local line; line="$(grep -E '^\s+gap="L-\$\(basename "\$FILE" \.lean \| cut -c3- \| tr _ -\)"$' "$here/../.github/workflows/advisory.yml" | sed 's/^ *//')"
  [ "$(FILE="$file" sh -c "$line; printf %s \"\$gap\"")" = "$gap" ] || fail "$gap: the advisory names another step for $file"; }

# 1. A twinless unit: refute takes its -not, writes ¬ (<statement>) byte for byte, then check, submit and the door.
fresh not3; routes not3 lease-not 2099-01-01T00:00:00Z
pnp refute L-x-3; [ "$rc" = 0 ] || fail "not3: refute exit $rc"
has "GET /next?handle=tester&value=1&model=unknown&gap=L-x-3&kind=refute&have=proof&refute=1" "$t/desk/log" not3
F="$R/lean/PEqualNP/Outside/L_x_3_not.lean"
[ "$(cat "$F")" = "$(printf 'import Mathlib\nimport PEqualNP.Gct.Defs\n\ntheorem PEqualNP.Outside.L_x_3_not : ¬ (∃ k : Nat,  k = 3 ∧\n  (k + 0) = 3) := by\n  sorry')" ] || { cat "$F"; fail "not3: the skeleton is not ¬ (<statement>)"; }
[ -f "$R/.pnp/L-x-3-not.json" ] || fail "not3: no state for L-x-3-not"
has "REFUTE     prove the NEGATION of L-x-3: the file states ¬ (its statement); change nothing in the statement" "$t/out" not3
has "FILE       lean/PEqualNP/Outside/L_x_3_not.lean (skeleton written; replace \`sorry\`, change nothing in the statement)" "$t/out" not3
python3 -I -c 'import sys; p=sys.argv[1]; s=open(p,encoding="utf-8").read(); open(p,"w",encoding="utf-8").write(s.replace("by\n  sorry", "by\n  omega"))' "$F"
pnp check L-x-3-not; [ "$rc" = 0 ] || fail "not3: check exit $rc"
: > "$t/desk/log"; pnp submit L-x-3-not; [ "$rc" = 0 ] || fail "not3: submit exit $rc"
grep -qF "pr create --repo open-goat/pequalnp-proofs --title L-x-3-not --body Lease: lease-not" "$LOG" || { cat "$LOG"; fail "not3: no pull request titled L-x-3-not with its lease"; }
[ "$(git -C "$R" rev-parse --abbrev-ref HEAD)" = L-x-3-not ] || fail "not3: the branch is not L-x-3-not"
has "POST /release?lease=lease-not&reason=submitted" "$t/desk/log" not3
! grep -q '^GET /next' "$t/desk/log" || fail "not3: a live lease was taken again"
ROW3='{"updated_at":null,"gaps":[{"id":"L-x-3-not","kind":"refute","negation_of":"L-x-3","title":"It is false that: A step with no twin","statement":"∃ k : Nat,  k = 3 ∧\n  (k + 0) = 3","file":"lean/PEqualNP/Outside/L_x_3_not.lean","module":"PEqualNP.Outside.L_x_3_not","imports":["PEqualNP.Gct.Defs"]}],"checked":[],"withdrawn":{}}'
door lean/PEqualNP/Outside/L_x_3_not.lean L-x-3-not refute "$ROW3"
[ "$(cat "$t/in-L-x-3-not/statement.txt")" = "$(printf '∃ k : Nat,  k = 3 ∧\n  (k + 0) = 3')" ] || fail "not3: the checker would not get the unit's statement byte for byte"
echo "ok 1 derived -not: refute, scaffold, check, submit, door (refute)"

# 2. A unit with a twin: the twin is leased and written as listed (no second ¬); it is sent and judged as itself.
fresh twin1; routes twin1 lease-twin 2099-01-01T00:00:00Z
pnp refute L-x-1; [ "$rc" = 0 ] || fail "twin1: refute exit $rc"
F="$R/lean/PEqualNP/Outside/L_x_2.lean"
[ "$(cat "$F")" = "$(printf 'import Mathlib\n\ntheorem PEqualNP.Outside.L_x_2 : (¬ (∀ n : Nat,\n  n = n)) := by\n  sorry')" ] || { cat "$F"; fail "twin1: the twin is not written as listed"; }
has "REFUTE     this unit is listed as the twin of L-x-1 (its refutation): prove its statement as written" "$t/out" twin1
python3 -I -c 'import sys; p=sys.argv[1]; s=open(p,encoding="utf-8").read(); open(p,"w",encoding="utf-8").write(s.replace("by\n  sorry", "by\n  omega"))' "$F"
pnp check L-x-2; [ "$rc" = 0 ] || fail "twin1: check exit $rc"
pnp submit L-x-2; [ "$rc" = 0 ] || fail "twin1: submit exit $rc"
grep -qF "pr create --repo open-goat/pequalnp-proofs --title L-x-2 --body Lease: lease-twin" "$LOG" || { cat "$LOG"; fail "twin1: no pull request titled L-x-2"; }
door lean/PEqualNP/Outside/L_x_2.lean L-x-2 check '{"gaps":[{"id":"L-x-2","title":"It is false that: A primary step","statement":"¬ (∀ n : Nat,\n  n = n)","file":"lean/PEqualNP/Outside/L_x_2.lean","module":"PEqualNP.Outside.L_x_2","twin_of":"L-x-1"}],"checked":[],"withdrawn":{}}'
echo "ok 2 twin: written as listed, judged as check"

# 3. The desk does not lease a refutation (closed, or held by another): exit 4, its words, nothing written.
for m in closed held; do fresh "$m"; routes "$m" x 2099-01-01T00:00:00Z
  pnp refute L-x-3; [ "$rc" = 4 ] || fail "$m: exit $rc, not 4"
  grep -q '^not leased: ' "$t/out" || fail "$m: no 'not leased' line"
  [ "$(outside)" = "L_x_9.lean " ] || fail "$m: a file was written"
  [ "$m" != closed ] || has "not leased: Refutations are not open on the desk yet. No lease was taken. Ask for another step: tools/pnp.sh next" "$t/out" closed; done
echo "ok 3 not leased: exit 4, nothing written"

# 4. An answer that is not a refutation of the asked unit is refused: nothing written, no state.
for m in wrongneg plainother; do fresh "$m"; routes "$m" x 2099-01-01T00:00:00Z
  pnp refute L-x-3; [ "$rc" = 1 ] || fail "$m: exit $rc, not 1"
  has "the desk's answer has an unexpected shape; not writing anything" "$t/err" "$m"
  [ "$(outside)" = "L_x_9.lean " ] && [ -z "$(ls "$R/.pnp" | grep -v '^\.' || true)" ] || fail "$m: something was written"; done
fresh badid; routes not3 x 2099-01-01T00:00:00Z
for bad in L-x-3-not-not 'L-x-3;x' L-X-3; do pnp refute "$bad"; [ "$rc" = 1 ] || fail "badid: $bad was taken"; done
[ ! -s "$t/desk/log" ] || fail "badid: the desk was asked"
echo "ok 4 refused shapes and ids"

# 5. A plain next that resumes a held -not lease writes the ¬ skeleton (never 'unexpected shape').
fresh resume; routes not3 lease-not 2099-01-01T00:00:00Z
pnp next; [ "$rc" = 0 ] || fail "resume: next exit $rc"
grep -qF ': ¬ (∃ k' "$R/lean/PEqualNP/Outside/L_x_3_not.lean" || fail "resume: no ¬ skeleton"
echo "ok 5 a resumed -not lease"

# 6. submit of a -not with its lease expired takes it again AS A REFUTATION (refute=1), and sends under the new lease.
fresh retake; routes not3 lease-old 2020-01-01T00:00:00Z
pnp refute L-x-3; [ "$rc" = 0 ] || fail "retake: refute exit $rc"
python3 -I -c 'import sys; p=sys.argv[1]; s=open(p,encoding="utf-8").read(); open(p,"w",encoding="utf-8").write(s.replace("by\n  sorry", "by\n  omega"))' "$R/lean/PEqualNP/Outside/L_x_3_not.lean"
pnp check L-x-3-not; [ "$rc" = 0 ] || fail "retake: check exit $rc"
routes not3 lease-new 2099-01-01T00:00:00Z; : > "$t/desk/log"
pnp submit L-x-3-not; [ "$rc" = 0 ] || fail "retake: submit exit $rc"
has "GET /next?handle=tester&value=1&gap=L-x-3-not&have=proof&kind=refute&refute=1" "$t/desk/log" retake
grep -qF -- "--title L-x-3-not --body Lease: lease-new" "$LOG" || { cat "$LOG"; fail "retake: not sent under the new lease"; }
echo "ok 6 retake on submit as a refutation"
! grep -qi traceback "$t/err" || fail "a traceback"
echo "pnp refute: pass"
