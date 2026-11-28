#!/bin/sh
# TypeTheory's release on a pod, in the w15 container of wl-build34's lane slot 1: release.wls in the tree at /work/repo,
# with the PacletPage the tree pins from /work/PacletPage and LeanLink beside the tree at /work/LeanLink/LeanLink, where
# pacletpage.wl looks for it. The wolframinstitute account's password comes from the secret file w15 mounts read-only
# ($W15_SECRET_FILE, holding WOLFRAM_PASSWORD alone), its Wolfram ID from W15_ENV (WOLFRAM_ID). Every line of output
# passes through redact, which drops the password if a line held it. First a dry run, which must load the pinned
# PacletPage, convert no page beyond TT_CONVERT_AT_MOST, and load the archive alone; then the release, which publishes.
#
# The pod directory ~/TypeTheory-release keeps repo/TypeTheory/build from one release to the next, so pages hit the
# cache: sync each release's tree into repo/ over it, never recreate it. From the Mac, under nohup:
#
#   W15_SLOTS_SECRET=$HOME/.config/typetheory/wolframinstitute.env nohup sh ~/src/wolfram/kernel-pods/w15-slots.sh \
#     wl-build34 1-1 TypeTheory 'cd ~/TypeTheory-release && W15_ENV="WOLFRAM_ID=wolframinstitute@wolframinstitute.org \
#     TT_CONVERT_AT_MOST=2" W15_MEM=13g W15_TIMEOUT=18000 W15_NETWORK=bridge W15_SH=1 ~/bin/w15 repo/scripts/release_on_pod.sh'
set -u
[ -r "${W15_SECRET_FILE:-}" ] || { echo "release_on_pod: no secret file"; exit 2; }
set -a
. "$W15_SECRET_FILE"
set +a
[ -n "${WOLFRAM_PASSWORD:-}" ] || { echo "release_on_pod: the secret file sets no WOLFRAM_PASSWORD"; exit 2; }
[ -n "${WOLFRAM_ID:-}" ] || { echo "release_on_pod: no WOLFRAM_ID"; exit 2; }
redact() {
	awk 'BEGIN { s = ENVIRON["WOLFRAM_PASSWORD"]; n = length(s) }
		{ line = $0; out = ""; while (n > 0 && (i = index(line, s)) > 0) { out = out substr(line, 1, i - 1) "<redacted>"; line = substr(line, i + n) } print out line; fflush() }'
}
cd /work/repo || { echo "release_on_pod: no /work/repo"; exit 2; }
export PACLETPAGE_DIR=/work/PacletPage
pin=$(sed -n 's/^\$pacletPageVersion = "\([0-9.]*\)"$/\1/p' pacletpage.wl)
# TT_DOCS_BUILT=1: publish the notebooks the tree carries, built on the Mac by build_docs.wls (release.wls --docs-built)
docs=; [ "${TT_DOCS_BUILT:-}" = 1 ] && docs=--docs-built
release() { wolframscript -f release.wls $docs "$@" 2>&1 | redact; }

echo "=== dry run $(date -u +%H:%M:%SZ), as $WOLFRAM_ID, PacletPage pinned $pin"
release --dry-run > dry-run.log
grep -E "^(PacletPage|pages:|documentation:|archive:|resource:|compiled kernel|FATAL|FAILED|UNEVALUATED)" dry-run.log | cut -c1-200
grep -q "^PacletPage $pin, dry run" dry-run.log || { echo "=== STOP: the dry run did not load PacletPage $pin"; exit 5; }
grep -q "loads alone: True" dry-run.log || { echo "=== STOP: the archive of the dry run does not load alone"; tail -20 dry-run.log | cut -c1-200; exit 3; }
evaluated=$(sed -n 's/^pages: [0-9]* (\([0-9]*\) evaluated.*/\1/p' dry-run.log | tail -1)
[ -n "$evaluated" ] && [ "$evaluated" -le "${TT_CONVERT_AT_MOST:-0}" ] || echo "=== note: the dry run evaluated ${evaluated:-?} pages; the release finds them cached"

echo "=== release $(date -u +%H:%M:%SZ)"
release > release.log
grep -E "^(PacletPage|pages:|archive:|resource:|site:|check:|done|FATAL|FAILED)" release.log | cut -c1-200
grep -q "^done" release.log || { echo "=== STOP: the release ended without done"; tail -20 release.log | cut -c1-200; exit 4; }
echo "=== done $(date -u +%H:%M:%SZ)"
