#!/bin/sh
# Make two passes for references. Leave the input files untouched.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d ./paper-build-XXXXXXXX)
export SOURCE_DATE_EPOCH=1798390800 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
        -output-directory="$work" paper/SaveryEven.tex >"$work/pass$pass.log" ||
        { tail -n 30 "$work/pass$pass.log"; exit 1; }
done
grep -E 'Overfull|Underfull|Warning' "$work/pass2.log" || true
echo "$work/SaveryEven.pdf"
