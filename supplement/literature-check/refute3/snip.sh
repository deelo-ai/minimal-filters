#!/bin/bash
# usage: snip.sh out.json "query"
for i in 1 2 3 4 5 6 7 8; do
 curl -s -m 30 -G "https://api.semanticscholar.org/graph/v1/snippet/search" --data-urlencode "query=$2" --data-urlencode "limit=10" > "$1"
 if ! grep -q '"code": "429"' "$1"; then exit 0; fi
 sleep $((i*8))
done
