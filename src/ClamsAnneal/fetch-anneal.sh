#!/bin/sh
set -eu
commit=ed4613103038a4fbc1f364fb3ae66202ab15ea53
dir="$(cd "$(dirname "$0")/../.." && pwd)/vendor/anneal"
if [ ! -d "$dir/.git" ]; then
  git clone --filter=blob:none --no-checkout https://github.com/google/anneal "$dir"
fi
git -C "$dir" fetch --filter=blob:none origin "$commit"
git -C "$dir" checkout --detach --quiet "$commit"
git -C "$dir" rev-parse HEAD
