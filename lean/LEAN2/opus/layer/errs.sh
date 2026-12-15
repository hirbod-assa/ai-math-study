#!/bin/bash
# print only error messages (with their context) from lib/$1.out
awk '/^\/.*: (warning|info)/{p=0} /^\/.*: error/{p=1} p' <PROOF>/LEAN2/opus/layer/lib/$1.out | head -${2:-150}
