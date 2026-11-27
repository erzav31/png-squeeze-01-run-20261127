[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/erzav31/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/erzav31/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

# png-squeeze-01-run-20261127

Squeeze screenshots into the smallest PNG, losslessly. Entry for make.fun's
[png-squeeze-01-run-20261127](https://make.fun/bounty/png-squeeze-01-run-20261127)
bounty ($100, 50 places paid).

## How it works

`main.ts` (Node 22, standard library only) reads `/input/<id>/image.png` for
i001–i008 and writes `/output/<id>/image.png`, in one run, fully
deterministically (no clock, no randomness, no environment input):

1. **Colour-type reduction + screen** — palette (by count and by luminance),
   grey, grey+alpha, RGB, RGBA forms, each with unfiltered / fixed / minimum-sum
   / fewest-pairs / brute-force per-row filters, weighed by a real zlib level 6
   run. Adapted from make.fun's own scale compressor in the kit (MIT).
2. **Deflate** — the winner's filtered bytes are deflated twice: by the WASM
   optimal-parsing deflate in `wasm/` (AssemblyScript, zopfli-style: hash-chain
   LZ77, two DP optimal-parse passes, dynamic Huffman with length limiting,
   256 KiB blocks; source `wasm/compress.ts`) and by zlib level 9; the smaller
   stream wins.
3. **Write** — only IHDR, PLTE, tRNS, IDAT, IEND, bit depth 8, no interlace.

Practice set (kit): **728,016** points (mean 728.0 per instance), 533,719 bytes
total vs 582,079 scale bytes. One run takes ~39 s of the 60 s wall budget.

## Run it

```sh
node main.ts   # reads /input/<id>/image.png, writes /output/<id>/image.png
```

No dependencies, no network, no wall clock. The WASM module is compiled from
`wasm/compress.ts` (AssemblyScript 0.28.20) and shipped as `wasm/compress.wasm`.

## License

MIT — see [LICENSE](LICENSE). The PNG codec and screen adapt make.fun's own
kit code (MIT); the WASM deflate is original work for this entry.
