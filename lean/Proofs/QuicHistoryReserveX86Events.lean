import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Allocate
import Proofs.QuicHistoryReserveX86Release

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

def cpu (k : Public) (pc len : Nat) (rd wr : Option (Val × Nat)) :=
  Event.caller (Offset k.b.entry pc,len,rd,wr)

noncomputable def events (os : OS) (k : Public) : Part → List Event
  | .start =>
      [cpu k 0 1 none (some ((Offset (frame k.b).base 120),8)),
       cpu k 1 1 none (some ((Offset (frame k.b).base 112),8)),
       cpu k 2 2 none (some ((Offset (frame k.b).base 104),8)),
       cpu k 4 2 none (some ((Offset (frame k.b).base 96),8)),
       cpu k 6 2 none (some ((Offset (frame k.b).base 88),8)),
       cpu k 8 2 none (some ((Offset (frame k.b).base 80),8)),
       cpu k 10 4 none none,
       cpu k 14 3 none none,
       cpu k 17 4 (some ((Offset k.b.request 8),8)) none,
       cpu k 21 3 none none,
       cpu k 24 6 none none]
  | .heapSize =>
      [cpu k 30 7 (some ((Offset k.b.state 952),8)) none,
       cpu k 37 6 none none]
  | .trailer =>
      [cpu k 43 3 (some (k.b.request,8)) none,
       cpu k 46 3 none none,
       cpu k 49 7 (some ((Offset (Offset k.b.state k.g.connection) 2192),8)) none,
       cpu k 56 3 none none,
       cpu k 59 7 (some ((Offset (Offset k.b.state k.g.connection) 2200),8)) none,
       cpu k 66 4 none none,
       cpu k 70 3 none none,
       cpu k 73 4 (some ((Offset k.b.state k.g.trailer),8)) none,
       cpu k 77 5 (some ((Offset (Offset k.b.state k.g.trailer) 8),8)) none,
       cpu k 82 4 none (some ((Offset (frame k.b).base 8),8)),
       cpu k 86 5 (some ((Offset (Offset k.b.state k.g.trailer) 16),8)) none,
       cpu k 91 5 none (some ((Offset (frame k.b).base 16),8)),
       cpu k 96 4 (some ((Offset (frame k.b).base 8),8)) none,
       cpu k 100 3 none none,
       cpu k 103 3 none none,
       cpu k 106 6 none none]
  | .ringInit =>
      [cpu k 112 7 (some ((Offset (Offset k.b.state k.g.connection) 2208),8)) none,
       cpu k 119 7 (some ((Offset (Offset k.b.state k.g.connection) 2216),8)) none,
       cpu k 126 4 none none,
       cpu k 130 3 none none,
       cpu k 133 4 none none,
       cpu k 137 5 none (some ((Offset (frame k.b).base 24),8))]
  | .ringNext i =>
      [cpu k 142 3 none none,
       cpu k 145 2 none none,
       cpu k 147 4 (some ((Offset (Offset k.b.state (k.g.slot i)) 16),8)) none,
       cpu k 151 4 none none,
       cpu k 155 3 none none,
       cpu k 158 3 none none,
       cpu k 161 2 none none,
       cpu k 169 7 none none,
       cpu k 176 3 none none,
       cpu k 179 4 none none,
       cpu k 183 3 none none,
       cpu k 186 2 none none]
  | .ringEnd =>
      [cpu k 142 3 none none,
       cpu k 145 2 none none,
       cpu k 188 9 none (some ((Offset (frame k.b).base 16),8)),
       cpu k 197 2 none none]
  | .ringFound i =>
      [cpu k 142 3 none none,
       cpu k 145 2 none none,
       cpu k 147 4 (some ((Offset (Offset k.b.state (k.g.slot i)) 16),8)) none,
       cpu k 151 4 none none,
       cpu k 155 3 none none,
       cpu k 158 3 none none,
       cpu k 161 2 none none,
       cpu k 163 4 (some ((Offset (Offset k.b.state (k.g.slot i)) 8),8)) none,
       cpu k 167 2 none none]
  | .older i =>
      [cpu k 199 6 (some ((Offset (frame k.b).base 16),8)) none,
       cpu k 205 2 none none,
       cpu k 207 5 (some ((Offset (frame k.b).base 24),8)) none,
       cpu k 212 4 (some ((Offset (Offset k.b.state (k.g.old + 24*i)) 8),8)) none,
       cpu k 216 2 none none,
       cpu k 218 6 (some ((Offset (frame k.b).base 24),8)) (some ((Offset (frame k.b).base 24),8)),
       cpu k 224 5 (some ((Offset (frame k.b).base 16),8)) (some ((Offset (frame k.b).base 16),8)),
       cpu k 229 2 none none]
  | .endHistory =>
      [cpu k 199 6 (some ((Offset (frame k.b).base 16),8)) none,
       cpu k 205 2 none none]
  | .cutoff i =>
      [cpu k 199 6 (some ((Offset (frame k.b).base 16),8)) none,
       cpu k 205 2 none none,
       cpu k 207 5 (some ((Offset (frame k.b).base 24),8)) none,
       cpu k 212 4 (some ((Offset (Offset k.b.state (k.g.old + 24*i)) 8),8)) none,
       cpu k 216 2 none none]
  | .count =>
      [cpu k 231 3 none none,
       cpu k 234 5 (some ((Offset (frame k.b).base 16),8)) none,
       cpu k 239 5 none (some ((Offset (frame k.b).base 32),8)),
       cpu k 244 4 (some ((Offset (frame k.b).base 8),8)) none,
       cpu k 248 2 none none]
  | .allocate =>
      [cpu k 250 4 none none,
       cpu k 254 5 none (some ((Offset (frame k.b).base 40),8)),
       cpu k 259 3 none none,
       cpu k 262 5 none none,
       cpu k 267 5 none none,
       cpu k 272 5 none (some ((frame k.b).base,8))] ++ allocEvents os k
  | .returned =>
      match k.pick with
      | none => [cpu k 277 5 (some ((Offset (frame k.b).base 48),8)) none,
                 cpu k 282 3 none none,
                 cpu k 285 6 none none]
      | some (_,_,base) =>
          [cpu k 277 5 (some ((Offset (frame k.b).base 48),8)) none,
           cpu k 282 3 none none,
           cpu k 285 6 none none,
           cpu k 291 5 none (some ((Offset (frame k.b).base 32),8)),
           cpu k 296 5 (some ((Offset k.b.state (k.g.heap.start + base)),4)) none,
           cpu k 301 5 none none,
           cpu k 306 3 none none,
           cpu k 309 4 none none,
           cpu k 313 2 none none,
           cpu k 315 5 none none,
           cpu k 320 3 none none,
           cpu k 323 4 none (some ((Offset (frame k.b).base 8),8))]
  | .compare =>
      [cpu k 327 5 (some ((Offset (frame k.b).base 32),8)) none,
       cpu k 332 3 none none,
       cpu k 335 5 (some ((Offset (frame k.b).base 24),8)) none,
       cpu k 340 3 none none,
       cpu k 343 2 none none]
  | .setup =>
      [cpu k 345 5 (some ((Offset (frame k.b).base 16),8)) none]
  | .move dest i =>
      [cpu k 350 3 none none,
       cpu k 353 2 none none,
       cpu k 355 3 (some ((Offset k.b.state (k.g.source + 24*i)),8)) none,
       cpu k 358 4 (some ((Offset (Offset k.b.state (k.g.source + 24*i)) 8),8)) none,
       cpu k 362 4 (some ((Offset (Offset k.b.state (k.g.source + 24*i)) 16),8)) none,
       cpu k 366 3 none (some ((Offset k.b.state (dest + 24*i)),8)),
       cpu k 369 4 none (some ((Offset (Offset k.b.state (dest + 24*i)) 8),8)),
       cpu k 373 4 none (some ((Offset (Offset k.b.state (dest + 24*i)) 16),8)),
       cpu k 377 4 none none,
       cpu k 381 4 none none,
       cpu k 385 3 none none,
       cpu k 388 2 none none]
  | .finish =>
      [cpu k 350 3 none none,
       cpu k 353 2 none none]
  | .publish =>
      [cpu k 390 5 (some ((Offset (frame k.b).base 32),8)) none,
       cpu k 395 4 none (some ((Offset k.b.state k.g.trailer),8)),
       cpu k 399 4 (some ((Offset (frame k.b).base 8),8)) none,
       cpu k 403 5 none (some ((Offset (Offset k.b.state k.g.trailer) 8),8)),
       cpu k 408 5 (some ((Offset (frame k.b).base 16),8)) none,
       cpu k 413 5 none (some ((Offset (Offset k.b.state k.g.trailer) 16),8)),
       cpu k 418 3 none none,
       cpu k 421 2 none none]
  | .release base want order =>
      [cpu k 423 3 none none,
       cpu k 426 5 none (some ((Offset (frame k.b).base 56),8)),
       cpu k 431 5 none none,
       cpu k 436 3 none none,
       cpu k 439 5 none (some ((frame k.b).base,8))] ++
      freeEvents os k base want order
  | .success =>
      [cpu k 444 2 none none,
       cpu k 446 2 none none,
       cpu k 453 4 none none,
       cpu k 457 2 (some ((Offset (frame k.b).base 80),8)) none,
       cpu k 459 2 (some ((Offset (frame k.b).base 88),8)) none,
       cpu k 461 2 (some ((Offset (frame k.b).base 96),8)) none,
       cpu k 463 2 (some ((Offset (frame k.b).base 104),8)) none,
       cpu k 465 1 (some ((Offset (frame k.b).base 112),8)) none,
       cpu k 466 1 (some ((Offset (frame k.b).base 120),8)) none,
       cpu k 467 1 (some ((Offset (frame k.b).base 128),8)) none]
  | .failure =>
      [cpu k 448 5 none none,
       cpu k 453 4 none none,
       cpu k 457 2 (some ((Offset (frame k.b).base 80),8)) none,
       cpu k 459 2 (some ((Offset (frame k.b).base 88),8)) none,
       cpu k 461 2 (some ((Offset (frame k.b).base 96),8)) none,
       cpu k 463 2 (some ((Offset (frame k.b).base 104),8)) none,
       cpu k 465 1 (some ((Offset (frame k.b).base 112),8)) none,
       cpu k 466 1 (some ((Offset (frame k.b).base 120),8)) none,
       cpu k 467 1 (some ((Offset (frame k.b).base 128),8)) none]


end Quic.HistoryReserve.X86_64
