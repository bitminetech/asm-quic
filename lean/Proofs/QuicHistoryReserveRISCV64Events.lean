import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Allocate
import Proofs.QuicHistoryReserveRISCV64Release
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

def cpu (k : Public) (off : Nat) (ops : List (HeapFree.Registered.Access × Address × Nat)) :=
  let pc := Offset k.b.entry off
  Event.caller ⟨pc,fetchWidth pc off,ops⟩

noncomputable def events (k : Public) : Part → List Event
  | .start =>
      [cpu k 0 [],
       cpu k 2 [(.write,(frame k.b).base,8)],
       cpu k 4 [(.write,(Offset (frame k.b).base 8),8)],
       cpu k 6 [(.write,(Offset (frame k.b).base 16),8)],
       cpu k 8 [(.write,(Offset (frame k.b).base 24),8)],
       cpu k 10 [(.write,(Offset (frame k.b).base 32),8)],
       cpu k 12 [(.write,(Offset (frame k.b).base 40),8)],
       cpu k 14 [(.write,(Offset (frame k.b).base 48),8)],
       cpu k 16 [(.write,(Offset (frame k.b).base 56),8)],
       cpu k 18 [(.write,(Offset (frame k.b).base 64),8)],
       cpu k 20 [(.write,(Offset (frame k.b).base 72),8)],
       cpu k 22 [(.write,(Offset (frame k.b).base 80),8)],
       cpu k 24 [(.write,(Offset (frame k.b).base 88),8)],
       cpu k 26 [(.write,(Offset (frame k.b).base 96),8)],
       cpu k 28 [],
       cpu k 30 [(.read,(Offset k.b.request 8),8)],
       cpu k 32 []]
  | .heapSize =>
      [cpu k 36 [(.read,(Offset k.b.state 952),8)],
       cpu k 40 []]
  | .trailer =>
      [cpu k 44 [(.read,k.b.request,8)],
       cpu k 48 [],
       cpu k 50 [],
       cpu k 54 [(.read,(Offset (Offset k.b.state k.g.connection) 2192),8)],
       cpu k 58 [],
       cpu k 60 [],
       cpu k 64 [(.read,(Offset (Offset k.b.state k.g.connection) 2200),8)],
       cpu k 68 [],
       cpu k 70 [],
       cpu k 74 [(.read,(Offset k.b.state k.g.trailer),8)],
       cpu k 78 [(.read,(Offset (Offset k.b.state k.g.trailer) 8),8)],
       cpu k 82 [(.read,(Offset (Offset k.b.state k.g.trailer) 16),8)],
       cpu k 86 [],
       cpu k 90 []]
  | .ringInit =>
      [cpu k 94 [],
       cpu k 98 [(.read,(Offset (Offset k.b.state k.g.connection) 2208),8)],
       cpu k 102 [],
       cpu k 106 [(.read,(Offset (Offset k.b.state k.g.connection) 2216),8)],
       cpu k 110 [],
       cpu k 112 [],
       cpu k 114 []]
  | .ringNext i =>
      if k.g.slot i + 128 = k.g.trailer then
        [cpu k 118 [],
         cpu k 122 [(.read,(Offset (Offset k.b.state (k.g.slot i)) 16),8)],
         cpu k 126 [],
         cpu k 130 [],
         cpu k 134 [],
         cpu k 136 [],
         cpu k 146 [],
         cpu k 150 [],
         cpu k 154 [],
         cpu k 156 [],
         cpu k 158 []]
      else
        [cpu k 118 [],
         cpu k 122 [(.read,(Offset (Offset k.b.state (k.g.slot i)) 16),8)],
         cpu k 126 [],
         cpu k 130 [],
         cpu k 134 [],
         cpu k 136 [],
         cpu k 146 [],
         cpu k 150 [],
         cpu k 156 [],
         cpu k 158 []]
  | .ringEnd =>
      [cpu k 118 [],
       cpu k 160 [],
       cpu k 162 []]
  | .ringFound i =>
      [cpu k 118 [],
       cpu k 122 [(.read,(Offset (Offset k.b.state (k.g.slot i)) 16),8)],
       cpu k 126 [],
       cpu k 130 [],
       cpu k 134 [],
       cpu k 136 [],
       cpu k 140 [(.read,(Offset (Offset k.b.state (k.g.slot i)) 8),8)],
       cpu k 144 []]
  | .older i =>
      [cpu k 164 [],
       cpu k 168 [(.read,(Offset (Offset k.b.state (k.g.old + 24 * i)) 8),8)],
       cpu k 172 [],
       cpu k 176 [],
       cpu k 178 [],
       cpu k 180 []]
  | .endHistory =>
      [cpu k 164 []]
  | .cutoff i =>
      [cpu k 164 [],
       cpu k 168 [(.read,(Offset (Offset k.b.state (k.g.old + 24 * i)) 8),8)],
       cpu k 172 []]
  | .count =>
      [cpu k 182 [],
       cpu k 186 [],
       cpu k 188 []]
  | .allocate =>
      [cpu k 192 [],
       cpu k 194 [],
       cpu k 198 [(.write,(Offset (frame k.b).base 112),8)],
       cpu k 200 [],
       cpu k 202 [],
       cpu k 204 [],
       cpu k 206 []] ++ allocEvents k
  | .returned =>
      match k.pick with
      | none => [cpu k 210 [(.read,(Offset (frame k.b).base 120),8)],
                 cpu k 212 []]
      | some (_,_,base) =>
          [cpu k 210 [(.read,(Offset (frame k.b).base 120),8)],
           cpu k 212 [],
           cpu k 214 [],
           cpu k 216 [],
           cpu k 220 [(.read,(Offset k.b.state (k.g.heap.start + base)),4)],
           cpu k 224 [],
           cpu k 226 [],
           cpu k 230 [],
           cpu k 232 [],
           cpu k 234 []]
  | .compare =>
      [cpu k 238 [],
       cpu k 242 []]
  | .setup =>
      [cpu k 246 []]
  | .move dest i =>
      [cpu k 248 [],
       cpu k 252 [(.read,(Offset k.b.state (k.g.source + 24 * i)),8)],
       cpu k 256 [(.read,(Offset (Offset k.b.state (k.g.source + 24 * i)) 8),8)],
       cpu k 260 [(.read,(Offset (Offset k.b.state (k.g.source + 24 * i)) 16),8)],
       cpu k 264 [(.write,(Offset k.b.state (dest + 24 * i)),8)],
       cpu k 268 [(.write,(Offset (Offset k.b.state (dest + 24 * i)) 8),8)],
       cpu k 272 [(.write,(Offset (Offset k.b.state (dest + 24 * i)) 16),8)],
       cpu k 276 [],
       cpu k 278 [],
       cpu k 280 [],
       cpu k 282 []]
  | .finish =>
      [cpu k 248 []]
  | .publish =>
      [cpu k 284 [(.write,(Offset k.b.state k.g.trailer),8)],
       cpu k 288 [(.write,(Offset (Offset k.b.state k.g.trailer) 8),8)],
       cpu k 292 [(.write,(Offset (Offset k.b.state k.g.trailer) 16),8)],
       cpu k 296 []]
  | .release base want order =>
      [cpu k 300 [],
       cpu k 302 [(.write,(Offset (frame k.b).base 128),8)],
       cpu k 304 [],
       cpu k 306 [],
       cpu k 308 []] ++
      freeEvents k base want order
  | .success =>
      [cpu k 312 [],
       cpu k 314 [],
       cpu k 318 [(.read,(frame k.b).base,8)],
       cpu k 320 [(.read,(Offset (frame k.b).base 8),8)],
       cpu k 322 [(.read,(Offset (frame k.b).base 16),8)],
       cpu k 324 [(.read,(Offset (frame k.b).base 24),8)],
       cpu k 326 [(.read,(Offset (frame k.b).base 32),8)],
       cpu k 328 [(.read,(Offset (frame k.b).base 40),8)],
       cpu k 330 [(.read,(Offset (frame k.b).base 48),8)],
       cpu k 332 [(.read,(Offset (frame k.b).base 56),8)],
       cpu k 334 [(.read,(Offset (frame k.b).base 64),8)],
       cpu k 336 [(.read,(Offset (frame k.b).base 72),8)],
       cpu k 338 [(.read,(Offset (frame k.b).base 80),8)],
       cpu k 340 [(.read,(Offset (frame k.b).base 88),8)],
       cpu k 342 [(.read,(Offset (frame k.b).base 96),8)],
       cpu k 344 [],
       cpu k 346 []]
  | .failure =>
      [cpu k 316 [],
       cpu k 318 [(.read,(frame k.b).base,8)],
       cpu k 320 [(.read,(Offset (frame k.b).base 8),8)],
       cpu k 322 [(.read,(Offset (frame k.b).base 16),8)],
       cpu k 324 [(.read,(Offset (frame k.b).base 24),8)],
       cpu k 326 [(.read,(Offset (frame k.b).base 32),8)],
       cpu k 328 [(.read,(Offset (frame k.b).base 40),8)],
       cpu k 330 [(.read,(Offset (frame k.b).base 48),8)],
       cpu k 332 [(.read,(Offset (frame k.b).base 56),8)],
       cpu k 334 [(.read,(Offset (frame k.b).base 64),8)],
       cpu k 336 [(.read,(Offset (frame k.b).base 72),8)],
       cpu k 338 [(.read,(Offset (frame k.b).base 80),8)],
       cpu k 340 [(.read,(Offset (frame k.b).base 88),8)],
       cpu k 342 [(.read,(Offset (frame k.b).base 96),8)],
       cpu k 344 [],
       cpu k 346 []]

end Quic.HistoryReserve.RVBody
