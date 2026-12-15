import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Allocate
import Proofs.QuicHistoryReserveARM64Release

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

def cpu (k : Public) (j : Nat) (op : Option (HeapAlloc.Registered.Access × Address × Nat)) :=
  Event.caller (address k.b.entry j) op

noncomputable def events (os : OS) (k : Public) : Part → List Event
  | .start =>
      [cpu k 0 (some (.write,(fp k.b),16)),
       cpu k 1 none,
       cpu k 2 (some (.write,(Offset (fp k.b) 16),16)),
       cpu k 3 (some (.write,(Offset (fp k.b) 32),16)),
       cpu k 4 (some (.write,(Offset (fp k.b) 48),16)),
       cpu k 5 (some (.write,(Offset (fp k.b) 64),16)),
       cpu k 6 (some (.write,(Offset (fp k.b) 80),16)),
       cpu k 7 none,
       cpu k 8 (some (.read,(Offset k.b.request 8),8)),
       cpu k 9 none]
  | .heapSize =>
      [cpu k 10 (some (.read,(Offset k.b.state 952),8)),
       cpu k 11 none,
       cpu k 12 none]
  | .trailer =>
      [cpu k 13 (some (.read,k.b.request,8)),
       cpu k 14 none,
       cpu k 15 (some (.read,(Offset (Offset k.b.state k.g.connection) 2192),8)),
       cpu k 16 none,
       cpu k 17 (some (.read,(Offset (Offset k.b.state k.g.connection) 2200),8)),
       cpu k 18 none,
       cpu k 19 (some (.read,(Offset k.b.state k.g.trailer),16)),
       cpu k 20 (some (.read,(Offset (Offset k.b.state k.g.trailer) 16),8)),
       cpu k 21 none,
       cpu k 22 none,
       cpu k 23 none]
  | .ringInit =>
      [cpu k 24 (some (.read,(Offset (Offset k.b.state k.g.connection) 2208),8)),
       cpu k 25 (some (.read,(Offset (Offset k.b.state k.g.connection) 2216),8)),
       cpu k 26 none,
       cpu k 27 none]
  | .ringNext i =>
      [cpu k 28 none,
       cpu k 29 (some (.read,(Offset (Offset k.b.state (k.g.slot i)) 16),8)),
       cpu k 30 none,
       cpu k 31 none,
       cpu k 32 none,
       cpu k 33 none,
       cpu k 36 none,
       cpu k 37 none,
       cpu k 38 none,
       cpu k 39 none,
       cpu k 40 none]
  | .ringEnd =>
      [cpu k 28 none,
       cpu k 41 none,
       cpu k 42 none]
  | .ringFound i =>
      [cpu k 28 none,
       cpu k 29 (some (.read,(Offset (Offset k.b.state (k.g.slot i)) 16),8)),
       cpu k 30 none,
       cpu k 31 none,
       cpu k 32 none,
       cpu k 33 none,
       cpu k 34 (some (.read,(Offset (Offset k.b.state (k.g.slot i)) 8),8)),
       cpu k 35 none]
  | .older i =>
      [cpu k 43 none,
       cpu k 44 (some (.read,(Offset (Offset k.b.state (k.g.old + 24*i)) 8),8)),
       cpu k 45 none,
       cpu k 46 none,
       cpu k 47 none,
       cpu k 48 none,
       cpu k 49 none]
  | .endHistory =>
      [cpu k 43 none]
  | .cutoff i =>
      [cpu k 43 none,
       cpu k 44 (some (.read,(Offset (Offset k.b.state (k.g.old + 24*i)) 8),8)),
       cpu k 45 none,
       cpu k 46 none]
  | .count =>
      [cpu k 50 none,
       cpu k 51 none,
       cpu k 52 none,
       cpu k 53 none]
  | .allocate =>
      [cpu k 54 none,
       cpu k 55 none,
       cpu k 56 (some (.write,(Offset (fp k.b) 96),8)),
       cpu k 57 none,
       cpu k 58 none,
       cpu k 59 none,
       cpu k 60 none] ++ allocEvents os k
  | .returned =>
      match k.pick with
      | none => [cpu k 61 (some (.read,(Offset (fp k.b) 104),8)),
                 cpu k 62 none]
      | some (_,_,base) =>
          [cpu k 61 (some (.read,(Offset (fp k.b) 104),8)),
           cpu k 62 none,
           cpu k 63 none,
           cpu k 64 none,
           cpu k 65 (some (.read,(Offset k.b.state (k.g.heap.start + base)),4)),
           cpu k 66 none,
           cpu k 67 none,
           cpu k 68 none,
           cpu k 69 none,
           cpu k 70 none]
  | .compare =>
      [cpu k 71 none,
       cpu k 72 none,
       cpu k 73 none]
  | .setup =>
      [cpu k 74 none]
  | .move dest i =>
      [cpu k 75 none,
       cpu k 76 (some (.read,(Offset k.b.state (k.g.source + 24*i)),16)),
       cpu k 77 (some (.read,(Offset (Offset k.b.state (k.g.source + 24*i)) 16),8)),
       cpu k 78 (some (.write,(Offset k.b.state (dest + 24*i)),16)),
       cpu k 79 (some (.write,(Offset (Offset k.b.state (dest + 24*i)) 16),8)),
       cpu k 80 none,
       cpu k 81 none,
       cpu k 82 none,
       cpu k 83 none]
  | .finish =>
      [cpu k 75 none]
  | .publish =>
      [cpu k 84 (some (.write,(Offset k.b.state k.g.trailer),16)),
       cpu k 85 (some (.write,(Offset (Offset k.b.state k.g.trailer) 16),8)),
       cpu k 86 none,
       cpu k 87 none]
  | .release base want order =>
      [cpu k 88 none,
       cpu k 89 (some (.write,(Offset (fp k.b) 112),8)),
       cpu k 90 none,
       cpu k 91 none,
       cpu k 92 none] ++
      freeEvents os k base want order
  | .success =>
      [cpu k 93 none,
       cpu k 94 none,
       cpu k 96 (some (.read,(Offset (fp k.b) 80),16)),
       cpu k 97 (some (.read,(Offset (fp k.b) 64),16)),
       cpu k 98 (some (.read,(Offset (fp k.b) 48),16)),
       cpu k 99 (some (.read,(Offset (fp k.b) 32),16)),
       cpu k 100 (some (.read,(Offset (fp k.b) 16),16)),
       cpu k 101 (some (.read,(fp k.b),16)),
       cpu k 102 none]
  | .failure =>
      [cpu k 95 none,
       cpu k 96 (some (.read,(Offset (fp k.b) 80),16)),
       cpu k 97 (some (.read,(Offset (fp k.b) 64),16)),
       cpu k 98 (some (.read,(Offset (fp k.b) 48),16)),
       cpu k 99 (some (.read,(Offset (fp k.b) 32),16)),
       cpu k 100 (some (.read,(Offset (fp k.b) 16),16)),
       cpu k 101 (some (.read,(fp k.b),16)),
       cpu k 102 none]


end Quic.HistoryReserve.ARM64
