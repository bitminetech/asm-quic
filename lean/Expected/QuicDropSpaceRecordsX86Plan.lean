import Models.QuicDropSpaceRecordsX86_64
import Expected.QuicDropSpaceRecordsBaseline
import Expected.QuicRecordAtX86Baseline
import Expected.QuicSetLossTimerRFCX86_64Space
import Expected.QuicRingTidyX86Trace

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Public Buffers conn offset active)

abbrev Row := Nat × Access
def lengths : List Nat := [1,1,2,2,2,2,4,3,3,3,4,3,7,2,3,5,3,5,5,5,5,3,3,4,7,2,3,4,6,3,2,3,7,4,3,4,3,2,4,7,3,2,2,7,5,3,5,5,5,5,5,4,11,8,2,7,7,3,5,2,4,2,2,2,2,1,1,1]
def site (k : Public) (i : Nat) := addr k.b.base offsets[i]!
def bare (k : Public) (i : Nat) : Row := (i,site k i,lengths[i]!,none,none)
def read (k : Public) (i : Nat) (p : Val) : Row := (i,site k i,lengths[i]!,some (p,8),none)
def write (k : Public) (i : Nat) (p : Val) : Row := (i,site k i,lengths[i]!,none,some (p,8))
def events (xs : List Row) := xs.map Prod.snd
def fp (k : Public) := k.b.sp-112
def link (k : Public) := fp k
def arg (k : Public) := fp k+40
def out (k : Public) := fp k+48
def connection (k : Public) := conn k.b k.q
def atInfo (k : Public) (i : Nat) := offset k.b.state (k.r.infoOffset i)
def paid (k : Public) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let row := k.record i
    paid k i + (if row.live && (row.space == k.q.space) && row.flight then row.size else 0)

def beginRows (k : Public) : List Row :=
  [write k 0 (fp k+104),write k 1 (fp k+96),write k 2 (fp k+88),write k 3 (fp k+80),
   write k 4 (fp k+72),write k 5 (fp k+64),bare k 6,bare k 7,read k 8 k.b.request,bare k 9,
   read k 10 (k.b.request+8),bare k 11]
def guardRows (k : Public) := [read k 12 (connection k+2216),bare k 13]
def lookupRows (k : Public) :=
  [bare k 14,write k 15 (arg k),bare k 16,bare k 17,bare k 18,write k 19 (link k)]
def probeRows (k : Public) (i : Nat) :=
  [read k 20 (out k),bare k 21,bare k 22,read k 23 (atInfo k i),bare k 24,bare k 25]
def selectRows (k : Public) := [bare k 26,bare k 27,bare k 28,bare k 29,bare k 30]
def clearRows (k : Public) (i : Nat) :=
  [bare k 31,bare k 32,write k 33 (atInfo k i),bare k 34,bare k 35,bare k 36,bare k 37]
def subRows (k : Public) := [bare k 38,read k 39 (connection k+2224),bare k 40,bare k 41]
def storeRows (k : Public) := [write k 43 (connection k+2224),bare k 44]
def spaceRows (k : Public) := [bare k 45,write k 46 (arg k),bare k 47,bare k 48,write k 49 (link k)]
def zeroRows (k : Public) := [read k 50 (out k),bare k 51,write k 52 (offset k.b.state (spaceOutstanding k.q)),
    read k 53 (connection k+2216),bare k 54]
def tidyRows (k : Public) := [bare k 55,read k 56 (connection k+2192),bare k 57,write k 58 (link k)]
def endRows (k : Public) :=
  [bare k 59,bare k 60,read k 61 (fp k+64),read k 62 (fp k+72),read k 63 (fp k+80),
   read k 64 (fp k+88),read k 65 (fp k+96),read k 66 (fp k+104),read k 67 k.b.sp]

abbrev LeafEvent := Quic.RecordAt.X86_64.TraceEvent
def widen (xs : List LeafEvent) (ns : List Nat) : List Access :=
  List.zipWith (fun e n => (e.1,n,e.2)) xs ns
def recordTrace (k : Public) := widen (Quic.RecordAt.X86_64.expectedTrace
  (k.b.base-736) (connection k) (arg k) (out k) (link k)) [7,3,3,7,4,4,7,3,2,1]
def spaceTrace (k : Public) : List LeafEvent :=
  let b := k.b.base-2656
  [(b,some (arg k,8),none),(b+3,none,none),(b+10,none,none),
   (b+16,none,some (out k,8)),(b+19,none,none),(b+21,some (link k,8),none)]
def slotAddress (k : Public) (j : Nat) :=
  (BitVec.ofNat 64 j <<< (7 : Nat)) + offset k.b.state k.r.records + 16
def tidyTrace (k : Public) : List Access :=
  let b := k.b.base-80
  let m := connection k+2200
  [(b,3,some (m,8),none),(b+3,4,some (m+8,8),none),(b+7,4,some (m+16,8),none)] ++
  (Quic.RingTidy.X86_64.scanTrace b (slotAddress k) (active k) k.r.capacity k.r.head k.r.count ++
   [(b+55,4,none,some (m+8,8)),(b+59,4,none,some (m+16,8)),
    (b+63,2,none,none),(b+65,1,some (link k,8),none)])

def debit (k : Public) (i : Nat) (size : Nat) :=
  events (subRows k) ++ ((if k.bytesInFlight - paid k i < size then events [bare k 42] else []) ++
    events (storeRows k))
def choose (k : Public) (i : Nat) (row : PublicRecord) :=
  if row.live then events (selectRows k) ++
    (if row.space = k.q.space then events (clearRows k i) ++ (if row.flight then debit k i row.size else []) else [])
  else []
def visit (k : Public) (i : Nat) :=
  events (guardRows k) ++ (events (lookupRows k) ++ (recordTrace k ++
    (events (probeRows k i) ++ choose k i (k.record i))))
def finish (k : Public) :=
  events (guardRows k) ++ (events (spaceRows k) ++ (widen (spaceTrace k) [3,7,6,3,2,1] ++
  (events (zeroRows k) ++ ((if k.r.count = 0 then [] else events (tidyRows k) ++ tidyTrace k) ++
  events (endRows k)))))
def schedule : Registered.Schedule Access := ⟨fun k => events (beginRows k),visit,finish⟩

def activeFetch (b : Val) (s : Cpu) : Option Instr :=
  if (s.rip-b).toNat < 255 then fetchBody b s
  else if (s.rip-(b-736)).toNat < 41 then Quic.RecordAt.X86_64.fetch (b-736) s
  else if (s.rip-(b-2656)).toNat < 22 then Quic.Space.X86_64.fetch (b-2656) s
  else if (s.rip-(b-80)).toNat < 66 then Quic.RingTidy.X86_64.fetch (b-80) s
  else none

def advance (b : Val) (s : Cpu) : Option Cpu := (activeFetch b s).map (fun i => step i s)

inductive Route (b : Val) : Cpu → List Access → Cpu → Prop where
  | single {s : Cpu} {i : Instr} : s.ms = none → fetchBody b s = some i → (s.rip-b).toNat < 255 →
      Route b s [observe s i] (step i s)
  | done (s) : Route b s [] s
  | record {s : Cpu} {r w x : Val → Prop} : Quic.RecordAt.X86_64.EqualEntry s (b-736) r w x →
      Quic.RecordAt.Registered.Position (Quic.RecordAt.X86_64.inputWords s) →
      s.mem.readSize .q s.regs.rsp = b+65 →
      Quic.RecordAt.X86_64.runFetched (b-736) s 10 = some (Quic.RecordAt.X86_64.call s) →
      Route b s (widen (Quic.RecordAt.X86_64.modeledTrace s) [7,3,3,7,4,4,7,3,2,1])
        (Quic.RecordAt.X86_64.call s)
  | space {s t : Cpu} {xs : List LeafEvent} :
      Quic.SetLossTimer.RFC9002.X86_64.SpaceEntry (b-2656) s →
      s.mem.readSize .q s.regs.rsp = b+186 →
      Quic.Space.X86_64.Fetched (b-2656) s xs t → xs.length = 6 →
      (∀ e ∈ xs, (e.1-(b-2656)).toNat < 22) →
      t.rip = b+186 → Route b s (widen xs [3,7,6,3,2,1]) t
  | tidy {s t : Cpu} {xs : List Access} : Quic.RingTidy.X86_64.ExecutionEntry (b-80) s →
      s.mem.readSize .q s.regs.rsp = b+238 →
      Quic.RingTidy.X86_64.Fetched (b-80) xs s t →
      (∀ e ∈ xs, (e.1-(b-80)).toNat < 66) →
      t.rip = b+238 → Route b s xs t
  | append {s t u xs ys} : Route b s xs t → Route b t ys u → Route b s (xs ++ ys) u

end Quic.DropSpaceRecords.X86_64
