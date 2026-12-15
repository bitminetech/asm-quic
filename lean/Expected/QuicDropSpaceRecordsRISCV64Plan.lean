import Expected.QuicDropSpaceRecordsRISCV64Body

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Registered (conn offset active)
def fp (k : Public) := frameStack k.b.sp
def cell (k : Public) (i : Nat) := relativeAddress (fp k) i
def connection (k : Public) := conn k.b k.q
def atInfo (k : Public) (i : Nat) := offset k.b.state (k.r.infoOffset i)
def paid (k : Public) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let row := k.record i
    paid k i + (if row.live && (row.space == k.q.space) && row.flight then row.size else 0)


def saves (k : Public) := bare k 0 :: (List.range 13).map fun i => wr k (2+2 * i) (cell k (8 * i))
def restores (k : Public) :=
  ((List.range 13).map fun i => rd k (216+2 * i) (cell k (8 * i))) ++ [bare k 242,bare k 244]
def initRows (k : Public) := [bare k 28,rd k 30 k.b.request,bare k 32,rd k 34 (k.b.request+8),bare k 38]
def guardRows (k : Public) := [bare k 40,rd k 44 (connection k+2216),bare k 48]
def lookupRows (k : Public) :=
  [bare k 52,wr k 54 (cell k 112),bare k 56,bare k 58,bare k 60,bare k 62]
def probeRows (k : Public) (i : Nat) :=
  [rd k 66 (cell k 120),bare k 68,bare k 70,rd k 72 (atInfo k i),bare k 76,bare k 80,bare k 84]
def selectRows (k : Public) := [bare k 88,bare k 92,bare k 96]
def clearRows (k : Public) (i : Nat) :=
  [bare k 100,bare k 102,bare k 106,bare k 108,wr k 112 (atInfo k i),bare k 116,bare k 120,bare k 124]
def subRows (k : Public) :=
  [bare k 128,bare k 130,bare k 132,bare k 136,rd k 140 (connection k+2224),bare k 144,bare k 148]
def storeRows (k : Public) := [bare k 154,wr k 158 (connection k+2224),bare k 162]
def spaceRows (k : Public) := [bare k 164,wr k 166 (cell k 112),bare k 168,bare k 170,bare k 172]
def zeroRows (k : Public) :=
  [rd k 176 (cell k 120),bare k 178,wr k 180 (offset k.b.state (spaceOutstanding k.q)),
   bare k 184,rd k 188 (connection k+2216),bare k 192]
def tidyRows (k : Public) :=
  [bare k 196,rd k 200 (connection k+2192),bare k 204,bare k 208,bare k 210]

def recordTrace (k : Public) : List TraceEvent :=
  let b := k.b.base-672
  let pcs := Quic.RecordAt.RISCV64.offsets.map (fun i => some (b + BitVec.ofNat 64 i))
  let fields : List (Option Address) := [some (connection k+2208),some (cell k 112),
    some (connection k+2200),some (connection k+2192),some (cell k 120)]
  (List.range 15).map fun i =>
    ((pcs[i]!).getD 0,
      (if i = 1 then fields[0]! else if i = 2 then fields[1]! else if i = 4 then fields[2]!
       else if i = 10 then fields[3]! else none).map (·,8),
      if i = 12 then (fields[4]!).map (·,8) else none)
def spaceTrace (k : Public) : List TraceEvent :=
  let b := k.b.base-2544
  [(b,some (cell k 112,8),none),(b+2,none,none),(b+6,none,none),(b+10,none,none),
    (b+14,none,some (cell k 120,8)),(b+16,none,none),(b+18,none,none)]
open Quic.RingTidy.RISCV64 (event scanEvents) in
def tidyTrace (k : Public) : List TraceEvent :=
  let b := k.b.base-48
  let m := connection k+2200
  project ([event b 0 (some (m+0,8)) none,event b 2 (some (m+8,8)) none,event b 4 (some (m+16,8)) none] ++
    scanEvents b (offset k.b.state k.r.records) (active k) k.r.capacity k.r.head k.r.count ++
    [event b 34 none (some (m+8,8)),event b 36 none (some (m+16,8)),event b 38 none none,event b 40 none none])

def debit (k : Public) (i : Nat) (size : Nat) :=
  subRows k ++ ((if k.bytesInFlight - paid k i < size then [bare k 152] else []) ++ storeRows k)
def choose (k : Public) (i : Nat) (row : PublicRecord) :=
  if row.live then selectRows k ++
    (if row.space = k.q.space then clearRows k i ++ (if row.flight then debit k i row.size else []) else [])
  else []
def visit (k : Public) (i : Nat) :=
  guardRows k ++ ((lookupRows k ++ recordTrace k) ++ (probeRows k i ++ choose k i (k.record i)))
def lastRows (k : Public) :=
  guardRows k ++ ((spaceRows k ++ spaceTrace k) ++
    (zeroRows k ++ ((if k.r.count = 0 then [] else tidyRows k ++ tidyTrace k) ++ [bare k 214])))
def schedule : Registered.Schedule TraceEvent :=
  ⟨fun k => saves k ++ initRows k,visit,fun k => lastRows k ++ restores k⟩


end Quic.DropSpaceRecords.RISCV64
