import Proofs.QuicOnAckRISCV64HistoryResult
import Proofs.QuicOnAckRISCV64RetireLoop
import Proofs.QuicOnAckSentStorage

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)

def scannedHistory (a : Invocation) (q : Request) (k : SpaceID) (rs : List Range) (hist : List Receipt) :=
  let u := afterLargest a q k
  markRows q.space rs u (historyBase a.b u) hist

def scanEvidence (a : Invocation) (q : Request) (k : SpaceID) (rs : List Range)
    (hist rows : List Receipt) :=
  let d := decision a.b q k (bytes a a.initial)
  let top := largest a.b (bytes a a.initial)
  rows.foldl (reportSent q rs top) (scanReceipts q.space top rs hist ⟨d.flags,none⟩)

def scansLog (α : Type) (a : Invocation) (q : Request) (k : SpaceID) (rs : List Range)
    (hist : List Receipt) (es : SentLog α) :=
  beforeRecordsLog (Sum RecordLog (Sum RecordGone.RISCV64.History α)) a q k rs hist ++
    ((retireInitLog a.b).map Observation.step ++ es)

theorem scans (e : Loaded l a) (space : SpaceImage a) (img : RecordImage a) (code : GoneImage a)
    (y : GoneEnv a) (rest : Children RAMMachine)
    (input : Arguments a.b (bytes a a.initial) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (ranges : Ranges a.b q (bytes a a.initial) 0 rs)
    {hist rows : List Receipt} {ring : Ring}
    (table : Table a.b (afterLargest a q k) hist)
    (store : SentStorage a.b q rs ring rows (scannedHistory a q k rs hist)) :
    let initial := scannedHistory a q k rs hist
    let top := largest a.b (bytes a a.initial)
    ∃ es w t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (scansLog rest.Log a q k rs hist es) a.initial t ∧
      SentTrace rest.Log a q rs ring rows initial top 0 rows es ∧
      Retiring a.b q rs ring rows initial rows.length w ∧
      RingView a.b w ring rows.length ∧ Ranges a.b q w 0 rs ∧ largest a.b w = top ∧
      Sweep l a q k (bytes a a.initial) w (scanEvidence a q k rs hist rows) t 456 := by
  obtain ⟨fixed,eq,s,entry,head⟩ :=
    beforeRecords e space (recordChildren a (goneChildren y rest)) input nonempty fit k first key ranges table
  have facts := store.facts e.geometry
  obtain ⟨es,w,t,scan,trace,prior,kept,high,exit⟩ := retireAll e img code y rest facts fit fixed head
  change largest a.b (scannedHistory a q k rs hist) = largest a.b (bytes a a.initial) at eq
  rw [eq] at trace exit
  exact ⟨es,w,t,entry.append scan,trace,prior,facts.final prior,kept,high.trans eq,exit⟩

end Quic.OnAck.RISCV64
