import Proofs.QuicOnAckARM64HistoryResult
import Proofs.QuicOnAckARM64RetireLoop
import Proofs.QuicOnAckSentStorage

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)

def scannedHistory (a : Invocation os) (q : Request) (k : SpaceID) (rs : List Range) (hist : List Receipt) :=
  let u := afterLargest a q k
  markRows q.space rs u (historyBase a.b u) hist

def scanEvidence (a : Invocation os) (q : Request) (k : SpaceID) (rs : List Range)
    (hist rows : List Receipt) :=
  let d := decision a.b q k (bytes a.initial.mem)
  let top := largest a.b (bytes a.initial.mem)
  rows.foldl (reportSent q rs top) (scanReceipts q.space top rs hist ⟨d.flags,none⟩)

def scansLog (α : Type) (a : Invocation os) (q : Request) (k : SpaceID) (rs : List Range)
    (hist : List Receipt) (es : SentLog α) :=
  beforeRecordsLog (Sum RecordLog (Sum RecordGone.ARM64.History α)) a q k rs hist ++
    ((retireInitLog a.b).map Observation.step ++ es)

theorem scans (e : Loaded l a) (space : SpaceImage a) (img : RecordImage a) (code : GoneImage a)
    (y : GoneEnv a) (rest : Children Arm64.State)
    (input : Arguments a.b (bytes a.initial.mem) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (ranges : Ranges a.b q (bytes a.initial.mem) 0 rs)
    {hist rows : List Receipt} {ring : Ring}
    (table : Table a.b (afterLargest a q k) hist)
    (store : SentStorage a.b q rs ring rows (scannedHistory a q k rs hist)) :
    let initial := scannedHistory a q k rs hist
    let top := largest a.b (bytes a.initial.mem)
    ∃ es w t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (scansLog rest.Log a q k rs hist es) a.initial t ∧
      SentTrace rest.Log a q rs ring rows initial top 0 rows es ∧
      Retiring a.b q rs ring rows initial rows.length w ∧
      RingView a.b w ring rows.length ∧ Ranges a.b q w 0 rs ∧ largest a.b w = top ∧
      Sweep a q k (bytes a.initial.mem) w (scanEvidence a q k rs hist rows) t 536 := by
  obtain ⟨fixed,eq,s,entry,head⟩ :=
    beforeRecords e space (recordChildren a (goneChildren y rest)) input nonempty fit k first key ranges table
  have facts := store.facts e.geometry
  obtain ⟨es,w,t,scan,trace,prior,kept,high,exit⟩ := retireAll e img code y rest facts fit fixed head
  change largest a.b (scannedHistory a q k rs hist) = largest a.b (bytes a.initial.mem) at eq
  rw [eq] at trace exit
  exact ⟨es,w,t,entry.append scan,trace,prior,facts.final prior,kept,high.trans eq,exit⟩

end Quic.OnAck.ARM64
