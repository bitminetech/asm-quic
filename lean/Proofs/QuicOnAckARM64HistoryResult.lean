import Proofs.QuicOnAckARM64Scan
import Proofs.QuicOnAckMarked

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

theorem historyCorrect (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    (input : Arguments a.b (bytes a.initial.mem) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (ranges : Ranges a.b q (bytes a.initial.mem) 0 rs)
    {rows : List Receipt} (table : Table a.b (afterLargest a q k) rows) :
    let m := bytes a.initial.mem
    let d := decision a.b q k m
    let u := afterLargest a q k
    let mem := markRows q.space rs u (historyBase a.b u) rows
    let result := scanReceipts q.space (largest a.b m) rs rows ⟨d.flags,none⟩
    Ranges a.b q mem 0 rs ∧ largest a.b mem = largest a.b m ∧
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (beforeRecordsLog rest.Log a q k rs rows) a.initial t ∧
      Sweep a q k m mem result t 320 ∧
      Rows a.b (bytes t.mem) (historyBase a.b u) (rows.map (Receipt.checked q.space rs)) ∧
      (rows.map (Receipt.checked q.space rs)).map (fun r => r.retained.row) =
        (rows.map (fun r => r.retained.row)).map (fun row => { row with
          acknowledged := row.acknowledged ||
            (Ack.mk q.space.toNat rs q.delay).covers row.space row.number }) := by
  obtain ⟨fixed,eq,t,path,h⟩ := beforeRecords e z rest input nonempty fit k first key ranges table
  exact ⟨fixed,eq,t,path,h,table.result e.geometry q.space rs h.bank,Receipt.checkedRows _ _ _ _⟩

end Quic.OnAck.ARM64
