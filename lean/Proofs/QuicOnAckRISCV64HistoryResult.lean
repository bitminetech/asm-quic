import Proofs.QuicOnAckRISCV64Scan
import Proofs.QuicOnAckMarked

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

theorem historyCorrect (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (input : Arguments a.b (bytes a a.initial) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (ranges : Ranges a.b q (bytes a a.initial) 0 rs)
    {rows : List Receipt} (table : Table a.b (afterLargest a q k) rows) :
    let m := bytes a a.initial
    let d := decision a.b q k m
    let u := afterLargest a q k
    let mem := markRows q.space rs u (historyBase a.b u) rows
    let result := scanReceipts q.space (largest a.b m) rs rows ⟨d.flags,none⟩
    Ranges a.b q mem 0 rs ∧ largest a.b mem = largest a.b m ∧
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (beforeRecordsLog rest.Log a q k rs rows) a.initial t ∧
      Sweep l a q k m mem result t 272 ∧
      Rows a.b (bytes a t) (historyBase a.b u) (rows.map (Receipt.checked q.space rs)) ∧
      (rows.map (Receipt.checked q.space rs)).map (fun r => r.retained.row) =
        (rows.map (fun r => r.retained.row)).map (fun row => { row with
          acknowledged := row.acknowledged ||
            (Ack.mk q.space.toNat rs q.delay).covers row.space row.number }) := by
  obtain ⟨fixed,eq,t,path,h⟩ := beforeRecords e z rest input nonempty fit k first key ranges table
  exact ⟨fixed,eq,t,path,h,table.result e.geometry q.space rs h.bank,Receipt.checkedRows _ _ _ _⟩

end Quic.OnAck.RISCV64
