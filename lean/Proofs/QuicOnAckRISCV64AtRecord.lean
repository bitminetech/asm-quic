import Expected.QuicOnAckRISCV64RecordImage
import Proofs.QuicOnAckRecordLink
import Proofs.QuicOnAckRISCV64Launch

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : Pass} {i : Address} {q : Request}

def recordSlots (slots : List (Nat × Address)) (i : Address) :=
  (recordInOffset .linuxRV,i)::slots

structure AtRecord (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (k : Pass) (i : Address) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop
    extends Launched (origin := origin) a m (recordSlots slots i) k.call s where
  conn : HasWord s 10 a.b.connection
  arg : HasWord s 11 (recordIn .linuxRV a.b)
  out : HasWord s 12 (recordOut .linuxRV a.b)

theorem enterRecord (e : Loaded l a) (z : RecordImage a) (h : Active (origin := origin) l a q s (callOffset k.call))
    (bank : Installed .linuxRV a.b m (bytes a s) (recordSlots slots i))
    (conn : HasWord s 10 a.b.connection)
    (arg : HasWord s 11 (recordIn .linuxRV a.b))
    (out : HasWord s 12 (recordOut .linuxRV a.b)) :
    let t := callStep l.actualEntry (callOffset k.call) (a.b.child k.call.kind) s
    Path engine .linuxRV a.b [callEvent a.b k.call] s t ∧ AtRecord (origin := origin) a m slots k i t := by
  intro t
  have can : (a.b.child k.call.kind).toNat % 4 = 0 := by
    rw [show k.call.kind = .recordAt by cases k <;> rfl]
    exact z.aligned
  have start := launch k.call e h bank can
  exact ⟨start.1,start.2,conn.callKeep (by decide),arg.callKeep (by decide),out.callKeep (by decide)⟩

open Quic.StreamFree.Registered (wordAt)

theorem AtRecord.input (h : AtRecord (origin := origin) a m slots k i s) (e : Loaded l a) :
    RecordAt.Registered.Input.mk (mappedBytes (mapping a s) (a.b.connection+2192) 8)
      (mappedBytes (mapping a s) (a.b.connection+2200) 8) (mappedBytes (mapping a s) (a.b.connection+2208) 8)
      (mappedBytes (mapping a s) (recordIn .linuxRV a.b) 8) = recordInput a.b m i := by
  have g := e.geometry
  have fit := subvalid g.scratch g.recordInHit
  have field (d : Nat) (ok : d+8 ≤ 2520) :
      mappedBytes (mapping a s) (a.b.connection + BitVec.ofNat 64 d) 8 =
        wordAt m (a.b.connection + BitVec.ofNat 64 d) :=
    (mappedWord (subvalid g.state (g.connHit ok (by decide))) rfl).trans (h.bank.field g ok)
  unfold recordInput
  refine inputEq ?_ ?_ ?_ ?_
  · exact field 2192 (by decide)
  · exact field 2200 (by decide)
  · exact field 2208 (by decide)
  · exact (mappedWord fit rfl).trans (h.bank.value _ _ List.mem_cons_self)

theorem recordTarget (k : Pass) (e : Loaded l a) :
    (a.calls (k.call.index .linuxRV)).actualEntry = a.b.child .recordAt := by
  rw [← k.call.target e.located]
  cases k <;> rfl

end Quic.OnAck.RISCV64
