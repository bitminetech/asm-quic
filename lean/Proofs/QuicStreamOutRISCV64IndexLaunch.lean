import Proofs.QuicStreamOutIndexReplay
import Proofs.QuicStreamOutRISCV64IndexSetup

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

structure LiveIndex (a : Invocation) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .index)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (resume a.b .lookup)
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (indexSlots a)
  sp : HasWord t 2 (childSP .linuxRV a.b)
  arena : HasWord t 25 (a.b.arena)
  packet : HasWord t 21 (a.b.packet)
  stream : HasWord t 18 (a.b.stream)
  connection : HasWord t 9 (a.b.connection)
  cursor : HasWord t 19 (a.b.cursor)
  limit : HasWord t 20 (a.b.cursor + BitVec.ofNat 64 a.b.q.room)
  report : HasWord t 26 (a.b.report)
  space : HasWord t 24 (a.b.request+16)
  start : HasWord t 27 (a.b.cursor)
  table : HasWord t 10 (tablePtr a.b)
  input : HasWord t 11 (indexInput .linuxRV a.b)
  output : HasWord t 12 (indexOutput .linuxRV a.b)

theorem enterIndex (e : Loaded l a) (h : BeforeIndex (l := l) a s)
    (dest : (a.b.child .index).toNat % 4 = 0) :
    ∃ t, Path engine .linuxRV a.b [callEvent a.b .lookup] s t ∧ LiveIndex a t := by
  obtain ⟨path,pc,f,ret⟩ := invokePath .lookup e h.atSite dest
  refine ⟨_,path,pc,f,ret,h.bank,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have sp : HasWord s 2 (childSP .linuxRV a.b) := by
      rw [childSP,show (Quic.Put24.Contract.Profile.linuxRV).stack = 0 from rfl]
      simpa using h.sp
    exact sp.callKeep (by decide)
  · exact h.arena.callKeep (by decide)
  · exact h.packet.callKeep (by decide)
  · exact h.stream.callKeep (by decide)
  · exact h.connection.callKeep (by decide)
  · exact h.cursor.callKeep (by decide)
  · exact h.limit.callKeep (by decide)
  · exact h.report.callKeep (by decide)
  · exact h.space.callKeep (by decide)
  · exact h.start.callKeep (by decide)
  · exact h.table.callKeep (by decide)
  · exact h.input.callKeep (by decide)
  · exact h.output.callKeep (by decide)

def indexEntryLog (a : Invocation) : List Event :=
  observe a.b.entry 0 a.initial :: (indexPrefix a.b ++ [callEvent a.b .lookup])

theorem launchIndex (e : Loaded l a) (c : Children RAMMachine)
    (dest : (a.b.child .index).toNat % 4 = 0) :
    ∃ t, Route engine .linuxRV a.b c ((indexEntryLog a).map Observation.step) a.initial t ∧
      LiveIndex a t := by
  obtain ⟨u,head,h⟩ := indexSetup e c
  obtain ⟨t,call,live⟩ := enterIndex e h dest
  refine ⟨t,?_,live⟩
  rw [indexEntryLog,List.map_cons,List.map_append]
  exact .append head (.block call (callScope e .lookup))

end Quic.StreamOut.RISCV64
