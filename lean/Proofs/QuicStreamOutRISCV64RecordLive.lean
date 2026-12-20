import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutRISCV64RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64RecordSetup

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

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

variable {c : Control}
open Quic.StreamFree.Registered (wordAt)

structure AtRecord (a : Invocation) (m : Bytes) (c : Control) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) (refSlots a c)
  pc : s.regs.get? .PC = some (a.b.child .record)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  kind : HasWord s 10 (refKind .linuxRV a.b)
  generation : HasWord s 11 (a.b.stream)
  slot : HasWord s 12 (refSlot .linuxRV a.b)
  packet : HasWord s 13 (a.b.packet)
  link : s.regs.get? .x1 = some (resume a.b (recordCall c))

theorem enterRecord (e : Loaded l a) (z : RecordImage a) (h : BeforeRecord l a m n c s) :
    let t := callStep l.actualEntry (callOffset (recordCall c)) (a.b.child (recordCall c).kind) s
    Path engine .linuxRV a.b [callEvent a.b (recordCall c)] s t ∧ AtRecord a m c t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath (recordCall c) e act.atSite
    (by rw [recordKind];exact z.aligned)
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have target : t.regs.get? .PC = some (a.b.child .record) :=
    pc.trans (congrArg some (congrArg a.b.child (recordKind c)))
  exact ⟨path,f,h.bank,target,sp.callKeep (by decide),h.kind.callKeep (by decide),
    h.generation.callKeep (by decide),h.slot.callKeep (by decide),h.packet.callKeep (by decide),ret⟩

theorem AtRecord.inputs (h : AtRecord a m c s) :
    wordAt (bytes a s) (refKind .linuxRV a.b) = c.kind ∧
    wordAt (bytes a s) (refSlot .linuxRV a.b) = a.b.q.slot.toBitVec.setWidth 64 := by
  have kind : (bodyStart .linuxRV + refKindOffset .linuxRV,c.kind) ∈ refSlots a c := by
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have slot : (bodyStart .linuxRV + refSlotOffset .linuxRV,a.b.q.slot.toBitVec.setWidth 64) ∈ refSlots a c := by
    exact List.mem_cons_self
  exact ⟨h.bank.value _ _ kind,h.bank.value _ _ slot⟩

theorem AtRecord.controls (h : AtRecord a m c s) :
    Installed .linuxRV a.b m (bytes a s) (controlSlots a) :=
  h.bank.drop.drop

end Quic.StreamOut.RISCV64
