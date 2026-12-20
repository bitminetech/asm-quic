import Proofs.QuicAppFramesRecordSlots
import Expected.QuicAppFramesRISCV64RecordCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64ThroughMark

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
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

variable {c : Recorded}
open Quic.StreamFree.Registered (wordAt)

def refSlots (a : Invocation) (c : Recorded) := (152,c.payload a.b)::(144,c.control.kind)::controlSlots a

structure BeforeRecord (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat)
    (c : Recorded) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset (recordCall c)) n
  bank : Installed .linuxRV a.b m (bytes a s) (refSlots a c)
  packet : HasWord s 10 (a.b.packet)
  kind : HasWord s 11 (refKind .linuxRV a.b)

structure AtRecord (a : Invocation) (m : Bytes) (c : Recorded) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) (refSlots a c)
  pc : s.regs.get? .PC = some (a.b.child .record)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  packet : HasWord s 10 (a.b.packet)
  kind : HasWord s 11 (refKind .linuxRV a.b)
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
  exact ⟨path,f,h.bank,target,sp.callKeep (by decide),h.packet.callKeep (by decide),h.kind.callKeep (by decide),ret⟩

theorem AtRecord.inputs (h : AtRecord a m c s) :
    wordAt (bytes a s) (refKind .linuxRV a.b) = c.control.kind ∧
    wordAt (bytes a s) (refValue .linuxRV a.b) = c.payload a.b := by
  have kind : (bodyStart .linuxRV + refKindOffset .linuxRV,c.control.kind) ∈ refSlots a c := by
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have slot : (bodyStart .linuxRV + refValueOffset .linuxRV,c.payload a.b) ∈ refSlots a c := by
    exact List.mem_cons_self
  exact ⟨h.bank.value _ _ kind,h.bank.value _ _ slot⟩

theorem AtRecord.controls (h : AtRecord a m c s) :
    Installed .linuxRV a.b m (bytes a s) (controlSlots a) :=
  h.bank.drop.drop

end Quic.AppFrames.RISCV64
