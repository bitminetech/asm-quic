import Proofs.QuicStreamOutRISCV64MarkSetup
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

structure AtMark (a : Invocation) (m : Bytes) (c : Control) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)
  pc : s.regs.get? .PC = some (a.b.child .mark)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  flags : HasWord s 10 (a.b.packet+40)
  link : s.regs.get? .x1 = some (resume a.b (markCall c))

theorem enterMark (e : Loaded l a) (z : MarkImage a) (h : BeforeMark l a m n c s) :
    let t := callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s
    Path engine .linuxRV a.b [callEvent a.b (markCall c)] s t ∧ AtMark a m c t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath (markCall c) e act.atSite
    (by rw [markKind];exact z.aligned)
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have target : t.regs.get? .PC = some (a.b.child .mark) :=
    pc.trans (congrArg some (congrArg a.b.child (markKind c)))
  exact ⟨path,f,h.bank,target,sp.callKeep (by decide),h.flags.callKeep (by decide),ret⟩

theorem markResume (e : Loaded l a) (c : Control) :
    resume a.b (markCall c) = continuation (a.calls (markSite .linuxRV c)) := by
  rw [resume_eq e,markIndex]

theorem AtMark.flagWord {w : UInt64} (h : AtMark a m c s) (e : Loaded l a)
    (value : wordAt m (a.b.packet+40) = w.toBitVec) :
    mappedBytes (mapping a s) (a.b.packet+40) 8 = w.toBitVec :=
  (mappedWord (subvalid e.geometry.record e.geometry.packetFlagsRange) rfl).trans
    ((sameWord e.geometry.record e.geometry.packetFlagsRange (fun _ => h.bank.record e.geometry)).trans value)

end Quic.StreamOut.RISCV64
