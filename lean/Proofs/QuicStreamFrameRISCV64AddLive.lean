import Proofs.QuicStreamFrameAddArea
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RefAll

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

structure AtAdd (a : Invocation) (fit : representable a.b.q)
    (s : RAMMachine) : Prop where
  frame : CallFrame a s s
  stage : Staging .linuxRV a.b fit (bytes a a.initial) (bytes a s) (saved a.initial)
  pair : RefPair .linuxRV a.b fit (bytes a s)
  pc : s.regs.get? .PC = some (a.b.child .append)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (resume a.b .addRef)
  packet : HasWord s 21 a.b.packet
  report : HasWord s 23 a.b.report
  count : HasWord s 24 (lengthValue a.b.q fit)
  total : HasWord s 22 (frameSize a.b.q fit)
  first : HasWord s 10 a.b.packet
  second : HasWord s 11 (localPtr .linuxRV a.b 64)

theorem enterAdd (e : Loaded l a) (dest : (a.b.child .append).toNat % 4 = 0) (h : BeforeAdd l a fit s) :
    let t := callStep l.actualEntry (callOffset .addRef) (a.b.child .append) s
    Path engine .linuxRV a.b [callEvent a.b .addRef] s t ∧ AtAdd a fit t := by
  intro t
  have act := h.exitAt
  obtain ⟨path,pc,f,ret⟩ := invokePath .addRef e act.pc dest
  have frame : CallFrame a t t := ⟨f.regs,f.ram,f.retains,.refl _⟩
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Quic.Put24.Contract.Profile.stack] using act.sp
  exact ⟨path,frame,h.stage,h.pair,pc,sp.callKeep (by decide),ret,
    h.packet.callKeep (by decide),h.report.callKeep (by decide),h.count.callKeep (by decide),
    h.total.callKeep (by decide),h.first.callKeep (by decide),h.second.callKeep (by decide)⟩

theorem AtAdd.usedWord (h : AtAdd a fit s) (e : Loaded l a) :
    mappedBytes (mapping a s) (a.b.packet+48) 8 = a.b.q.gate.referenceCount.toBitVec :=
  (mappedWord (subvalid e.geometry.record e.geometry.usedRange) rfl).trans
    (h.stage.ready.used e.geometry e.fields (fun _ ok => mappedWord ok rfl))

end Quic.StreamFrame.RISCV64
