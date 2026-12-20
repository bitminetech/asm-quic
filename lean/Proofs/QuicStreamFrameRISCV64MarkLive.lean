import Proofs.QuicStreamFrameMark
import Expected.QuicStreamFrameRISCV64MarkCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ThroughAdd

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

structure AtMark (a : Invocation) (fit : representable a.b.q)
    (s : RAMMachine) : Prop where
  frame : CallFrame a s s
  record : Recorded .linuxRV a.b fit (bytes a a.initial) (bytes a s)
  keep : Retained .linuxRV a.b fit (bytes a s) (saved a.initial)
  pc : s.regs.get? .PC = some (a.b.child .mark)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (resume a.b .elicit)
  report : HasWord s 23 a.b.report
  count : HasWord s 24 (lengthValue a.b.q fit)
  total : HasWord s 22 (frameSize a.b.q fit)
  flags : HasWord s 10 (a.b.packet+40)

def markEntryLog (b : Buffers) : List Event :=
  [⟨address b.entry 356,fetchWidth (address b.entry 356) 356,[]⟩,callEvent b .elicit]

theorem markEntryScope (e : Loaded l a) : Scoped .linuxRV a.b (markEntryLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 356) (by change 356 + _ ≤ 424;unfold fetchWidth;split <;> decide)
    (by unfold fetchWidth;split <;> decide) noAccess)
    (callScope e .elicit)

theorem enterMark (e : Loaded l a) (dest : (a.b.child .mark).toNat % 4 = 0) (h : AfterAdd l a fit s) :
    ∃ t, Path engine .linuxRV a.b (markEntryLog a.b) s t ∧ AtMark a fit t := by
  have act := h.exitAt
  obtain ⟨mv,pc⟩ := one_addi e act.pc (src := 21) (dst := 10) (by decide +kernel)
    (inst356 s (e.controls _ act.pc.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
  let u := regStep l.actualEntry 356 s 10 (a.b.packet+40)
  change At (a := a) l u 360 s at pc
  have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  let t := callStep l.actualEntry (callOffset .elicit) (a.b.child .mark) u
  obtain ⟨path,entry,f,ret⟩ := invokePath .elicit e pc dest
  have frame : CallFrame a t t := ⟨f.regs,f.ram,f.retains,.refl _⟩
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Quic.Put24.Contract.Profile.stack] using act.sp
  have pre := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 356,fetchWidth (address l.actualEntry 356) 356,[]⟩] s u at pre
  rw [← e.located.entry] at pre
  have keep {i : Nat} {y : Address} (old : HasWord s i y) (ne : xreg i ≠ xreg 10) (n1 : xreg i ≠ .x1) :
      HasWord t i y := by
    have prev : HasWord u i y := old.regKeep ne
    exact prev.callKeep n1
  exact ⟨t,pre.append path,frame,h.record,h.keep,entry,keep sp (by decide) (by decide),ret,
    keep h.report (by decide) (by decide),keep h.count (by decide) (by decide),
    keep h.total (by decide) (by decide),arg.callKeep (by decide)⟩

theorem AtMark.flagWord (h : AtMark a fit s) (e : Loaded l a) :
    mappedBytes (mapping a s) (a.b.packet+40) 8 = a.b.q.gate.packetFlags.toBitVec :=
  (mappedWord (subvalid e.geometry.record e.geometry.flagRange) rfl).trans
    (h.record.flags e.geometry e.fields (fun _ ok => mappedWord ok rfl))

end Quic.StreamFrame.RISCV64
