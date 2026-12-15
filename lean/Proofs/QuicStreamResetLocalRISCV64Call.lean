import Proofs.QuicStreamResetLocalWindow
import Expected.QuicStreamResetLocalRISCV64Access
import Proofs.QuicStreamResetLocalRISCV64Prepare
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}


structure AtDrop (a : Invocation) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some a.callee.actualEntry
  link : t.regs.get? .x1 = some (continuation a.callee)
  ctl : Control a t
  frame : CallFrame a t

def callEvent (p : Buffers) : Event := event p 60

theorem invoke (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 60) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [callEvent p] s t ∧ AtDrop a t ∧
      ∀ i < p.extent, current a t i = current a s i := by
  let p := buffers a
  obtain ⟨dest,ret⟩ := e.link.targets e.incoming.1
  have target : address l.actualEntry 60 + sign_extend (m := 64) (68 : BitVec 21) =
      a.callee.actualEntry := by
    rw [dest,e.link.parent,address,BitVec.add_assoc]; rfl
  obtain ⟨run,next,fr⟩ := one_call e pc target
  have obs : observe (address l.actualEntry 60) 60 s = callEvent p := by
    unfold callEvent event p
    rw [e.link.parent]; rfl
  rw [obs] at run
  refine ⟨_,run,⟨next,?_,⟨?_,?_,?_,ctl.link,ctl.memory⟩,fr⟩,fun _ _ => rfl⟩
  · rw [ret,e.link.parent]
    simp (disch := decide) only [callStep,read_put_other,read_put]
    rfl
  · have h : s.regs.get? .x2 = some (frame p) := ctl.sp
    change (callStep _ _ s).regs.get? .x2 = some (frame p)
    simp (disch := decide) only [callStep,stage,read_put_other,h]
  · have h : s.regs.get? .x10 = some p.state := ctl.state
    change (callStep _ _ s).regs.get? .x10 = some p.state
    simp (disch := decide) only [callStep,stage,read_put_other,h]
  · have h : s.regs.get? .x11 = some p.offset := ctl.offset
    change (callStep _ _ s).regs.get? .x11 = some p.offset
    simp (disch := decide) only [callStep,stage,read_put_other,h]

end Quic.StreamResetLocal.RISCV64
