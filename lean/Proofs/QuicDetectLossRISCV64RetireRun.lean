import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossRISCV64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireAdvance
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

def retireBack (p : Buffers) : List Event := [event p 446]

theorem retire_back (e : Loaded l a) (h : Scanning a s i 446) :
    ∃ t, Steps (buffers a).entry (retireBack (buffers a)) s t ∧ Scanning a t i 196 := by
  let p := buffers a
  have pc : At (a := a) l s 446 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have jump := one_jal (dest := 196) e pc (by decide) (-250) rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep l.actualEntry 446 s (address l.actualEntry 196)
  refine ⟨t,?_,⟨⟨jump_keeps (h.sp) (by decide) (by decide),jump.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact jump.2.pc,h.bound,h.progress,
    jump_keeps (h.base) (by decide) (by decide),
    jump_keeps (h.index) (by decide) (by decide),
    jump_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.jumpStep,
    jump_keeps (h.ptr) (by decide) (by decide),
    jump_keeps (h.number) (by decide) (by decide),
    jump_keeps (h.delay) (by decide) (by decide),
    jump_keeps (h.cutoff) (by decide) (by decide),
    jump_keeps (h.latest) (by decide) (by decide),
    jump_keeps (h.cursor) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining⟩⟩
  unfold retireBack event
  rw [show p.entry = l.actualEntry from buffer_entry e]
  exact jump.1

def RetireWitness (a : Invocation) (d : Children l) (s : RAMMachine)
    (log : RecordGone.RISCV64.History) (t : RAMMachine) :=
  ∃ b, RetireContext a d s b ∧ ∃ z : RecordGone.RISCV64.Deployment (d.load .retire) b,
    RecordGone.RISCV64.Completed b z log t

theorem retire_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (lost : retireSlot a.input.x item = true)
    (code : RetireImage a d) (y : RetireEnv a d)
    (h : Tracking a s i item 424 (prefixCursor a.input.x (i+1))) :
    ∃ u v t log, Steps (buffers a).entry (retireSetup (buffers a)) s u ∧ RetireStart a u i item ∧
      RetireRun y u log v ∧ Steps (buffers a).entry (retireBack (buffers a)) v t ∧
      Scanning a t (i+1) 196 ∧ log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent) ∧
      RetireWitness a d u log v := by
  obtain ⟨u,start,hu⟩ := retire_start e h
  obtain ⟨log,v,call,b,ctx,done⟩ := hu.execute e valid store lost code y
  obtain ⟨hv,bound⟩ := hu.advance e valid lost ctx done
  obtain ⟨t,back,ht⟩ := retire_back e hv
  exact ⟨u,v,t,log,start,hu,call,back,ht,bound,b,ctx,_,done⟩

end Quic.DetectLoss.Machine.RISCV64
