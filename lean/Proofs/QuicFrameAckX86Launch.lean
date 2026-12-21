import Proofs.QuicFrameAckChange
import Proofs.QuicFrameAckX86Invoke
import Proofs.QuicFrameAckX86Setup

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots temps : Slots}

structure Launched (a : Invocation os) (m : Bytes) (slots temps : Slots)
    (j : Call) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Working os.profile a.b m (bytes s.mem) slots temps
  pc : s.rip = a.b.child j.kind
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = resume a.b j
  live : s.ms = none
  direction : s.flags.df = false

theorem launch {q : Input} (j : Call) (e : Loaded l a) (act : Active a q s (callOffset j))
    (bank : Working os.profile a.b m (bytes s.mem) slots temps)
    (dest : canonical (a.b.child j.kind) = true) :
    let t := invoke a.b j s
    Path engine os.profile a.b [callEvent os.profile a.b j] s t ∧ Launched a m slots temps j t := by
  intro t
  have path := invokePath j e act.frame act.pc act.live act.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [act.sp,top]
  have g := e.geometry
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b j) wr (by rw [← sp];rfl)
  have hit := g.linkSlot
  rw [show os.profile.stack = 8 by cases os <;> rfl] at hit
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b j := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨path,frame,bank.link g (by cases os <;> rfl) mem,rfl,sp,ret,act.live,act.direction⟩

end Quic.FrameAck.X86_64
