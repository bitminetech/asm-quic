import Proofs.QuicStreamTellNested
import Proofs.QuicStreamTellX86Invoke
import Proofs.QuicStreamTellX86Prepare

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {slots : List (Nat × Address)}

structure Active (a : Invocation os) (t : Cpu) (i : Nat) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 i
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  actions : t.regs.r14 = a.b.actions
  stream : t.regs.rbp = a.b.stream
  connection : t.regs.rbx = a.b.connection
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

structure Launched (a : Invocation os) (m : Bytes) (slots : List (Nat × Address))
    (j : Call) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) slots
  pc : s.rip = a.b.child j.kind
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = resume a.b j
  live : s.ms = none
  direction : s.flags.df = false

theorem launch (j : Call) (e : Loaded l a) (act : Active a s (callOffset j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (dest : canonical (a.b.child j.kind) = true) :
    let t := invoke a.b j s
    Path engine os.profile a.b [callEvent os.profile a.b j] s t ∧ Launched a m slots j t := by
  intro t
  have path := invokePath j e act.frame act.pc act.live act.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [act.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b j) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b j := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨path,frame,bank.below hit low mem,rfl,sp,ret,act.live,act.direction⟩

end Quic.StreamTell.X86_64
