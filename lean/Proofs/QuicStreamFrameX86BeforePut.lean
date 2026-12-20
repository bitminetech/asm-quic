import Proofs.QuicStreamFramePutSlots
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86PutSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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
variable {ring : Load os.profile}

variable {j : Field} {fit : representable a.b.q}

theorem savedOutside (s : Cpu) (os : OS) : SavedOutside os.profile (saved s) := by
  cases os <;> simp [SavedOutside,saved,bodyStart,Quic.HeapAlloc.X86_64.OS.profile] <;> decide

structure Staged {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (j : Field) (t : Cpu) : Prop where
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (putSlots os.profile (saved a.initial))
  prior : j = .streamOffset → Encoded os.profile a.b fit .streamID (bytes t.mem)

structure BeforePut {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (j : Field) (t : Cpu) : Prop where
  active : Active a t (callOffset j.call)
  staged : Staged a fit j t
  arg : t.regs.rdi = (j.input a.b)
  cap : t.regs.rsi = (Field.cap os.profile a.b)
  out : t.regs.rdx = (j.out os.profile a.b)

theorem putLink (e : Loaded l a) (j : Field) :
    resume a.b j.call = continuation (a.calls (j.site os.profile)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut a fit j s) :
    let t := (invoke a.b j.call s)
    Path engine os.profile a.b [callEvent os.profile a.b j.call] s t ∧
      AtPut a j t ∧ Staged a fit j t := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child j.call.kind) = true := by
    rw [j.callKind]
    apply (z.executable _ _).2
    simp [putCode,Region.Contains]
    decide
  have path := invokePath j.call e act.frame act.pc act.live act.sp dest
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
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b j.call) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b j.call := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have bank := h.staged.bank.below hit low mem
  have prior : j = .streamOffset → Encoded os.profile a.b fit .streamID (bytes t.mem) :=
    fun eq => (h.staged.prior eq).below g low mem
  have pc : t.rip = a.b.child .varint := congrArg a.b.child j.callKind
  exact ⟨path,⟨frame,fit,bank.restrict (by simp),bank.capacity,pc,act.live,sp,
    h.arg,h.cap,h.out,ret.trans (putLink e j)⟩,bank,prior⟩

end Quic.StreamFrame.X86_64
