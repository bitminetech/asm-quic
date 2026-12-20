import Proofs.QuicAppFramesPutSlots
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86PutReturn

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {j : Field} {m : Bytes} {n : Nat}

def staged (a : Invocation os) (j : Field) := putSlots os.profile a.b j (gateSlots a j.control)

theorem available (a : Invocation os) (j : Field) :
    (bodyStart os.profile+8,(8 : Address)) ∈ gateSlots a j.control := by
  cases os <;> cases j <;> simp [gateSlots,Field.control,controlSlots,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]

theorem spaceForInput (a : Invocation os) (j : Field) :
    ∀ d ∈ (gateSlots a j.control).map Prod.fst, bodyStart os.profile + 8 ≤ d ∨ d+8 ≤ bodyStart os.profile := by
  cases os <;> cases j <;> simp [gateSlots,Field.control,dataSlots,controlSlots,bodyStart,saved,Quic.HeapAlloc.X86_64.OS.profile]

theorem spaceForOutput (a : Invocation os) (j : Field) :
    ∀ d ∈ (gateSlots a j.control).map Prod.fst,
      bodyStart os.profile + 16 + 16 ≤ d ∨ d+8 ≤ bodyStart os.profile + 16 := by
  cases os <;> cases j <;> simp [gateSlots,Field.control,dataSlots,controlSlots,bodyStart,saved,Quic.HeapAlloc.X86_64.OS.profile]

structure BeforePut {os : OS} (a : Invocation os) (m : Bytes) (n : Nat)
    (j : Field) (t : Cpu) : Prop where
  active : Active a t (callOffset j.call) n
  bank : Installed os.profile a.b m (bytes t.mem) (staged a j)
  arg : t.regs.rdi = (Field.input os.profile a.b)
  cap : t.regs.rsi = (Field.cap os.profile a.b)
  out : t.regs.rdx = (Field.out os.profile a.b)

theorem putLink (e : Loaded l a) (j : Field) :
    resume a.b j.call = continuation (a.calls (j.site os.profile)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut a m n j s) :
    let t := (invoke a.b j.call s)
    Path engine os.profile a.b [callEvent os.profile a.b j.call] s t ∧
      AtPut a j t ∧ Installed os.profile a.b m (bytes t.mem) (gateSlots a j.control) := by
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
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b j.call) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b j.call := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have bank := h.bank.below hit low mem
  have pc : t.rip = a.b.child .varint := congrArg a.b.child j.callKind
  exact ⟨path,⟨frame,bank.stagedValue,bank.stagedCap (available a j),pc,act.live,sp,
    h.arg,h.cap,h.out,ret.trans (putLink e j)⟩,bank.drop⟩

end Quic.AppFrames.X86_64
