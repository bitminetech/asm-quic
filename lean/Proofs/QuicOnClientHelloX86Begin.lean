import Proofs.QuicOnClientHelloX86Frame
import Proofs.QuicOnClientHelloX86Start
import Proofs.QuicOnClientHelloRoute

namespace Quic.OnClientHello.X86_64

open X86
open Quic.TPRead.Registered (readsImage)
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
open Quic.TPWrite.X86_64 (op53)
open Quic.StreamFree.Registered (written)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

theorem beginFrame (e : Loaded l a) (c : Children Cpu) :
    let s := a.initial
    let t := op53 s
    Route engine os.profile a.b c [.step (firstEvent a.b)] s t ∧
    Framed a t ∧ t.regs.rsp = a.b.sp - 8 ∧ t.rip = a.b.entry + 1 ∧
    bytes t.mem = written (bytes s.mem) (a.b.sp-8) s.regs.rbx := by
  have f := Framed.start a
  have fs : frame os.profile = 152 := by cases os <;> rfl
  obtain ⟨path,ok,mem,sp,pc⟩ := first e.geometry (size os _) fs (Framed.text e f).wrapper
    e.live e.pc e.stack
  have h : writes os.profile a.b (a.b.sp-8) 8 := by
    have same : a.b.sp - 8 = a.b.fp os.profile + BitVec.ofNat 64 144 := by
      rw [Buffers.fp,fs]; bv_omega
    rw [same]
    exact .inr (.inl (e.geometry.frameWord (by rw [fs];decide) (by decide)))
  obtain ⟨frame',write⟩ := store_at (t := op53 a.initial) e f h mem
  exact ⟨.block path (Scoped.cons ok Scoped.empty),frame',sp,pc,write⟩

end Quic.OnClientHello.X86_64
