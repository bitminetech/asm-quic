import Proofs.QuicOnClientHelloX86Fetch
import Proofs.QuicOnClientHelloScope
import Proofs.QuicTPWriteX86Scalar

namespace Quic.OnClientHello.X86_64
open X86
open Quic.TPRead.Registered (readsImage)
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.X86_64 (op53 op53_eq)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def firstEvent (b : Buffers) : Event := ⟨b.entry,1,[(.write,b.sp - 8,8)]⟩

theorem first {p : Profile} {b : Buffers} {s : Cpu}
    (g : Geometry p b) (sz : (b.code p).size = 2526) (frameSize : frame p = 152)
    (image : readsImage s.mem.read b.entry x86Image)
    (live : s.ms = none) (pc : s.rip = b.entry) (sp : s.regs.rsp = b.sp) :
    Path engine p b [firstEvent b] s (op53 s) ∧ permitted p b (firstEvent b) ∧
    (op53 s).mem = s.mem.writeSize .q (b.sp - 8) s.regs.rbx ∧
    (op53 s).regs.rsp = b.sp - 8 ∧ (op53 s).rip = b.entry + 1 := by
  have location : s.rip = addr b.entry 0 := by simp [addr,Quic.HeapFree.X86_64.addr,pc]
  have path := wrapperAt g sz 0 ⟨.push .q (.reg .rbx),1⟩ (by decide)
    image location live (by decide +kernel) (op53_eq s live) (.nil _)
  have eq : observe s ⟨.push .q (.reg .rbx),1⟩ = firstEvent b := by
    change (⟨s.rip,1,[(.write,s.regs.rsp - 8,8)]⟩ : Event) = _
    rw [pc,sp]; rfl
  rw [eq] at path
  refine ⟨path,?_,by simp [op53,sp],by simp [op53,sp],by simp [op53,pc]⟩
  have address : b.sp - 8 = b.fp p + BitVec.ofNat 64 144 := by
    rw [Buffers.fp,frameSize]; bv_omega
  have ok : writes p b (b.sp - 8) 8 := by
    rw [address]
    exact .inr (.inl (g.frameWord (by rw [frameSize]; decide) (by decide)))
  have h := g.observed (d := 0) (w := 1) (by rw [sz]; decide) (by decide)
    (singleAccess (x := (.write,b.sp - 8,8)) ok)
  simpa [firstEvent] using h

end Quic.OnClientHello.X86_64
