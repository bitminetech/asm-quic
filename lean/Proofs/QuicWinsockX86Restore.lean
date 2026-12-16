import Proofs.QuicWinsockX86Entry

namespace Quic.Winsock.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {k : Service} {p : Key} {s t u : Cpu} {es : List Event}


theorem startupReady (e : Loaded .startup l p s) : Native .startup p (startupEntry s) := by
  have sp : s.regs.rsp-456 = p.frame .x86 .startup := by rw [e.sp];rfl
  refine ⟨e.live,e.df,congrArg (· - 8) sp,alignedFrame e.geometry,?_,?_,congrArg (· + 32) sp,?_⟩
  · change (s.mem.writeSize .q (s.regs.rsp-456-8) (s.rip+7+5+5+5)).readSize .q
      (p.frame .x86 .startup-8) = p.entry+22
    rw [sp,Quic.DerIntGet.X86_64.readWordWrite,e.pc];bv_omega
  · simpa [plus] using e.geometry.room 0 32 (by decide) (by decide)
  · exact e.geometry.room 32 408 (by decide) (by decide)

end Quic.Winsock.X86_64
