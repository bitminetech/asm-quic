import Expected.QuicUnprotectX86Return
import Proofs.QuicUnprotectFail
import Proofs.QuicUnprotectX86Guard

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem failure (e : Entry os base s) (bad : ¬(pointers s).fits) (h : Reject base s t) :
    ∃ out, Path base t (popLog base s.regs.rsp) out ∧ Returned s out 3 := by
  obtain ⟨out,run,mem,sp,pc,live,nv,rv,df⟩ := restorePath e h.1
  refine ⟨out,run,live,pc,sp,nv,df.trans h.2.2.1,rv.trans h.2.1,?_⟩
  rw [mem]
  exact rejected e.buffers bad (fun _ away => h.2.2.2.same e away)

#print axioms failure
end Quic.Unprotect.X86_64
