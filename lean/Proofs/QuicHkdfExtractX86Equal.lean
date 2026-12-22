import Proofs.QuicHkdfExtractX86End
import Proofs.QuicHkdfExtractX86Safe

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def transcript (os : OS) (base : Val) (s t : Cpu) : Trace :=
  ⟨startLog base s, log (hmacPC (win os) base) t
    (input s.mem.read s.regs.rdi) (input s.mem.read s.regs.rsi),
    popLog base s.regs.rsp⟩

theorem finish (e : Entry os base s) (before : Outer base s (startLog base s) t)
    (h : Started os base s t) : Executes os base s (transcript os base s t) := by
  obtain ⟨u,body,bound,eff⟩ := child h.prepared
  obtain ⟨out,after,post⟩ := ended e h eff
  exact ⟨t,u,out,before,body,after,post,startBound base s,bound,rfl,startSafe e,popLog_safe e⟩

theorem equal (os : OS) (base : Val) : EqualAt os base := by
  intro s t e f pub
  obtain ⟨a,head,h⟩ := start e
  obtain ⟨b,other,r⟩ := start f
  have right := finish f other r
  have together : transcript os base s a = transcript os base t b := by
    have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
    have dst : t.regs.rdx = s.regs.rdx := (congrArg Inputs.dst pub.2.1).symm
    have second := r.prepared
    rw [low,dst] at second
    unfold transcript
    rw [sameStart base pub,public_log h.prepared second,pub.1]
  exact ⟨_,finish e head h,together.symm ▸ right⟩

#print axioms equal
end Quic.HkdfExtract.X86_64
