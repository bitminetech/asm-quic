import Proofs.QuicReseedX86Restore
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


theorem finish {body} (e : Entry win base s) (p : Path base s (pre base s) t)
    (h : Entered win base s t) (run : HashRun (shaPC win base) t body u) :
    Run win base s (pre base s) body (popLog base s.regs.rsp) := by
  have b := resumed e h run.2.2.2
  obtain ⟨out,path,mem,sp,pc,live,saved⟩ := restorePath e b
  refine ⟨_,_,_,p,rfl,run,path,rfl,pc,sp,live,saved,?_⟩
  rw [mem]
  exact ⟨b.effect,b.frame⟩

theorem equal (win : Bool) (base : Val) : EqualAt win base := by
  intro s t e f pub
  obtain ⟨a,p,h⟩ := enter e
  obtain ⟨b,q,g⟩ := enter f
  obtain ⟨u,x⟩ := middle e h
  obtain ⟨v,y⟩ := middle f g
  refine ⟨_,_,_,finish e p h x,?_⟩
  have same : pre base s = pre base t := by
    unfold pre inputLog spillAddress
    rw [pub.1,pub.2.1,pub.2.2.1]
  rw [same,pub.1,sameEvents h g pub]
  exact finish f q g y

#print axioms equal
end Quic.Reseed.X86_64
