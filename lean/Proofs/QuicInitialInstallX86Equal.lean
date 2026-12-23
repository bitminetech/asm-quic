import Proofs.QuicInitialKeysX86Bridge
import Proofs.QuicInitialInstallX86Finish
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem equal (os : OS) (base : Val) : EqualAt os base := by
  intro s t es et pub
  obtain ⟨e,g,c⟩ := es
  obtain ⟨f,j,d⟩ := et
  have len := pub.2.2.2.2.1
  obtain ⟨a,pa,ha⟩ := launch e (by simpa [atByte] using g.childValid 0 (by decide))
  obtain ⟨b,pb,hb⟩ := launch f (by simpa [atByte] using j.childValid 0 (by decide))
  have ea := ha.entry e g e.length
  have eb := hb.entry f j f.length
  have same : Quic.InitialDerive.X86_64.Public a b := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [ha.sp,hb.sp];unfold spot bottom;rw [pub.1]
    · rw [ha.dst,hb.dst];unfold spot bottom;rw [pub.1]
    · rw [ha.cid,hb.cid,pub.2.2.1]
    · rw [ha.length e,hb.length f,len]
    · rw [ha.ret,hb.ret]
  obtain ⟨log,⟨u,l1⟩,⟨v,r1⟩⟩ :=
    Quic.InitialDerive.X86_64.pairTo os (childPC base) a b ea eb same
  have left := complete e c pa ha ea l1
  have right := complete f d pb hb eb r1
  rw [sameTrace pub base log] at left
  exact ⟨_,left,right⟩

#print axioms equal
end Quic.InitialInstall.X86_64
