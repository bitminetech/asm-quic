import Proofs.QuicInitialKeysX86Finish
namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem equal (os : OS) (base : Val) : EqualAt os base := by
  intro s t es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,j⟩ := et
  have len := pub.2.2.2.1
  by_cases ok : count s ≤ 20
  · have ok' : count t ≤ 20 := by rw [← len];exact ok
    obtain ⟨a,pa,ha⟩ := launch e g ok
    obtain ⟨b,pb,hb⟩ := launch f j ok'
    have ea := ha.entry e g ok
    have eb := hb.entry f j ok'
    have same : Quic.InitialDerive.X86_64.Public a b := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [ha.sp,hb.sp];unfold spot bottom;rw [pub.1]
      · rw [ha.dst,hb.dst,pub.2.1]
      · rw [ha.cid,hb.cid,pub.2.2.1]
      · rw [ha.length e,hb.length f,len]
      · rw [ha.ret,hb.ret]
    obtain ⟨log,⟨u,l1⟩,⟨v,r1⟩⟩ :=
      Quic.InitialDerive.X86_64.pairTo os (childPC base) a b ea eb same
    have left := finish e ok pa ha ea l1
    have right := finish f ok' pb hb eb r1
    unfold launchLog exitLog initLog spot bottom at left right
    rw [pub.1,pub.2.2.1] at left
    exact ⟨_,left,right⟩
  · have left := reject e (Nat.lt_of_not_ge ok)
    have right := reject f (by omega)
    unfold rejectLog initLog at left right
    rw [pub.1,pub.2.2.1] at left
    exact ⟨_,left,right⟩

#print axioms equal
end Quic.InitialKeys.X86_64
