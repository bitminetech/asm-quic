import Proofs.QuicInitialKeysARM64Bridge
import Proofs.QuicInitialInstallARM64Finish
namespace Quic.InitialInstall.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



theorem equal (os : OS) (base : Address) : EqualAt os base := by
  intro s t es et pub
  obtain ⟨e,g,c⟩ := es
  obtain ⟨f,j,d⟩ := et
  have len := pub.2.2.2.2.1
  obtain ⟨a,pa,ha⟩ := launch e
  obtain ⟨b,pb,hb⟩ := launch f
  have ea := ha.entry e g e.length
  have eb := hb.entry f j f.length
  have same : Quic.InitialDerive.ARM64.Public a b := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [ha.sp,hb.sp];unfold spot bottom;rw [pub.1]
    · rw [ha.output,hb.output];unfold spot bottom;rw [pub.1]
    · rw [ha.source,hb.source,pub.2.2.1]
    · rw [ha.length e,hb.length f,len]
    · exact ha.ret.trans hb.ret.symm
  obtain ⟨log,⟨u,l1⟩,⟨v,r1⟩⟩ :=
    Quic.InitialDerive.ARM64.pairTo os (childPC base) a b ea eb same
  have left := complete e c pa ha ea l1
  have right := complete f d pb hb eb r1
  rw [sameTrace pub base log] at left
  exact ⟨_,left,right⟩

#print axioms equal
end Quic.InitialInstall.ARM64
