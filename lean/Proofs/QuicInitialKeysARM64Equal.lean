import Proofs.QuicInitialKeysARM64Finish
namespace Quic.InitialKeys.ARM64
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
  obtain ⟨e,g⟩ := es
  obtain ⟨f,j⟩ := et
  have len := pub.2.2.2.1
  by_cases ok : count s ≤ 20
  · have ok' : count t ≤ 20 := by rw [← len];exact ok
    obtain ⟨a,pa,ha⟩ := launch e ok
    obtain ⟨b,pb,hb⟩ := launch f ok'
    have ea := ha.entry e g ok
    have eb := hb.entry f j ok'
    have same : Quic.InitialDerive.ARM64.Public a b := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [ha.sp,hb.sp];unfold stack;rw [pub.1]
      · rw [ha.output,hb.output,pub.2.1]
      · rw [ha.source,hb.source,pub.2.2.1]
      · rw [ha.length e,hb.length f,len]
      · exact ha.ret.trans hb.ret.symm
    obtain ⟨log,⟨u,l1⟩,⟨v,r1⟩⟩ :=
      Quic.InitialDerive.ARM64.pairTo os (childPC base) a b ea eb same
    have left := finish e ok pa ha ea l1
    have right := finish f ok' pb hb eb r1
    unfold launchLog exitLog initLog prefixLog stack at left right
    rw [pub.1,pub.2.2.1] at left
    exact ⟨_,left,right⟩
  · have left := reject e (Nat.lt_of_not_ge ok)
    have right := reject f (by omega)
    unfold rejectLog initLog prefixLog stack at left right
    rw [pub.1,pub.2.2.1] at left
    exact ⟨_,left,right⟩

#print axioms equal
end Quic.InitialKeys.ARM64
