import Proofs.QuicInitialKeysRISCV64Finish
noncomputable section
namespace Quic.InitialKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



theorem equal (p : Placement) (base : Address) : EqualAt p base := by
  intro s t l r es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,j⟩ := et
  have len := pub.2.2.2.2
  by_cases ok : count p s ≤ 20
  · have ok' : count p t ≤ 20 := by rw [← len];exact ok
    obtain ⟨a,pa,ha⟩ := launch e ok
    obtain ⟨b,pb,hb⟩ := launch f ok'
    have ea := ha.entry e g ok
    have eb := hb.entry f j ok'
    have same : Quic.InitialDerive.RISCV64.Public p a b := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [ha.sp,hb.sp];unfold stack;rw [pub.1]
      · rw [ha.dstEq,hb.dstEq,pub.2.1]
      · rw [ha.cidEq,hb.cidEq,pub.2.2.1]
      · rw [ha.retEq,hb.retEq]
      · rw [ha.length e,hb.length f,len]
    obtain ⟨log,⟨u,l1⟩,⟨v,r1⟩⟩ :=
      Quic.InitialDerive.RISCV64.pairTo p (childPC base) a b l r ea eb same
    have left := finish e ok pa ha ea l1
    have right := finish f ok' pb hb eb r1
    unfold launchLog exitLog initLog saveLog stack at left right
    rw [pub.1,pub.2.2.1] at left
    exact ⟨_,left,right⟩
  · have left := reject e (Nat.lt_of_not_ge ok)
    have right := reject f (by omega)
    unfold rejectLog initLog saveLog stack at left right
    rw [pub.1,pub.2.2.1] at left
    exact ⟨_,left,right⟩

#print axioms equal
end Quic.InitialKeys.RISCV64
