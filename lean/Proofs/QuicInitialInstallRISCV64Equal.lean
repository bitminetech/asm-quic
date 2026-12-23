import Proofs.QuicInitialKeysRISCV64Bridge
import Proofs.QuicInitialInstallRISCV64Finish
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



theorem equal (p : Placement) (base : Address) : EqualAt p base := by
  intro s t l r es et pub
  obtain ⟨e,g,c⟩ := es
  obtain ⟨f,j,d⟩ := et
  have len := pub.2.2.2.2.2
  obtain ⟨a,pa,ha⟩ := launch e
  obtain ⟨b,pb,hb⟩ := launch f
  have ea := ha.entry e g e.length
  have eb := hb.entry f j f.length
  have same : Quic.InitialDerive.RISCV64.Public p a b := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [ha.spEq,hb.spEq];unfold stack;rw [pub.1]
    · rw [ha.dstEq,hb.dstEq];unfold bottom;rw [pub.1]
    · rw [ha.cidEq,hb.cidEq,pub.2.2.1]
    · rw [ha.retEq,hb.retEq]
    · rw [ha.length e,hb.length f,len]
  obtain ⟨log,⟨u,l1⟩,⟨v,r1⟩⟩ :=
    Quic.InitialDerive.RISCV64.pairTo p (childPC base) a b l r ea eb same
  have left := complete e c pa ha ea l1
  have right := complete f d pb hb eb r1
  rw [sameTrace pub base log] at left
  exact ⟨_,left,right⟩

#print axioms equal
end Quic.InitialInstall.RISCV64
