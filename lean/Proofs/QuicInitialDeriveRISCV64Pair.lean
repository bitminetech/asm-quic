import Proofs.QuicInitialDeriveRISCV64Stages
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



theorem frontEqual {rights : Native.Rights} (e : Entry p base s perm) (f : Entry p base t rights)
    (l : CopyResources p base s) (r : CopyResources p base t)
    (pub : Public p s t) :
    ∃ log u v, Start p base s perm log u ∧ Start p base t rights log v ∧
      Phase p base s u 240 [] ∧ Phase p base t v 240 [] := by
  obtain ⟨a,left,h⟩ := stages e l
  obtain ⟨b,right,g⟩ := stages f r
  have p1 := ready e h
  have p2 := ready f g
  have ll := e.lease _ h.frame
  have lr := f.lease _ g.frame
  obtain ⟨d,xs,u,runL,afterL,_,grantsL,execL,innerL,boundL,effL⟩ :=
    Extract.child ll.environment ll.fetch (matched h) (loaded e h) p1
  obtain ⟨d',ys,v,runR,afterR,_,grantsR,execR,innerR,boundR,effR⟩ :=
    Extract.child lr.environment lr.fetch (matched g) (loaded f g) p2
  have resL := resume e h afterL execL innerL effL
  have resR := resume f g afterR execR innerR effR
  have low : macLow t = macLow s := by rw [macLow,macLow,pub.1]
  have out : slot t 26 = slot s 26 := by rw [slot,slot,stack,stack,pub.1]
  rw [low,out] at p2
  have link := (reg1Eq h (matched (perm:=perm) h)).trans (reg1Eq g (matched (perm:=rights) g)).symm
  have eq := Extract.public_log p1 p2 (by rw [inputSize,inputSize];exact pub.2.2.2.2) link innerL innerR
  rw [← eq] at runR grantsR boundR
  rw [← intakePublic pub] at right
  exact ⟨⟨_,_⟩,u,v,⟨a,left,runL,grantsL,boundL⟩,⟨b,right,runR,grantsR,boundR⟩,resL,resR⟩

#print axioms frontEqual
end Quic.InitialDerive.RISCV64
