import Proofs.QuicInitialDeriveARM64Stages
namespace Quic.InitialDerive.ARM64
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



theorem frontEqual (e : Entry os base s) (f : Entry os base t)
    (l : ExtractCode os base s) (r : ExtractCode os base t)
    (pub : Public s t) :
    ∃ log u v, Start os base s log u ∧ Start os base t log v ∧
      Phase base s u 340 [] ∧ Phase base t v 340 [] := by
  obtain ⟨a,left,h⟩ := stages e
  obtain ⟨b,right,g⟩ := stages f
  have p1 := prepared e l h
  have p2 := prepared f r g
  obtain ⟨u,xs,runL,_,innerL,boundL,effL⟩ := Extract.child p1
  obtain ⟨v,ys,runR,_,innerR,boundR,effR⟩ := Extract.child p2
  have resL := resume e h runL effL
  have resR := resume f g runR effR
  have low (k : Nat) : spot t k = spot s k := by rw [spot,spot,bottom,bottom,pub.1]
  rw [low,low] at p2
  have link := h.ret.trans g.ret.symm
  have eq := Extract.public_log p1 p2 (by rw [inputSize,inputSize];exact pub.2.2.2.1) link innerL innerR
  rw [← eq] at runR boundR
  rw [← intakePublic pub] at right
  exact ⟨⟨_,_⟩,u,v,⟨a,left,runL,boundL⟩,⟨b,right,runR,boundR⟩,resL,resR⟩

#print axioms frontEqual
end Quic.InitialDerive.ARM64
