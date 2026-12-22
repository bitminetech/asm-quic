import Proofs.QuicInitialDeriveX86Stages
namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



theorem frontEqual (e : Entry os base s) (f : Entry os base t)
    (cl : CopyCode base s) (cr : CopyCode base t)
    (l : ExtractCode os base s) (r : ExtractCode os base t)
    (pub : Public s t) :
    ∃ log u v, Start os base s log u ∧ Start os base t log v ∧
      Phase base s u 289 [] ∧ Phase base t v 289 [] := by
  obtain ⟨a,left,h⟩ := stages e cl l
  obtain ⟨b,right,g⟩ := stages f cr r
  have p1 := prepared e l h
  have p2 := prepared f r g
  obtain ⟨u,runL,boundL,effL⟩ := Extract.child p1
  obtain ⟨v,runR,boundR,effR⟩ := Extract.child p2
  have resL := resume e h effL
  have resR := resume f g effR
  have low (k : Nat) : spot t k = spot s k := by rw [spot,spot,bottom,bottom,pub.1]
  rw [low,low] at p2
  have eq := Extract.public_log p1 p2 (by rw [inputSize,inputSize];exact pub.2.2.2.1)
  rw [← eq] at runR boundR
  rw [← intakePublic pub] at right
  exact ⟨⟨_,_⟩,u,v,⟨a,left,runL,boundL⟩,⟨b,right,runR,boundR⟩,resL,resR⟩

#print axioms frontEqual
end Quic.InitialDerive.X86_64
