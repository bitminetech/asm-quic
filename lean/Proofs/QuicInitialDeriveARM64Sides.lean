import Proofs.QuicInitialDeriveARM64Duo
import Proofs.QuicInitialDeriveARM64Client
import Proofs.QuicInitialDeriveARM64Server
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



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


variable {s' t' : State} {done' : List UInt8}

attribute [local irreducible] Quic.InitialDerive.keys Quic.InitialDerive.secret Quic.InitialDerive.initial

theorem Phase.trim (h : Phase base s t ra ([] ++ done)) : Phase base s t ra done := by
  rw [List.nil_append] at h
  exact h

theorem endCursor (s : State) :
    atByte (reg s 0) Side.server.start + 48 = reg s 0+96 := by
  unfold atByte Side.start
  rw [BitVec.add_assoc];rfl

theorem clientPair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (h : Phase base s t 340 [])
    (q : Phase base s' t' 340 []) :
    ∃ log u u', SideRun os base t u log ∧ SideRun os base t' u' log ∧
      Phase base s u 384 (keys (input (pointers base s) (count s) s.mem.read8) .client) ∧
      Phase base s' u' 384 (keys (input (pointers base s') (count s') s'.mem.read8) .client) := by
  obtain ⟨a,p1,r1⟩ := clientExpand e h
  obtain ⟨a',q1,r2⟩ := clientExpand f q
  obtain ⟨expand,b,b',p2,q2,⟨z,k⟩,⟨z',k'⟩⟩ :=
    expandPair e f g g' pub (by decide) (by decide) r1 r2
  obtain ⟨c,p3,r3⟩ := clientDerive e z k
  obtain ⟨c',q3,r4⟩ := clientDerive f z' k'
  obtain ⟨derive,u,u',p4,q4,⟨ph,_⟩,⟨ph',_⟩⟩ :=
    derivePair e f g g' pub rfl rfl r3 r4
  exact ⟨⟨clientExpandLog base,expand,clientDeriveLog base,derive⟩,u,u',
    ⟨a,b,c,p1,rfl,p2,p3,rfl,p4⟩,⟨a',b',c',q1,rfl,q2,q3,rfl,q4⟩,ph.trim,ph'.trim⟩

#print axioms clientPair

theorem joined (xs : List UInt8)
    (h : Phase base s u ra (keys xs .client ++ keys xs .server)) :
    Phase base s u ra (reference xs) := by
  exact h

theorem serverPair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (h : Phase base s t 384 (keys (input (pointers base s) (count s) s.mem.read8) .client))
    (q : Phase base s' t' 384 (keys (input (pointers base s') (count s') s'.mem.read8) .client)) :
    ∃ log u u', SideRun os base t u log ∧ SideRun os base t' u' log ∧
      Phase base s u 428 (reference (input (pointers base s) (count s) s.mem.read8)) ∧
      Phase base s' u' 428 (reference (input (pointers base s') (count s') s'.mem.read8)) ∧
      reg u 0 = reg s 0+96 ∧ reg u' 0 = reg s' 0+96 := by
  obtain ⟨a,p1,r1⟩ := serverExpand e h
  obtain ⟨a',q1,r2⟩ := serverExpand f q
  obtain ⟨expand,b,b',p2,q2,⟨z,k⟩,⟨z',k'⟩⟩ :=
    expandPair e f g g' pub (by rw [keysSize];decide) (by rw [keysSize];decide) r1 r2
  obtain ⟨c,p3,r3⟩ := serverDerive e z k
  obtain ⟨c',q3,r4⟩ := serverDerive f z' k'
  obtain ⟨derive,u,u',p4,q4,⟨ph,ret⟩,⟨ph',ret'⟩⟩ :=
    derivePair e f g g' pub (by rw [keysSize];rfl) (by rw [keysSize];rfl) r3 r4
  rw [endCursor] at ret ret'
  exact ⟨⟨serverExpandLog base,expand,serverDeriveLog base,derive⟩,u,u',
    ⟨a,b,c,p1,rfl,p2,p3,rfl,p4⟩,⟨a',b',c',q1,rfl,q2,q3,rfl,q4⟩,
    joined (input (pointers base s) (count s) s.mem.read8) ph,
    joined (input (pointers base s') (count s') s'.mem.read8) ph',ret,ret'⟩

#print axioms serverPair

end Quic.InitialDerive.ARM64
