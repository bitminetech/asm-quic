import Proofs.QuicInitialDeriveX86Duo
import Proofs.QuicInitialDeriveX86Client
import Proofs.QuicInitialDeriveX86Server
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



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Val}


variable {s' t' : Cpu} {done' : List UInt8}

attribute [local irreducible] Quic.InitialDerive.keys Quic.InitialDerive.secret Quic.InitialDerive.initial

theorem Phase.trim (h : Phase base s t ra ([] ++ done)) : Phase base s t ra done := by
  rw [List.nil_append] at h
  exact h

theorem endCursor (s : Cpu) :
    atByte (s.regs.rdi) Side.server.start + 48 = s.regs.rdi+96 := by
  unfold atByte Side.start
  rw [BitVec.add_assoc];rfl

theorem clientPair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (h : Phase base s t 289 [])
    (q : Phase base s' t' 289 []) :
    ∃ log u u', SideRun os base t u log ∧ SideRun os base t' u' log ∧
      Phase base s u 350 (keys (input (pointers base s) (count s) s.mem.read) .client) ∧
      Phase base s' u' 350 (keys (input (pointers base s') (count s') s'.mem.read) .client) := by
  obtain ⟨a,p1,r1⟩ := clientExpand e g (by decide) h
  obtain ⟨a',q1,r2⟩ := clientExpand f g' (by decide) q
  obtain ⟨expand,b,b',p2,q2,⟨z,k⟩,⟨z',k'⟩⟩ :=
    expandPair e f g g' pub (by decide) (by decide) (by decide) r1 r2
  obtain ⟨c,p3,r3⟩ := clientDerive e g (by decide) z k
  obtain ⟨c',q3,r4⟩ := clientDerive f g' (by decide) z' k'
  obtain ⟨derive,u,u',p4,q4,⟨ph,_⟩,⟨ph',_⟩⟩ :=
    derivePair e f g g' pub (by decide) rfl rfl r3 r4
  have same : spot s' 1536 = spot s 1536 := by rw [spot,spot,bottom,bottom,pub.1]
  have eq1 : clientExpandLog base s' = clientExpandLog base s := by
    unfold clientExpandLog clientTailLog;rw [same]
  have eq3 : clientDeriveLog base s' = clientDeriveLog base s := by
    unfold clientDeriveLog;rw [same]
  rw [eq1] at q1
  rw [eq3] at q3
  exact ⟨⟨clientExpandLog base s,expand,clientDeriveLog base s,derive⟩,u,u',
    ⟨a,b,c,p1,rfl,p2,p3,rfl,p4⟩,⟨a',b',c',q1,rfl,q2,q3,rfl,q4⟩,ph.trim,ph'.trim⟩

#print axioms clientPair

theorem serverPair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (h : Phase base s t 350 (keys (input (pointers base s) (count s) s.mem.read) .client))
    (q : Phase base s' t' 350 (keys (input (pointers base s') (count s') s'.mem.read) .client)) :
    ∃ log u u', SideRun os base t u log ∧ SideRun os base t' u' log ∧
      Phase base s u 411 (reference (input (pointers base s) (count s) s.mem.read)) ∧
      Phase base s' u' 411 (reference (input (pointers base s') (count s') s'.mem.read)) ∧
      u.regs.rax = s.regs.rdi+96 ∧ u'.regs.rax = s'.regs.rdi+96 := by
  obtain ⟨a,p1,r1⟩ := serverExpand e g (by rw [keysSize];decide) h
  obtain ⟨a',q1,r2⟩ := serverExpand f g' (by rw [keysSize];decide) q
  obtain ⟨expand,b,b',p2,q2,⟨z,k⟩,⟨z',k'⟩⟩ :=
    expandPair e f g g' pub (by decide) (by rw [keysSize];decide) (by rw [keysSize];decide) r1 r2
  obtain ⟨c,p3,r3⟩ := serverDerive e g (by rw [keysSize];decide) z k
  obtain ⟨c',q3,r4⟩ := serverDerive f g' (by rw [keysSize];decide) z' k'
  obtain ⟨derive,u,u',p4,q4,⟨ph,ret⟩,⟨ph',ret'⟩⟩ :=
    derivePair e f g g' pub (by decide) (by rw [keysSize];rfl) (by rw [keysSize];rfl) r3 r4
  have same : spot s' 1536 = spot s 1536 := by rw [spot,spot,bottom,bottom,pub.1]
  have eq1 : serverExpandLog base s' = serverExpandLog base s := by
    unfold serverExpandLog serverTailLog;rw [same]
  have eq3 : serverDeriveLog base s' = serverDeriveLog base s := by
    unfold serverDeriveLog;rw [same]
  rw [eq1] at q1
  rw [eq3] at q3
  rw [endCursor] at ret ret'
  unfold reference
  exact ⟨⟨serverExpandLog base s,expand,serverDeriveLog base s,derive⟩,u,u',
    ⟨a,b,c,p1,rfl,p2,p3,rfl,p4⟩,⟨a',b',c',q1,rfl,q2,q3,rfl,q4⟩,ph,ph',ret,ret'⟩

#print axioms serverPair

end Quic.InitialDerive.X86_64
