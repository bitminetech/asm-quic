import Proofs.QuicInitialDeriveRISCV64Duo
import Proofs.QuicInitialDeriveRISCV64Client
import Proofs.QuicInitialDeriveRISCV64Server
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



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


variable {s' t' : RAMMachine} {done' : List UInt8} {rights : Native.Rights}

attribute [local irreducible] Quic.InitialDerive.keys Quic.InitialDerive.secret Quic.InitialDerive.initial

theorem Phase.trim (h : Phase p base s t ra ([] ++ done)) : Phase p base s t ra done := by
  rw [List.nil_append] at h
  exact h

theorem endCursor (s : RAMMachine) :
    atByte (dst s) Side.server.start + 48 = dst s+96 := by
  unfold atByte Side.start
  rw [BitVec.add_assoc];rfl

theorem clientPair (e : Entry p base s perm) (f : Entry p base s' rights)
    (g : Grants p base s perm) (g' : Grants p base s' rights) (pub : Public p s s')
    (h : Phase p base s t 240 [])
    (q : Phase p base s' t' 240 []) :
    ∃ log u u', SideRun p base t u perm log ∧ SideRun p base t' u' rights log ∧
      Phase p base s u 276 (keys (input (pointers base s) (count p s) (view p s).byteAt) .client) ∧
      Phase p base s' u' 276 (keys (input (pointers base s') (count p s') (view p s').byteAt) .client) := by
  obtain ⟨a,p1,r1⟩ := clientExpand e h
  obtain ⟨a',q1,r2⟩ := clientExpand f q
  obtain ⟨expand,b,b',p2,q2,⟨z,k⟩,⟨z',k'⟩⟩ :=
    expandPair e f g g' pub (by decide) (by decide) (by decide) r1 r2
  obtain ⟨c,p3,r3⟩ := clientDerive e z k
  obtain ⟨c',q3,r4⟩ := clientDerive f z' k'
  obtain ⟨derive,u,u',p4,q4,⟨ph,_⟩,⟨ph',_⟩⟩ :=
    derivePair e f g g' pub (by decide) rfl rfl r3 r4
  exact ⟨⟨clientExpandLog base,expand,clientDeriveLog base,derive⟩,u,u',
    ⟨a,b,c,p1,rfl,p2,p3,rfl,p4⟩,⟨a',b',c',q1,rfl,q2,q3,rfl,q4⟩,ph.trim,ph'.trim⟩

#print axioms clientPair

theorem serverPair (e : Entry p base s perm) (f : Entry p base s' rights)
    (g : Grants p base s perm) (g' : Grants p base s' rights) (pub : Public p s s')
    (h : Phase p base s t 276 (keys (input (pointers base s) (count p s) (view p s).byteAt) .client))
    (q : Phase p base s' t' 276 (keys (input (pointers base s') (count p s') (view p s').byteAt) .client)) :
    ∃ log u u', SideRun p base t u perm log ∧ SideRun p base t' u' rights log ∧
      Phase p base s u 314 (reference (input (pointers base s) (count p s) (view p s).byteAt)) ∧
      Phase p base s' u' 314 (reference (input (pointers base s') (count p s') (view p s').byteAt)) ∧
      u.regs.get? .x10 = some (dst s+96) ∧ u'.regs.get? .x10 = some (dst s'+96) := by
  obtain ⟨a,p1,r1⟩ := serverExpand e h
  obtain ⟨a',q1,r2⟩ := serverExpand f q
  obtain ⟨expand,b,b',p2,q2,⟨z,k⟩,⟨z',k'⟩⟩ :=
    expandPair e f g g' pub (by decide) (by rw [keysSize];decide) (by rw [keysSize];decide) r1 r2
  obtain ⟨c,p3,r3⟩ := serverDerive e z k
  obtain ⟨c',q3,r4⟩ := serverDerive f z' k'
  obtain ⟨derive,u,u',p4,q4,⟨ph,ret⟩,⟨ph',ret'⟩⟩ :=
    derivePair e f g g' pub (by decide) (by rw [keysSize];rfl) (by rw [keysSize];rfl) r3 r4
  rw [endCursor] at ret ret'
  unfold reference
  exact ⟨⟨serverExpandLog base,expand,serverDeriveLog base,derive⟩,u,u',
    ⟨a,b,c,p1,rfl,p2,p3,rfl,p4⟩,⟨a',b',c',q1,rfl,q2,q3,rfl,q4⟩,ph,ph',ret,ret'⟩

#print axioms serverPair

end Quic.InitialDerive.RISCV64
