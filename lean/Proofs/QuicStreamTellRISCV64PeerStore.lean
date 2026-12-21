import Proofs.QuicStreamTellPeerReady
import Proofs.QuicStreamTellRISCV64PeerSites
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.StreamFree.Registered (written)

def peerStoreLog (b : Buffers) : List Event :=
  [⟨address b.entry 824,fetchWidth (address b.entry 824) 824,[]⟩,
   ⟨address b.entry 828,fetchWidth (address b.entry 828) 828,[(.write,b.connection+2168,8)]⟩]

theorem peerStoreScope (e : Loaded l a) : Scoped .linuxRV a.b (peerStoreLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 824)
    (by change 824 + _ ≤ 900;have := (fw 824).2;omega) (fw 824).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 828)
    (by change 828 + _ ≤ 900;have := (fw 828).2;omega) (fw 828).1 (singleAccess
      (x := (.write,a.b.connection+2168,8)) (show writes .linuxRV a.b (a.b.connection+2168) 8 from .inl (g.connRead (d := 2168) (by decide) (by decide))))) ?_
  exact .empty

theorem peerStore {v : Address} (e : Loaded l a) (act : Active l a s 824)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (value : HasWord s 6 (v)) :
    ∃ t, Path engine .linuxRV a.b (peerStoreLog a.b) s t ∧
      Active l a t 832 ∧
      Installed .linuxRV a.b (written m (a.b.connection+2168) (v)) (bytes a t) (staged a) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2168) (n := 8) (by decide) (by decide)
  have p0 : At (a := a) l u0 824 := act.atSite
  have eq : a.b.connection+2047+121 = a.b.connection+2168 := by rw [BitVec.add_assoc];rfl
  obtain ⟨mv0,p1⟩ := one_addi e (off := 824) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst824 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 824 u0 31 (a.b.connection+2047)
  change At (a := a) l u1 828 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 824,
    fetchWidth (address l.actualEntry 824) 824,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have addr1 : u1.regs.get? .x31 = some (a.b.connection+2047) := h1
  have place1 : reg u1 .x31 = a.b.connection+2047 := by simp [reg,addr1]
  have write1 : canWrite a.b (a.b.connection+2168) 8 := ⟨by decide,(g.connAligned (d := 2168) (by decide) (by decide)),(.inl hit)⟩
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 31) (src := 6) (by decide +kernel)
    (inst828 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+2168) h1 (value.regKeep (by decide)) 121 rfl eq write1 (g.connAligned (d := 2168) (by decide) (by decide))
  let u2 := storeStep l.actualEntry 828 u1 (a.physical (a.b.connection+2168)) 8 ((v).setWidth (8*8))
  change At (a := a) l u2 832 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 828,
    fetchWidth (address l.actualEntry 828) 828,[(.write,reg u1 .x31+121,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1,eq] at r1
  have mem2 : bytes a u2 = written (bytes a u1) (a.b.connection+2168) (v) :=
    slot_store (off := 828) (s := u1) e ⟨write1,subvalid g.state hit⟩
  have keep (j : Nat) (val : Address) (h : HasWord s j val) (ok : xreg j ≠ xreg 31) :
      HasWord u2 j val := ((h.regKeep (dst := 31) ok).storeKeep)
  exact ⟨u2,r0.append (r1),
    ⟨p2,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    bank.writeState g hit mem2⟩

end Quic.StreamTell.RISCV64
