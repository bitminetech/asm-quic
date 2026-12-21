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

def peerBumpLog (b : Buffers) : List Event :=
  [⟨address b.entry 778,fetchWidth (address b.entry 778) 778,[]⟩,
   ⟨address b.entry 782,fetchWidth (address b.entry 782) 782,[(.read,b.connection+2176,8)]⟩,
   ⟨address b.entry 786,fetchWidth (address b.entry 786) 786,[]⟩,
   ⟨address b.entry 788,fetchWidth (address b.entry 788) 788,[]⟩,
   ⟨address b.entry 792,fetchWidth (address b.entry 792) 792,[(.write,b.connection+2176,8)]⟩]

theorem peerBumpScope (e : Loaded l a) : Scoped .linuxRV a.b (peerBumpLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 778)
    (by change 778 + _ ≤ 900;have := (fw 778).2;omega) (fw 778).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 782)
    (by change 782 + _ ≤ 900;have := (fw 782).2;omega) (fw 782).1 (singleAccess
      (x := (.read,a.b.connection+2176,8)) (show reads .linuxRV a.b (a.b.connection+2176) 8 from .inl (g.connRead (d := 2176) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 786)
    (by change 786 + _ ≤ 900;have := (fw 786).2;omega) (fw 786).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 788)
    (by change 788 + _ ≤ 900;have := (fw 788).2;omega) (fw 788).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 792)
    (by change 792 + _ ≤ 900;have := (fw 792).2;omega) (fw 792).1 (singleAccess
      (x := (.write,a.b.connection+2176,8)) (show writes .linuxRV a.b (a.b.connection+2176) 8 from .inl (g.connRead (d := 2176) (by decide) (by decide))))) ?_
  exact .empty

theorem peerBump (e : Loaded l a) (act : Active l a s 778)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine .linuxRV a.b (peerBumpLog a.b) s t ∧
      Active l a t 796 ∧
      Installed .linuxRV a.b (written m (a.b.connection+2176) (BitVec.ofNat 64 (state.peerDone+1))) (bytes a t) (staged a) ∧
      HasWord t 5 (BitVec.ofNat 64 (state.peerDone+1)) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2176) (n := 8) (by decide) (by decide)
  have src := (bank.connField g (d := 2176) (by decide)).trans view.peerDone
  have p0 : At (a := a) l u0 778 := act.atSite
  have eq : a.b.connection+2047+129 = a.b.connection+2176 := by rw [BitVec.add_assoc];rfl
  obtain ⟨mv0,p1⟩ := one_addi e (off := 778) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst778 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 778 u0 31 (a.b.connection+2047)
  change At (a := a) l u1 782 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 778,
    fetchWidth (address l.actualEntry 778) 778,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have addr1 : u1.regs.get? .x31 = some (a.b.connection+2047) := h1
  have place1 : reg u1 .x31 = a.b.connection+2047 := by simp [reg,addr1]
  have fit1 : (a.b.connection+2176).toNat+8 ≤ 2^64 := subvalid g.state hit
  have val1 : mappedBytes (mapping a u1) (a.b.connection+2176) 8 = (BitVec.ofNat 64 state.peerDone) :=
    (mappedWord (a := a) (s := u1) fit1 rfl).trans src
  have align1 := (g.connAligned (d := 2176) (by decide) (by decide))
  have read1 : canRead a.b (a.b.connection+2176) 8 := ⟨by decide,align1,.inl hit⟩
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 5) (by decide +kernel)
    (inst782 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1 129 rfl
    (a.b.connection+2176) eq read1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 782 u1 5 ((BitVec.ofNat 64 state.peerDone))
  change At (a := a) l u2 786 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 782,
    fetchWidth (address l.actualEntry 782) 782,[(.read,reg u1 .x31+129,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1,eq] at r1
  have h2 : HasWord u2 5 ((BitVec.ofNat 64 state.peerDone)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e (off := 786) p2 (src := 5) (dst := 5) (by decide +kernel)
    (inst786 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2 1 rfl
  let u3 := regStep l.actualEntry 786 u2 5 (BitVec.ofNat 64 state.peerDone + 1)
  change At (a := a) l u3 788 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 786,
    fetchWidth (address l.actualEntry 786) 786,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 5 (BitVec.ofNat 64 state.peerDone + 1) := word_set (validReg _ (by decide)) _
  have conn : HasWord u3 9 a.b.connection :=
    ((act.connection.regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)).regKeep (by decide)
  have inc : HasWord u3 5 (BitVec.ofNat 64 (state.peerDone+1)) := by rw [BitVec.ofNat_add];exact h3
  obtain ⟨mv3,p4⟩ := one_addi e (off := 788) p3 (src := 9) (dst := 31) (by decide +kernel)
    (inst788 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ conn 2047 rfl
  let u4 := regStep l.actualEntry 788 u3 31 (a.b.connection+2047)
  change At (a := a) l u4 792 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 788,
    fetchWidth (address l.actualEntry 788) 788,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have addr4 : u4.regs.get? .x31 = some (a.b.connection+2047) := h4
  have place4 : reg u4 .x31 = a.b.connection+2047 := by simp [reg,addr4]
  have write4 : canWrite a.b (a.b.connection+2176) 8 := ⟨by decide,(g.connAligned (d := 2176) (by decide) (by decide)),(.inl hit)⟩
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 31) (src := 5) (by decide +kernel)
    (inst792 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+2176) h4 (inc.regKeep (by decide)) 129 rfl eq write4 (g.connAligned (d := 2176) (by decide) (by decide))
  let u5 := storeStep l.actualEntry 792 u4 (a.physical (a.b.connection+2176)) 8 ((BitVec.ofNat 64 (state.peerDone+1)).setWidth (8*8))
  change At (a := a) l u5 796 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 792,
    fetchWidth (address l.actualEntry 792) 792,[(.write,reg u4 .x31+129,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,place4,eq] at r4
  have mem5 : bytes a u5 = written (bytes a u4) (a.b.connection+2176) (BitVec.ofNat 64 (state.peerDone+1)) :=
    slot_store (off := 792) (s := u4) e ⟨write4,subvalid g.state hit⟩
  have keep (j : Nat) (val : Address) (h : HasWord s j val) (ok : xreg j ≠ xreg 31 ∧ xreg j ≠ xreg 5) :
      HasWord u5 j val := (((((h.regKeep (dst := 31) ok.1).regKeep (dst := 5) ok.2).regKeep (dst := 5) ok.2).regKeep (dst := 31) ok.1).storeKeep)
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨p5,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    bank.writeState g hit mem5,(inc.regKeep (dst := 31) (by decide)).storeKeep⟩

end Quic.StreamTell.RISCV64
