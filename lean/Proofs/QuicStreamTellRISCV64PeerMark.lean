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

def peerMarkLog (b : Buffers) : List Event :=
  [⟨address b.entry 832,fetchWidth (address b.entry 832) 832,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 836,fetchWidth (address b.entry 836) 836,[]⟩,
   ⟨address b.entry 840,fetchWidth (address b.entry 840) 840,[(.write,b.connection+72,8)]⟩]

theorem peerMarkScope (e : Loaded l a) : Scoped .linuxRV a.b (peerMarkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 832)
    (by change 832 + _ ≤ 900;have := (fw 832).2;omega) (fw 832).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 836)
    (by change 836 + _ ≤ 900;have := (fw 836).2;omega) (fw 836).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 840)
    (by change 840 + _ ≤ 900;have := (fw 840).2;omega) (fw 840).1 (singleAccess
      (x := (.write,a.b.connection+72,8)) (show writes .linuxRV a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  exact .empty

theorem peerMark (e : Loaded l a) (act : Active l a s 832)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine .linuxRV a.b (peerMarkLog a.b) s t ∧
      Active l a t 844 ∧
      Installed .linuxRV a.b (written m (a.b.connection+72) ((state.credit.connection.flags ||| 256))) (bytes a t) (staged a) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have src := (bank.connField g (d := 72) (by decide)).trans view.connFlags
  have p0 : At (a := a) l u0 832 := act.atSite
  have addr0 : u0.regs.get? .x9 = some (a.b.connection) := act.connection
  have place0 : reg u0 .x9 = a.b.connection := by simp [reg,addr0]
  have fit0 : (a.b.connection+72).toNat+8 ≤ 2^64 := subvalid g.state hit
  have val0 : mappedBytes (mapping a u0) (a.b.connection+72) 8 = (state.credit.connection.flags) :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans src
  have align0 := (g.connAligned (d := 72) (by decide) (by decide))
  have read0 : canRead a.b (a.b.connection+72) 8 := ⟨by decide,align0,.inl hit⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst832 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 72 rfl
    (a.b.connection+72) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 832 u0 5 ((state.credit.connection.flags))
  change At (a := a) l u1 836 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 832,
    fetchWidth (address l.actualEntry 832) 832,[(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 ((state.credit.connection.flags)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_ori e (off := 836) p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst836 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 256 rfl
  let u2 := regStep l.actualEntry 836 u1 5 ((state.credit.connection.flags ||| 256))
  change At (a := a) l u2 840 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 836,
    fetchWidth (address l.actualEntry 836) 836,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 ((state.credit.connection.flags ||| 256)) := word_set (validReg _ (by decide)) _
  have addr2 : u2.regs.get? .x9 = some (a.b.connection) := ((act.connection.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide))
  have place2 : reg u2 .x9 = a.b.connection := by simp [reg,addr2]
  have write2 : canWrite a.b (a.b.connection+72) 8 := ⟨by decide,(g.connAligned (d := 72) (by decide) (by decide)),(.inl hit)⟩
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 9) (src := 5) (by decide +kernel)
    (inst840 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+72) ((act.connection.regKeep (dst := 5) (by decide)).regKeep (dst := 5) (by decide)) h2 72 rfl rfl write2 (g.connAligned (d := 72) (by decide) (by decide))
  let u3 := storeStep l.actualEntry 840 u2 (a.physical (a.b.connection+72)) 8 (((state.credit.connection.flags ||| 256)).setWidth (8*8))
  change At (a := a) l u3 844 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 840,
    fetchWidth (address l.actualEntry 840) 840,[(.write,reg u2 .x9+72,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,place2] at r2
  have mem3 : bytes a u3 = written (bytes a u2) (a.b.connection+72) ((state.credit.connection.flags ||| 256)) :=
    slot_store (off := 840) (s := u2) e ⟨write2,subvalid g.state hit⟩
  have keep (j : Nat) (val : Address) (h : HasWord s j val) (ok : xreg j ≠ xreg 5) :
      HasWord u3 j val := (((h.regKeep (dst := 5) ok).regKeep (dst := 5) ok).storeKeep)
  exact ⟨u3,r0.append (r1.append (r2)),
    ⟨p3,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    bank.writeState g hit mem3⟩

end Quic.StreamTell.RISCV64
