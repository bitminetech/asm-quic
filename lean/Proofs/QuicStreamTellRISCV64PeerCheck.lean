import Proofs.QuicStreamTellRISCV64PeerCap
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

def peerCheckLog (b : Buffers) : List Event :=
  [⟨address b.entry 812,fetchWidth (address b.entry 812) 812,[]⟩,
   ⟨address b.entry 816,fetchWidth (address b.entry 816) 816,[(.read,b.connection+2168,8)]⟩,
   ⟨address b.entry 820,fetchWidth (address b.entry 820) 820,[]⟩]

theorem peerCheckScope (e : Loaded l a) : Scoped .linuxRV a.b (peerCheckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 812)
    (by change 812 + _ ≤ 900;have := (fw 812).2;omega) (fw 812).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 816)
    (by change 816 + _ ≤ 900;have := (fw 816).2;omega) (fw 816).1 (singleAccess
      (x := (.read,a.b.connection+2168,8)) (show reads .linuxRV a.b (a.b.connection+2168) 8 from .inl (g.connRead (d := 2168) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by change 820 + _ ≤ 900;have := (fw 820).2;omega) (fw 820).1 noAccess) ?_
  exact .empty

theorem peerCheck (e : Loaded l a) (act : Active l a s 812)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (src : read64At (localBytes a.b m) (a.b.layout.conn+2168) = BitVec.ofNat 64 state.peerMax)
    (max : state.peerMax ≤ 2^60) (value : HasWord s 6 (BitVec.ofNat 64 (peerLimit q state))) :
    ∃ t, Path engine .linuxRV a.b (peerCheckLog a.b) s t ∧
      Active l a t (if state.peerMax < peerLimit q state then 824 else releasePC) ∧
      Installed .linuxRV a.b m (bytes a t) (staged a) ∧ HasWord t 6 (BitVec.ofNat 64 (peerLimit q state)) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2168) (n := 8) (by decide) (by decide)
  have old := (bank.connField g (d := 2168) (by decide)).trans src
  have p0 : At (a := a) l u0 812 := act.atSite
  have eq : a.b.connection+2047+121 = a.b.connection+2168 := by rw [BitVec.add_assoc];rfl
  obtain ⟨mv0,p1⟩ := one_addi e (off := 812) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst812 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 812 u0 31 (a.b.connection+2047)
  change At (a := a) l u1 816 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 812,
    fetchWidth (address l.actualEntry 812) 812,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have addr1 : u1.regs.get? .x31 = some (a.b.connection+2047) := h1
  have place1 : reg u1 .x31 = a.b.connection+2047 := by simp [reg,addr1]
  have fit1 : (a.b.connection+2168).toNat+8 ≤ 2^64 := subvalid g.state hit
  have val1 : mappedBytes (mapping a u1) (a.b.connection+2168) 8 = (BitVec.ofNat 64 state.peerMax) :=
    (mappedWord (a := a) (s := u1) fit1 rfl).trans old
  have align1 := g.connAligned (d := 2168) (by decide) (by decide)
  have read1 : canRead a.b (a.b.connection+2168) 8 := ⟨by decide,align1,.inl hit⟩
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 7) (by decide +kernel)
    (inst816 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1 121 rfl
    (a.b.connection+2168) eq read1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 816 u1 7 ((BitVec.ofNat 64 state.peerMax))
  change At (a := a) l u2 820 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 816,
    fetchWidth (address l.actualEntry 816) 816,[(.read,reg u1 .x31+121,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1,eq] at r1
  have h2 : HasWord u2 7 ((BitVec.ofNat 64 state.peerMax)) := word_set (validReg _ (by decide)) _
  have v : HasWord u2 6 (BitVec.ofNat 64 (peerLimit q state)) :=
    (value.regKeep (dst := 31) (by decide)).regKeep (by decide)
  have br := one_branch e p2 (lhs := 7) (rhs := 6) (target := 844) (by decide +kernel)
    (inst820 u2 (e.controls _ p2.frame).2.2) .ge 24 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 v rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,comparePeer q max] at br
  by_cases h : state.peerMax < peerLimit q state
  · rw [if_pos h]
    simp only [if_neg (show ¬(¬state.peerMax < peerLimit q state) from fun ne => ne h)] at br
    let u3 := skipStep l.actualEntry 820 u2
    have r2 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 820,
      fetchWidth (address l.actualEntry 820) 820,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,bank,skip_keeps v (by decide) (by decide)⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed
  · rw [if_neg h]
    simp only [if_pos h] at br
    let u3 := jumpStep l.actualEntry 820 u2 (address l.actualEntry 844)
    have r2 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 820,
      fetchWidth (address l.actualEntry 820) 820,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,bank,jump_keeps v (by decide) (by decide)⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed

end Quic.StreamTell.RISCV64
