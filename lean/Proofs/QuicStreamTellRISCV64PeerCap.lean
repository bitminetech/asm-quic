import Proofs.QuicStreamTellRISCV64PeerBump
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

def peerAddLog (b : Buffers) : List Event :=
  [⟨address b.entry 796,fetchWidth (address b.entry 796) 796,[(.read,b.arena+136,8)]⟩,
   ⟨address b.entry 800,fetchWidth (address b.entry 800) 800,[]⟩,
   ⟨address b.entry 802,fetchWidth (address b.entry 802) 802,[]⟩,
   ⟨address b.entry 804,fetchWidth (address b.entry 804) 804,[]⟩]

theorem peerAddScope (e : Loaded l a) : Scoped .linuxRV a.b (peerAddLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 796)
    (by change 796 + _ ≤ 900;have := (fw 796).2;omega) (fw 796).1 (singleAccess
      (x := (.read,a.b.arena+136,8)) (show reads .linuxRV a.b (a.b.arena+136) 8 from .inl (g.metadata (d := 136) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 800)
    (by change 800 + _ ≤ 900;have := (fw 800).2;omega) (fw 800).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 802)
    (by change 802 + _ ≤ 900;have := (fw 802).2;omega) (fw 802).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by change 804 + _ ≤ 900;have := (fw 804).2;omega) (fw 804).1 noAccess) ?_
  exact .empty

theorem peerAdd (e : Loaded l a) (act : Active l a s 796)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (limit : read64At (localBytes a.b m) 136 = BitVec.ofNat 64 q.maxStreams)
    (count : HasWord s 5 (BitVec.ofNat 64 (state.peerDone+1))) :
    ∃ t, Path engine .linuxRV a.b (peerAddLog a.b) s t ∧
      Active l a t 806 ∧ Installed .linuxRV a.b m (bytes a t) (staged a) ∧
      HasWord t 6 (BitVec.ofNat 64 (q.maxStreams+(state.peerDone+1))) ∧ HasWord t 7 1152921504606846976 := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l u0 796 := act.atSite
  have hit := g.metadata (d := 136) (by decide)
  have src := (bank.metadata g (d := 136) (by decide)).trans limit
  have addr0 : u0.regs.get? .x25 = some (a.b.arena) := act.arena
  have place0 : reg u0 .x25 = a.b.arena := by simp [reg,addr0]
  have fit0 : (a.b.arena+136).toNat+8 ≤ 2^64 := subvalid g.state hit
  have val0 : mappedBytes (mapping a u0) (a.b.arena+136) 8 = (BitVec.ofNat 64 q.maxStreams) :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans src
  have align0 := g.tableAlignment (d := 136) (by decide) (by decide)
  have read0 : canRead a.b (a.b.arena+136) 8 := ⟨by decide,align0,.inl hit⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 25) (dst := 6) (by decide +kernel)
    (inst796 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.arena 136 rfl
    (a.b.arena+136) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 796 u0 6 ((BitVec.ofNat 64 q.maxStreams))
  change At (a := a) l u1 800 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 796,
    fetchWidth (address l.actualEntry 796) 796,[(.read,reg u0 .x25+136,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 6 ((BitVec.ofNat 64 q.maxStreams)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 6) (rhs := 5) (dst := 6) (by decide +kernel)
    (inst800 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 (count.regKeep (by decide)) rfl
  rw [peerSum] at mv1 p2
  let u2 := regStep l.actualEntry 800 u1 6 (BitVec.ofNat 64 (q.maxStreams+(state.peerDone+1)))
  change At (a := a) l u2 802 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 800,
    fetchWidth (address l.actualEntry 800) 800,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (BitVec.ofNat 64 (q.maxStreams+(state.peerDone+1))) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e (off := 802) p2 (src := 0) (dst := 7) (by decide +kernel)
    (inst802 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u3 := regStep l.actualEntry 802 u2 7 (1)
  change At (a := a) l u3 804 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 802,
    fetchWidth (address l.actualEntry 802) 802,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 7 (1) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_slli e (off := 804) p3 (src := 7) (dst := 7) (by decide +kernel)
    (inst804 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3 60 rfl
  let u4 := regStep l.actualEntry 804 u3 7 (1152921504606846976)
  change At (a := a) l u4 806 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 804,
    fetchWidth (address l.actualEntry 804) 804,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 7 (1152921504606846976) := word_set (validReg _ (by decide)) _
  have keep (j : Nat) (val : Address) (h : HasWord s j val) (ok : xreg j ≠ xreg 6 ∧ xreg j ≠ xreg 7) :
      HasWord u4 j val := ((((h.regKeep (dst := 6) ok.1).regKeep (dst := 6) ok.1).regKeep (dst := 7) ok.2).regKeep (dst := 7) ok.2)
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨p4,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    bank,(h2.regKeep (dst := 7) (by decide)).regKeep (by decide),h4⟩

def pickSumLog (b : Buffers) : List Event :=
  [⟨address b.entry 806,fetchWidth (address b.entry 806) 806,[]⟩]

theorem pickSumScope (e : Loaded l a) : Scoped .linuxRV a.b (pickSumLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 806)
    (by change 806 + _ ≤ 900;have := (fw 806).2;omega) (fw 806).1 noAccess) ?_
  exact .empty

def pickCapLog (b : Buffers) : List Event :=
  [⟨address b.entry 806,fetchWidth (address b.entry 806) 806,[]⟩,
   ⟨address b.entry 810,fetchWidth (address b.entry 810) 810,[]⟩]

theorem pickCapScope (e : Loaded l a) : Scoped .linuxRV a.b (pickCapLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 806)
    (by change 806 + _ ≤ 900;have := (fw 806).2;omega) (fw 806).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 810)
    (by change 810 + _ ≤ 900;have := (fw 810).2;omega) (fw 810).1 noAccess) ?_
  exact .empty

def peerPickLog (b : Buffers) (q : Request) (s : Quic.StreamTell.State) :=
  if q.maxStreams+(s.peerDone+1) ≤ 2^60 then pickSumLog b else pickCapLog b

theorem peerPickScope (e : Loaded l a) (q : Request) (state : Quic.StreamTell.State) :
    Scoped .linuxRV a.b (peerPickLog a.b q state) := by
  unfold peerPickLog
  split
  · exact pickSumScope e
  · exact pickCapScope e

theorem peerPick (e : Loaded l a) {u0 : RAMMachine}
    (act : Active l a u0 806)
    (small : q.maxStreams ≤ 2^60) (old : state.peerDone ≤ 2^60)
    (high : HasWord u0 7 (BitVec.ofNat 64 (2^60)))
    (n : HasWord u0 6 (BitVec.ofNat 64 (q.maxStreams+(state.peerDone+1)))) :
    ∃ t, Path engine .linuxRV a.b (peerPickLog a.b q state) u0 t ∧
      bytes a t = bytes a u0 ∧ Active l a t 812 ∧ HasWord t 6 (BitVec.ofNat 64 (peerLimit q state)) := by
  have compare : (BitVec.ofNat 64 (q.maxStreams+(state.peerDone+1))).toNat ≤
      (BitVec.ofNat 64 (2^60)).toNat ↔ q.maxStreams+(state.peerDone+1) ≤ 2^60 := compareCap small old
  obtain ⟨p0,sp,arena,actions,stream,conn,freed⟩ := act
  have br := one_branch e (off := 806) p0 (lhs := 7) (rhs := 6) (target := 812) (by decide +kernel)
    (inst806 u0 (e.controls _ p0.frame).2.2) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) high n rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,compare] at br
  by_cases h : q.maxStreams+(state.peerDone+1) ≤ 2^60
  · rw [peerPickLog,if_pos h,peerLimit,Nat.min_eq_right h]
    simp only [if_pos h] at br
    let u1 := jumpStep l.actualEntry 806 u0 (address l.actualEntry 812)
    have r0 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 806,
      fetchWidth (address l.actualEntry 806) 806,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    refine ⟨u1,r0,rfl,⟨br.2,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      assumption
  · rw [peerPickLog,if_neg h,peerLimit,Nat.min_eq_left (by omega)]
    simp only [if_neg h] at br
    let u1 := skipStep l.actualEntry 806 u0
    have r0 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 806,
      fetchWidth (address l.actualEntry 806) 806,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    have p1 : At (a := a) l u1 810 := br.2
    have h1 : HasWord u1 7 (BitVec.ofNat 64 (2^60)) := skip_keeps high (by decide) (by decide)
    obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 7) (dst := 6) (by decide +kernel)
      (inst810 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h1 rfl
    rw [show (0 : Address) + BitVec.ofNat 64 (2^60) = BitVec.ofNat 64 (2^60) by simp] at mv1 p2
    let u2 := regStep l.actualEntry 810 u1 6 (BitVec.ofNat 64 (2^60))
    change At (a := a) l u2 812 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 810,
      fetchWidth (address l.actualEntry 810) 810,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append r1,rfl,⟨p2,?_,?_,?_,?_,?_,?_⟩,word_set (validReg _ (by decide)) _⟩
    all_goals
      apply HasWord.regKeep _ (by decide)
      apply skip_keeps _ (by decide) (by decide)
      assumption

end Quic.StreamTell.RISCV64
