import Proofs.QuicStreamTellX86Bump
import Proofs.QuicStreamTellCounters

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

def splitBlockLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+444,4,[(.read,blockPtr b x+16,8)]⟩,
   ⟨b.entry+448,3,[]⟩,
   ⟨b.entry+451,2,[]⟩]

theorem splitBlockScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped os.profile a.b (splitBlockLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x+16,8)) (show reads os.profile a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 451)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def partialPC : Nat := 490
def unlinkPC : Nat := 453
def splitPC (n len : Nat) := if n < len then partialPC else unlinkPC

def LengthReg (t : Cpu) (x : Segment) := t.regs.rcx = BitVec.ofNat 64 x.data.length

theorem splitBlock (e : Loaded l a) {off : Address} (act : Active a s 444)
    (head : HeadReg s off) (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n)
    (span : BlockSpan a.b x) (bound : n ≤ x.data.length)
    (len : wordAt (bytes s.mem) (blockPtr a.b x+16) = BitVec.ofNat 64 x.data.length) :
    ∃ t, Path engine os.profile a.b (splitBlockLog a.b x) s t ∧
      Active a t (splitPC n x.data.length) ∧ (bytes t.mem) = (bytes s.mem) ∧
      HeadReg t off ∧ BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ LengthReg t x := by
  have g := e.geometry
  have rd := span.field g (d := 16) (by decide)
  have fit : (blockPtr a.b x+16).toNat+8 ≤ 2^64 := subvalid g.state rd
  have small : x.data.length < 2^64 := by have := span.fits;have := g.extent;omega
  have lhs : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have rhs : (BitVec.ofNat 64 x.data.length).toNat = x.data.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  unfold splitPC partialPC unlinkPC
  have p0 : s.rip = a.b.entry+444 := act.pc
  have addr : s.regs.r13 = blockPtr a.b x := base
  have sz : s.regs.rax = BitVec.ofNat 64 n := amount
  have value : s.mem.readSize .q (s.regs.r13+16) = BitVec.ofNat 64 x.data.length := by
    rw [addr,Quic.TPWrite.X86_64.read_word _ _ fit]
    exact len
  let u0 := s
  have r0 := at_inst444 (s := u0) e act.frame act.live p0
  let u1 := inst444 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.r13+16,8)]⟩] u0 u1 at r0
  rw [p0,addr] at r0
  have p1 : u1.rip = a.b.entry+448 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst448 (s := u1) e act.frame act.live p1
  let u2 := inst448 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+451 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst451 (s := u2) e act.frame act.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 (inst451 u2) at r2
  rw [p2] at r2
  have canon : canonical (a.b.entry+490) = true :=
    (e.executable _ (g.site (d := 490) (by rw [size os];decide))).2
  have path : Path engine os.profile a.b (splitBlockLog a.b x) s (inst451 u2) :=
    r0.append (r1.append r2)
  have test : Cc.b.eval u2.flags = decide (n < x.data.length) := by
    change Cc.b.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.r13+16)) u1.flags) = _
    rw [sz,value,unsignedBelow,lhs,rhs]
  rw [inst451,test] at path
  by_cases lt : n < x.data.length
  · have pc : u2.rip+2+37 = a.b.entry+490 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos lt] at path ⊢
    erw [pc,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,rfl,head,base,amount,value⟩
  · have pc : u2.rip+2 = a.b.entry+453 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg lt] at path ⊢
    erw [pc] at path
    exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,rfl,head,base,amount,value⟩

end Quic.StreamTell.X86_64
