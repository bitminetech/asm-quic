import Proofs.QuicStreamTellARM64Bump
import Proofs.QuicStreamTellCounters

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

def splitBlockLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+432,4,[(.read,blockPtr b x+16,8)]⟩,
   ⟨b.entry+436,4,[]⟩,
   ⟨b.entry+440,4,[]⟩]

theorem splitBlockScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped os.profile a.b (splitBlockLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x+16,8)) (show reads os.profile a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def partialPC : Nat := 476
def unlinkPC : Nat := 444
def splitPC (n len : Nat) := if n < len then partialPC else unlinkPC

def LengthReg (t : Arm64.State) (x : Segment) := reg t 10 = BitVec.ofNat 64 x.data.length

theorem splitBlock (e : Loaded l a) {off : Address} (act : Active a s 432)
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
  have p0 : s.pc = a.b.entry+432 := act.pc
  have addr : reg s 22 = blockPtr a.b x := base
  have size : reg s 24 = BitVec.ofNat 64 n := amount
  have value : s.mem.read64 (reg s 22+16) = BitVec.ofNat 64 x.data.length := by
    rw [addr,Quic.TPWrite.ARM64.read_word _ _ fit]
    exact len
  let u0 := s
  have r0 := at_inst432 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by change reads os.profile a.b (reg s 22+16) 8;rw [addr];exact .inl rd))
  let u1 := inst432 u0
  change Path engine os.profile a.b [⟨a.b.entry+432,4,[(.read,reg s 22+16,8)]⟩] u0 u1 at r0
  rw [addr] at r0
  have p1 : u1.pc = a.b.entry+436 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst436 (s := u1) e act.frame act.live p1
  let u2 := inst436 u1
  change Path engine os.profile a.b [⟨a.b.entry+436,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+440 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst440 (s := u2) e act.frame act.live p2
  have path : Path engine os.profile a.b (splitBlockLog a.b x) s (inst440 u2) :=
    r0.append (r1.append r2)
  have test : Arm64.ConditionHolds .CC u2.pstate = decide (n < x.data.length) := by
    change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (reg s 24) (~~~(s.mem.read64 (reg s 22+16))) true).2 = _
    rw [size,value,unsignedBelow,lhs,rhs]
  rw [inst440,test] at path
  by_cases lt : n < x.data.length
  · have pc : u2.pc+36 = a.b.entry+476 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos lt] at path ⊢
    erw [pc] at path
    exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,rfl,head,base,amount,value⟩
  · have pc : u2.pc+4 = a.b.entry+444 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg lt] at path ⊢
    erw [pc] at path
    exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,rfl,head,base,amount,value⟩

end Quic.StreamTell.ARM64
