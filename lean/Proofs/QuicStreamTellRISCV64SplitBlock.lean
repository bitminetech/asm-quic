import Proofs.QuicStreamTellRISCV64Bump
import Proofs.QuicStreamTellCounters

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

def splitBlockLog (b : Buffers) (x : Segment) : List Event :=
  [⟨address b.entry 342,fetchWidth (address b.entry 342) 342,[(.read,blockPtr b x+16,8)]⟩,
   ⟨address b.entry 346,fetchWidth (address b.entry 346) 346,[]⟩]

theorem splitBlockScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped .linuxRV a.b (splitBlockLog a.b x) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 342)
    (by change 342 + _ ≤ 900;have := (fw 342).2;omega) (fw 342).1 (singleAccess
      (x := (.read,blockPtr a.b x+16,8)) (show reads .linuxRV a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by change 346 + _ ≤ 900;have := (fw 346).2;omega) (fw 346).1 noAccess) ?_
  exact .empty

def partialPC : Nat := 372
def unlinkPC : Nat := 350
def splitPC (n len : Nat) := if n < len then partialPC else unlinkPC

def LengthReg (t : RAMMachine) (x : Segment) := HasWord t 6 (BitVec.ofNat 64 x.data.length)

theorem splitBlock (e : Loaded l a) {off : Address} (act : Active l a s 342)
    (head : HeadReg s off) (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n)
    (span : BlockSpan a.b x) (bound : n ≤ x.data.length)
    (len : wordAt (bytes a s) (blockPtr a.b x+16) = BitVec.ofNat 64 x.data.length) :
    ∃ t, Path engine .linuxRV a.b (splitBlockLog a.b x) s t ∧
      Active l a t (splitPC n x.data.length) ∧ (bytes a t) = (bytes a s) ∧
      HeadReg t off ∧ BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ LengthReg t x := by
  have g := e.geometry
  have rd := span.field g (d := 16) (by decide)
  have fit : (blockPtr a.b x+16).toNat+8 ≤ 2^64 := subvalid g.state rd
  have small : x.data.length < 2^64 := by have := span.fits;have := g.extent;omega
  have lhs : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have rhs : (BitVec.ofNat 64 x.data.length).toNat = x.data.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  unfold splitPC partialPC unlinkPC
  have p0 : At (a := a) l s 342 := act.atSite
  have ptr : HasWord s 20 (blockPtr a.b x) := base
  have num : HasWord s 22 (BitVec.ofNat 64 n) := amount
  have addr : s.regs.get? .x20 = some (blockPtr a.b x) := ptr
  have place : reg s .x20 = blockPtr a.b x := by simp [reg,addr]
  have val := (mappedWord (a := a) (s := s) fit rfl).trans len
  have grant : canRead a.b (blockPtr a.b x+16) 8 :=
    ⟨by decide,span.fieldAlign g (d := 16) (by decide) (by decide),.inl rd⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 20) (dst := 6) (by decide +kernel)
    (inst342 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 16 rfl
    (blockPtr a.b x+16) rfl grant (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 342 s 6 (BitVec.ofNat 64 x.data.length)
  change At (a := a) l u1 346 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 342,
    fetchWidth (address l.actualEntry 342) 342,[(.read,reg s .x20+16,8)]⟩] s u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 6 (BitVec.ofNat 64 x.data.length) := word_set (validReg _ (by decide)) _
  have n1 : HasWord u1 22 (BitVec.ofNat 64 n) := num.regKeep (by decide)
  have br := one_bltu e p1 (lhs := 22) (rhs := 6) (target := 372) (by decide +kernel)
    (inst346 u1 (e.controls _ p1.frame).2.2)
    26 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) n1 h1 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,lhs,rhs] at br
  by_cases lt : n < x.data.length
  · rw [if_pos lt,if_pos lt] at br
    rw [if_pos lt]
    let u2 := jumpStep l.actualEntry 346 u1 (address l.actualEntry 372)
    have r1 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 346,
      fetchWidth (address l.actualEntry 346) 346,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append r1,⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
      jump_keeps (HasWord.regKeep (dst := 6) (show HasWord s 19 off from head) (by decide)) (by decide) (by decide),
      jump_keeps (ptr.regKeep (dst := 6) (by decide)) (by decide) (by decide),
      jump_keeps n1 (by decide) (by decide),jump_keeps h1 (by decide) (by decide)⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      apply HasWord.regKeep _ (by decide)
      first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
        exact act.stream | exact act.freed
  · rw [if_neg lt,if_neg lt] at br
    rw [if_neg lt]
    let u2 := skipStep l.actualEntry 346 u1
    have r1 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 346,
      fetchWidth (address l.actualEntry 346) 346,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append r1,⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
      skip_keeps (HasWord.regKeep (dst := 6) (show HasWord s 19 off from head) (by decide)) (by decide) (by decide),
      skip_keeps (ptr.regKeep (dst := 6) (by decide)) (by decide) (by decide),
      skip_keeps n1 (by decide) (by decide),skip_keeps h1 (by decide) (by decide)⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      apply HasWord.regKeep _ (by decide)
      first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
        exact act.stream | exact act.freed

end Quic.StreamTell.RISCV64
