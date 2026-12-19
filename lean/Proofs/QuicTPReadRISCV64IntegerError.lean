import Proofs.QuicTPReadRISCV64IntegerErrorSites
import Proofs.QuicTPReadInteger

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending} {key : Nat}

def integerStatusLog (b : Buffers) : List Event :=
  [⟨b.entry+376,fetchWidth (address b.entry 376) 376,[]⟩]

theorem integerStatusScope (e : Loaded l a) : Scoped .linuxRV a.b (integerStatusLog a.b) := by
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (e.geometry.observed (d := 376)
    (by change 376 + _ ≤ 1088;have := (fw 376).2;omega) (fw 376).1 noAccess) ?_
  exact .empty

theorem integerStatus (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 376 cur wire q) (status : HasWord s 10 2)
    (args : IntegerArgs a s key last) :
    ∃ t, Route engine .linuxRV a.b c ((integerStatusLog a.b).map Observation.step) s t ∧
      LoopAt l a t 388 cur wire q ∧ IntegerArgs a t key last := by
  obtain ⟨r0,p1⟩ := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 388)
    (by decide +kernel) (integerErrorDecode0 s (e.controls _ h.pc.frame).2.1) .ne 12 2 0
    (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u := jumpStep l.actualEntry 376 s (address l.actualEntry 388)
  change At (a := a) l u 388 at p1
  have started : LoopAt l a u 388 cur wire q := h.jump p1
  have log : [observe (address l.actualEntry 376) 376 s] = integerStatusLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at r0
  exact ⟨u,.block r0.path (integerStatusScope e),started,⟨args.tag.jump,args.finish.jump⟩⟩

def zeroIntegerLog (b : Buffers) : List Event :=
  [⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[]⟩,
   ⟨address b.entry 390,fetchWidth (address b.entry 390) 390,[]⟩]

theorem zeroIntegerScope (e : Loaded l a) : Scoped .linuxRV a.b (zeroIntegerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 388)
    (by change 388 + _ ≤ 1088;have := (fw 388).2;omega) (fw 388).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 390)
    (by change 390 + _ ≤ 1088;have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
  exact .empty

theorem zeroInteger (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 388 cur wire q) (args : IntegerArgs a s key last) :
    ∃ t, Route engine .linuxRV a.b c ((zeroIntegerLog a.b).map Observation.step) s t ∧
      LoopAt l a t 392 cur wire q ∧ IntegerArgs a t key last ∧
      HasWord t 10 0 ∧ HasWord t 11 0 := by
  let u := s
  have p1 := h.pc
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 10) (by decide +kernel)
    (integerErrorDecode1 u (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 by rfl] at r1 p2
  let v := regStep l.actualEntry 388 u 10 0
  change At (a := a) l v 390 at p2
  have zero : HasWord v 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 0) (dst := 11) (by decide +kernel)
    (integerErrorDecode2 v (e.controls _ p2.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 by rfl] at r2 p3
  let w := regStep l.actualEntry 390 v 11 0
  change At (a := a) l w 392 at p3
  have kept : LoopAt l a w 392 cur wire q := by
    refine ⟨p3,(h.sp.regKeep (by decide)).regKeep (by decide),
      (h.conn.regKeep (by decide)).regKeep (by decide),
      (h.cursor.regKeep (by decide)).regKeep (by decide),
      (h.stop.regKeep (by decide)).regKeep (by decide),
      (h.seen.regKeep (by decide)).regKeep (by decide),?_⟩
    rw [show bytes a w = bytes a v from bytesReg,show bytes a v = bytes a u from bytesReg]
    exact h.mem
  have log : [observe (address l.actualEntry 388) 388 u,
      observe (address l.actualEntry 390) 390 v] = zeroIntegerLog a.b := by
    rw [← e.located.entry];rfl
  have path : Path engine .linuxRV a.b (zeroIntegerLog a.b) s w := by
    rw [← log];exact r1.path.append r2.path
  exact ⟨w,.block path (zeroIntegerScope e),kept,
    ⟨(args.tag.regKeep (by decide)).regKeep (by decide),
      (args.finish.regKeep (by decide)).regKeep (by decide)⟩,
    zero.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

end Quic.TPRead.RISCV64
