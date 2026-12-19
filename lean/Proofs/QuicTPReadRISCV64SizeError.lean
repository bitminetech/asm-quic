import Proofs.QuicTPReadRISCV64SizeErrorSites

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

variable {q : Pending}

def sizeStatusLog (b : Buffers) : List Event :=
  [⟨b.entry+218,fetchWidth (address b.entry 218) 218,[]⟩]

theorem sizeStatusScope (e : Loaded l a) : Scoped .linuxRV a.b (sizeStatusLog a.b) := by
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (e.geometry.observed (d := 218)
    (by change 218 + _ ≤ 1088;have := (fw 218).2;omega) (fw 218).1 noAccess) ?_
  exact .empty

theorem sizeStatus (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 218 cur wire q) (status : HasWord s 10 2) :
    ∃ t, Route engine .linuxRV a.b c ((sizeStatusLog a.b).map Observation.step) s t ∧
      LoopAt l a t 230 cur wire q := by
  obtain ⟨r0,p1⟩ := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 230)
    (by decide +kernel) (sizeErrorDecode0 s (e.controls _ h.pc.frame).2.1) .ne 12 2 0
    (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u := jumpStep l.actualEntry 218 s (address l.actualEntry 230)
  change At (a := a) l u 230 at p1
  have started : LoopAt l a u 230 cur wire q := h.jump p1
  have log : [observe (address l.actualEntry 218) 218 s] = sizeStatusLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at r0
  exact ⟨u,.block r0.path (sizeStatusScope e),started⟩

def absentSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+230,fetchWidth (address b.entry 230) 230,[]⟩,
   ⟨b.entry+232,fetchWidth (address b.entry 232) 232,[]⟩,
   ⟨b.entry+234,fetchWidth (address b.entry 234) 234,[]⟩]

theorem absentSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (absentSizeLog a.b) := by
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (e.geometry.observed (d := 230)
    (by change 230 + _ ≤ 1088;have := (fw 230).2;omega) (fw 230).1 noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 232)
    (by change 232 + _ ≤ 1088;have := (fw 232).2;omega) (fw 232).1 noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 234)
    (by change 234 + _ ≤ 1088;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  exact .empty

theorem absentSize (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 230 cur wire q) :
    ∃ t, Route engine .linuxRV a.b c ((absentSizeLog a.b).map Observation.step) s t ∧
      LoopAt l a t 1054 cur wire q := by
  let u := s
  have p1 := h.pc
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 10) (by decide +kernel)
    (sizeErrorDecode1 u (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 by rfl] at r1 p2
  let v := regStep l.actualEntry 230 u 10 0
  change At (a := a) l v 232 at p2
  have zero : HasWord v 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 0) (dst := 11) (by decide +kernel)
    (sizeErrorDecode2 v (e.controls _ p2.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 by rfl] at r2 p3
  let w := regStep l.actualEntry 232 v 11 0
  change At (a := a) l w 234 at p3
  have kept : LoopAt l a w 234 cur wire q := by
    refine ⟨p3,(h.sp.regKeep (by decide)).regKeep (by decide),
      (h.conn.regKeep (by decide)).regKeep (by decide),
      (h.cursor.regKeep (by decide)).regKeep (by decide),
      (h.stop.regKeep (by decide)).regKeep (by decide),
      (h.seen.regKeep (by decide)).regKeep (by decide),?_⟩
    rw [show bytes a w = bytes a v from bytesReg,show bytes a v = bytes a u from bytesReg]
    exact h.mem
  obtain ⟨r3,p4⟩ := one_branch e p3 (lhs := 10) (rhs := 0) (target := 1054)
    (by decide +kernel) (sizeErrorDecode3 w (e.controls _ p3.frame).2.2) .eq 820 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) (zero.regKeep (by decide)) rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 234 w (address l.actualEntry 1054)
  change At (a := a) l t 1054 at p4
  have log : [observe (address l.actualEntry 230) 230 u,
      observe (address l.actualEntry 232) 232 v,observe (address l.actualEntry 234) 234 w] = absentSizeLog a.b := by
    rw [← e.located.entry];rfl
  have path : Path engine .linuxRV a.b (absentSizeLog a.b) s t := by
    rw [← log];exact r1.path.append (r2.path.append r3.path)
  exact ⟨t,.block path (absentSizeScope e),kept.jump p4⟩

end Quic.TPRead.RISCV64
