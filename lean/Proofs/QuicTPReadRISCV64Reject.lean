import Proofs.QuicTPReadRISCV64RejectSites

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

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry+134,fetchWidth (address b.entry 134) 134,[]⟩,
   ⟨b.entry+146,fetchWidth (address b.entry 146) 146,[]⟩,
   ⟨b.entry+148,fetchWidth (address b.entry 148) 148,[]⟩,
   ⟨b.entry+150,fetchWidth (address b.entry 150) 150,[]⟩]

theorem rejectScope (e : Loaded l a) : Scoped .linuxRV a.b (rejectLog a.b) := by
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (e.geometry.observed (d := 134)
    (by change 134 + _ ≤ 1088;have := (fw 134).2;omega) (fw 134).1 noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 146)
    (by change 146 + _ ≤ 1088;have := (fw 146).2;omega) (fw 146).1 noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 148)
    (by change 148 + _ ≤ 1088;have := (fw 148).2;omega) (fw 148).1 noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 150)
    (by change 150 + _ ≤ 1088;have := (fw 150).2;omega) (fw 150).1 noAccess) ?_
  exact .empty

theorem rejectTag (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 134 cur wire q) (status : HasWord s 10 2) :
    ∃ t, Route engine .linuxRV a.b c ((rejectLog a.b).map Observation.step) s t ∧
      LoopAt l a t 1054 cur wire q := by
  obtain ⟨r0,p1⟩ := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 146)
    (by decide +kernel) (rejectDecode0 s (e.controls _ h.pc.frame).2.1) .ne 12 2 0
    (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u := jumpStep l.actualEntry 134 s (address l.actualEntry 146)
  change At (a := a) l u 146 at p1
  have started : LoopAt l a u 146 cur wire q := h.jump p1
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 10) (by decide +kernel)
    (rejectDecode1 u (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 by rfl] at r1 p2
  let v := regStep l.actualEntry 146 u 10 0
  change At (a := a) l v 148 at p2
  have zero : HasWord v 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 0) (dst := 11) (by decide +kernel)
    (rejectDecode2 v (e.controls _ p2.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 by rfl] at r2 p3
  let w := regStep l.actualEntry 148 v 11 0
  change At (a := a) l w 150 at p3
  have kept : LoopAt l a w 150 cur wire q := by
    refine ⟨p3,(started.sp.regKeep (by decide)).regKeep (by decide),
      (started.conn.regKeep (by decide)).regKeep (by decide),
      (started.cursor.regKeep (by decide)).regKeep (by decide),
      (started.stop.regKeep (by decide)).regKeep (by decide),
      (started.seen.regKeep (by decide)).regKeep (by decide),?_⟩
    rw [show bytes a w = bytes a v from bytesReg,show bytes a v = bytes a u from bytesReg]
    exact started.mem
  obtain ⟨r3,p4⟩ := one_branch e p3 (lhs := 10) (rhs := 0) (target := 1054)
    (by decide +kernel) (rejectDecode3 w (e.controls _ p3.frame).2.2) .eq 904 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) (zero.regKeep (by decide)) rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 150 w (address l.actualEntry 1054)
  change At (a := a) l t 1054 at p4
  have log : [observe (address l.actualEntry 134) 134 s,observe (address l.actualEntry 146) 146 u,
      observe (address l.actualEntry 148) 148 v,observe (address l.actualEntry 150) 150 w] = rejectLog a.b := by
    rw [← e.located.entry];rfl
  have path : Path engine .linuxRV a.b (rejectLog a.b) s t := by
    rw [← log];exact r0.path.append (r1.path.append (r2.path.append r3.path))
  exact ⟨t,.block path (rejectScope e),kept.jump p4⟩

end Quic.TPRead.RISCV64
