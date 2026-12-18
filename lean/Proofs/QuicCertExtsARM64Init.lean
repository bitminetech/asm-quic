import Proofs.QuicCertExtsAccumulator
import Proofs.QuicCertExtsARM64Begin
namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


theorem slotAt (b : Buffers) (os : OS) (d : Nat) :
    frameBase b + BitVec.ofNat 64 (0+d) = b.slot os.profile d := by
  unfold Buffers.slot Buffers.stage
  rw [BitVec.ofNat_add,←BitVec.add_assoc]
  cases os <;> rfl

structure Ready (a : Invocation os) (s : State) (off cursor n : Nat) : Prop where
  active : Live a s off
  base : reg s 19 = a.b.base
  pos : reg s 20 = BitVec.ofNat 64 cursor
  stop : reg s 21 = BitVec.ofNat 64 (a.b.start+a.input.size)
  table : reg s 24 = a.b.slot os.profile (96+4*n)

def initLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 44,4,[(.write,b.slot os.profile 40,8)]⟩,
   ⟨b.entry + 48,4,[(.write,b.slot os.profile 48,16)]⟩,
   ⟨b.entry + 52,4,[]⟩,
   ⟨b.entry + 56,4,[]⟩]

theorem initScope (e : Loaded load a) :
    Scoped os.profile a.b (initLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 40,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 48,16) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem initPath (e : Loaded load a) (c : Begun a s) :
    ∃ t, Runs a (initLog a.b os) s t ∧ Ready a t 60 a.b.start 0 ∧
      Accumulator os.profile a.b (bytes t.mem) reject := by
  have h := c.active
  have g := e.geometry
  have b1 := (g.slotInside (off := 40) (n := 8) (by decide) (by decide)).1
  have b2 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).1
  have b3 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).1
  have slot1 : s.sp + 40 = a.b.slot os.profile 40 := by rw [h.stack];exact slotAt a.b os 40
  have slot2 : s.sp + 48 = a.b.slot os.profile 48 := by rw [h.stack];exact slotAt a.b os 48
  have slot3 : s.sp + 56 = a.b.slot os.profile 56 := by rw [h.stack];exact slotAt a.b os 56
  have slot4 : s.sp + 96 = a.b.slot os.profile 96 := by rw [h.stack];exact slotAt a.b os 96
  have p := h.atPC

  let u := opf90017f4 s
  have r0 := site11 e p (aligned_sp e h.stack) (Framed.write e p.frame _ _ (.inr (slot1.symm ▸ b1)))
  obtain ⟨f1,m1⟩ := store_at e p.frame (t := u) (w := BitVec.ofNat 64 a.b.start) (.inr b1)
    (by unfold u opf90017f4;rw [slot1,c.first])
  have p1 : At a u 48 := by
    refine ⟨?_,p.live,f1⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have slot2' : u.sp+48 = a.b.slot os.profile 48 := slot2
  have slot3' : u.sp+48+8 = a.b.slot os.profile 56 := by rw [BitVec.add_assoc];exact slot3
  have r1 := site12 e p1 (aligned_sp e h.stack) (Framed.write e f1 _ _ (.inr (slot2'.symm ▸ b2)))
    (Framed.write e f1 _ _ (.inr (slot3'.symm ▸ b3)))
  let mid := {u with mem := u.mem.write64 (a.b.slot os.profile 48) 0}
  let v := opa9037fff u
  obtain ⟨f2,m2⟩ := store_at e f1 (t := mid) (w := 0) (.inr b2) rfl
  obtain ⟨f3,m3⟩ := store_at e f2 (t := v) (w := 0) (.inr b3)
    (by unfold v opa9037fff mid;rw [slot3',slot2'])
  have p2 : At a v 52 := by
    refine ⟨?_,p.live,f3⟩
    change u.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let w := op8b150295 v
  have p3 : At a w 56 := by
    refine ⟨?_,p.live,f3⟩
    change v.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let t := op910183f8 w
  have p4 : At a t 60 := by
    refine ⟨?_,p.live,f3⟩
    change w.pc + 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append ((site13 e p2).append (site14 e p3)))
  simp only [observe,slot1,slot2',List.cons_append,List.nil_append] at run
  have eq : bytes t.mem = initialArea os.profile a.b (bytes s.mem) := by
    change bytes v.mem = _
    rw [m3,m2,m1];rfl
  have bank := bank_update e h.bank (areaLocal g _)
  have acc := Accumulator.start g (bytes s.mem)
  rw [←eq] at bank acc
  refine ⟨t,run,⟨⟨p4,h.stack,bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,
    c.base,c.first,?_,slot4⟩,acc⟩
  change reg s 20 + reg s 21 = _
  rw [c.first,c.count,BitVec.ofNat_add]

end Quic.CertExts.ARM64
