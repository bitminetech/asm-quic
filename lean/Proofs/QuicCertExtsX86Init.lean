import Proofs.QuicCertExtsAccumulator
import Proofs.QuicCertExtsX86Begin
namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem slotAt (b : Buffers) (os : OS) (d : Nat) :
    frameBase b + BitVec.ofNat 64 (32+d) = b.slot os.profile d := by
  unfold Buffers.slot Buffers.stage
  rw [BitVec.ofNat_add,←BitVec.add_assoc]
  cases os <;> rfl

structure Ready (a : Invocation os) (s : Cpu) (off cursor n : Nat) : Prop where
  active : Live a s off
  base : s.regs.rbx = a.b.base
  pos : s.regs.rbp = BitVec.ofNat 64 cursor
  stop : s.regs.r12 = BitVec.ofNat 64 (a.b.start+a.input.size)
  table : s.regs.r15 = a.b.slot os.profile (96+4*n)

def initLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 30,5,[(.write,b.slot os.profile 40,8)]⟩,
   ⟨b.entry + 35,9,[(.write,b.slot os.profile 48,8)]⟩,
   ⟨b.entry + 44,9,[(.write,b.slot os.profile 56,8)]⟩,
   ⟨b.entry + 53,3,[]⟩,
   ⟨b.entry + 56,8,[]⟩]

theorem initScope (e : Loaded load a) :
    Scoped os.profile a.b (initLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 30) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 40,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 35) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 48,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 56,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 53) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56) (w := 8) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem initPath (e : Loaded load a) (c : Begun a s) :
    ∃ t, Runs a (initLog a.b os) s t ∧ Ready a t 64 a.b.start 0 ∧
      Accumulator os.profile a.b (bytes t.mem) reject := by
  have h := c.active
  have g := e.geometry
  have b1 := (g.slotInside (off := 40) (n := 8) (by decide) (by decide)).1
  have b2 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).1
  have b3 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).1
  have slot1 : s.regs.rsp + 72 = a.b.slot os.profile 40 := by rw [h.stack];exact slotAt a.b os 40
  have slot2 : s.regs.rsp + 80 = a.b.slot os.profile 48 := by rw [h.stack];exact slotAt a.b os 48
  have slot3 : s.regs.rsp + 88 = a.b.slot os.profile 56 := by rw [h.stack];exact slotAt a.b os 56
  have slot4 : s.regs.rsp + 128 = a.b.slot os.profile 96 := by rw [h.stack];exact slotAt a.b os 96
  have p := h.atPC
  let u := op48896c2448 s
  have r0 := site11 e p
  have addr0 : s.regs.rsp+72 = a.b.slot os.profile 40 := slot1
  obtain ⟨f1,m1⟩ := store_at e p.frame (t := u) (w := BitVec.ofNat 64 a.b.start) (.inr b1)
    (by unfold u op48896c2448;rw [addr0,c.first])
  have p1 : At a u 35 := by
    refine ⟨?_,p.live,f1⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  let v := op48c744245000000000 u
  have r1 := site12 e p1
  have addr1 : u.regs.rsp+80 = a.b.slot os.profile 48 := slot2
  obtain ⟨f2,m2⟩ := store_at e p1.frame (t := v) (w := 0) (.inr b2)
    (by unfold v op48c744245000000000;rw [addr1])
  have p2 : At a v 44 := by
    refine ⟨?_,p.live,f2⟩
    change u.rip + 9 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let w := op48c744245800000000 v
  have r2 := site13 e p2
  have addr2 : v.regs.rsp+88 = a.b.slot os.profile 56 := slot3
  obtain ⟨f3,m3⟩ := store_at e p2.frame (t := w) (w := 0) (.inr b3)
    (by unfold w op48c744245800000000;rw [addr2])
  have p3 : At a w 53 := by
    refine ⟨?_,p.live,f3⟩
    change v.rip + 9 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u15 := op4901ec w
  have r14 := site14 e p3
  have p15 : At a u15 56 := by
    refine ⟨?_,p3.live,p3.frame⟩
    change w.rip + 3 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  let u16 := op4c8dbc2480000000 u15
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change u15.rip + 8 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have tailRun := r14.append (r15)

  have run := r0.append (r1.append (r2.append tailRun))
  simp only [observe,p.pc,p1.pc,p2.pc,p3.pc,p15.pc,List.cons_append,List.nil_append,
    Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,addr0,addr1,addr2] at run
  have eq : bytes u16.mem = initialArea os.profile a.b (bytes s.mem) := by
    change bytes w.mem = _
    rw [m3,m2,m1];rfl
  have bank := bank_update e h.bank (areaLocal g _)
  have acc := Accumulator.start g (bytes s.mem)
  rw [←eq] at bank acc
  refine ⟨u16,run,⟨⟨p16,h.stack,bank,h.ambient,h.out⟩,c.base,c.first,?_,slot4⟩,acc⟩
  change s.regs.r12 + s.regs.rbp = _
  rw [c.first,c.count,BitVec.ofNat_add,BitVec.add_comm]

end Quic.CertExts.X86_64
