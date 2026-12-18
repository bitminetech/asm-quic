import Proofs.QuicCertExtsX86Finish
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


structure Begun (a : Invocation os) (s : Cpu) : Prop where
  active : Live a s 30
  base : s.regs.rbx = a.b.base
  count : s.regs.r12 = BitVec.ofNat 64 a.input.size
  first : s.regs.rbp = BitVec.ofNat 64 a.b.start

theorem spanCells (e : Loaded load a) :
    inside a.b.input a.b.span 8 ∧ inside a.b.input (a.b.span+8) 8 ∧
      (a.b.span+8).toNat % 8 = 0 := by
  have g := e.geometry
  have ok : 8+8 ≤ a.b.input.size := by change _ ≤ 16; decide
  have z := HeapAlloc.Registered.inside_offset g.event (d := 0) (w := 8)
    (by change 0+8 ≤ 16; decide) (by decide)
  have pos : (a.b.span+8).toNat = a.b.span.toNat + 8 :=
    HeapAlloc.Registered.offset_nat g.event ok (by decide)
  refine ⟨?_,HeapAlloc.Registered.inside_offset g.event ok (by decide),?_⟩
  · simpa [Buffers.input] using z
  · rw [pos]; have := g.spanAlign; omega

def beginLog (b : Buffers) : List Event :=
  [⟨b.entry + 10,7,[]⟩,
   ⟨b.entry + 17,3,[]⟩,
   ⟨b.entry + 20,3,[]⟩,
   ⟨b.entry + 23,3,[(.read,b.span,8)]⟩,
   ⟨b.entry + 26,4,[(.read,b.span+8,8)]⟩]

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  obtain ⟨c0,c1,_⟩ := spanCells e
  refine Scoped.cons (g.observed (d := 10) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.span,8) from .inl c0))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.span+8,8) from .inl c1))) ?_
  exact Scoped.empty

theorem beginPath (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Begun a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨view,spill⟩ := h.done
  have bank : Bank a (bytes s.mem) := ⟨view,spill⟩
  obtain ⟨h0,h1,align⟩ := spanCells e
  obtain ⟨w0,w1⟩ := view.header e.geometry e.source
  have v0 : s.mem.readSize .q a.b.span = BitVec.ofNat 64 a.input.size :=
    (read_word _ _ (subvalid e.geometry.event h0)).trans w0
  have v1 : s.mem.readSize .q (a.b.span+8) = BitVec.ofNat 64 a.b.start :=
    (read_word _ _ (subvalid e.geometry.event h1)).trans w1
  have p := c.atPC
  have base : s.regs.rdi = a.b.base := by rw [c.regs];exact e.base
  have span : s.regs.rsi = a.b.span := by rw [c.regs];exact e.span
  have out : s.regs.rdx = a.b.output := by rw [c.regs];exact e.output
  have stk : s.regs.rsp-1304 = frameBase a.b := by
    rw [c.sp];unfold buffers frameBase;bv_omega
  let u7 := op4881ec18050000 s
  have r6 := site6 e p
  have p7 : At a u7 17 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u8 := op4889fb u7
  have r7 := site7 e p7
  have p8 : At a u8 20 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4989d6 u8
  have r8 := site8 e p8
  have p9 : At a u9 23 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op4c8b26 u9
  have r9 := site9 e p9
  have p10 : At a u10 26 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op488b6e08 u10
  have r10 := site10 e p10
  have p11 : At a u11 30 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have run := r6.append (r7.append (r8.append (r9.append (r10))))
  simp only [observe,p.pc,p7.pc,p8.pc,p9.pc,p10.pc,List.cons_append,List.nil_append] at run
  have at0 : u9.regs.rsi = a.b.span := span
  have at1 : u10.regs.rsi = a.b.span := span
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,at0,at1,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  refine ⟨u11,run,⟨p11,stk,bank,c.ambient,out⟩,base,?_,?_⟩
  · change s.mem.readSize .q (s.regs.rsi+0#64) = _
    rw [span,BitVec.add_zero,v0]
  · change s.mem.readSize .q (s.regs.rsi+8) = _
    rw [span,v1]

end Quic.CertExts.X86_64
