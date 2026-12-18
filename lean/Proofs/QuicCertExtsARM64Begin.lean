import Proofs.QuicCertExtsARM64Finish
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


structure Begun (a : Invocation os) (s : State) : Prop where
  active : Live a s 44
  base : reg s 19 = a.b.base
  count : reg s 21 = BitVec.ofNat 64 a.input.size
  first : reg s 20 = BitVec.ofNat 64 a.b.start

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
  [⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 32,4,[]⟩,
   ⟨b.entry + 36,4,[]⟩,
   ⟨b.entry + 40,4,[(.read,b.span,16)]⟩]

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  have whole : inside a.b.input a.b.span 16 := by simp [inside,Buffers.input]
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.span,16) from .inl whole))) ?_
  exact Scoped.empty

theorem beginPath (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Begun a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨view,spill⟩ := h.done
  have bank : Bank a (bytes s.mem) := ⟨view,spill⟩
  obtain ⟨h0,h1,align⟩ := spanCells e
  obtain ⟨w0,w1⟩ := view.header e.geometry e.source
  have v0 : s.mem.read64 a.b.span = BitVec.ofNat 64 a.input.size :=
    (read_word _ _ (subvalid e.geometry.event h0)).trans w0
  have v1 : s.mem.read64 (a.b.span+8) = BitVec.ofNat 64 a.b.start :=
    (read_word _ _ (subvalid e.geometry.event h1)).trans w1
  have p := c.atPC
  have base : reg s 0 = a.b.base := (c.kept 0 (by decide)).trans e.base
  have span : reg s 1 = a.b.span := (c.kept 1 (by decide)).trans e.span
  have out : reg s 2 = a.b.output := (c.kept 2 (by decide)).trans e.output
  have stk : s.sp-1264 = frameBase a.b := by
    rw [c.sp];unfold buffers saveBase;bv_omega
  let u8 := opd113c3ff s
  have r7 := site7 e p
  have p8 : At a u8 32 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u9 := opaa0003f3 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opaa0203f7 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := opa9405035 u10
  have r10 := site10 e p10 (Framed.read e p.frame _ _ (.inl (by
      change inside a.b.input (reg s 1) 8; rw [span];exact h0)))
    (Framed.read e p.frame _ _ (.inl (by
      change inside a.b.input (reg s 1+8) 8;rw [span];exact h1)))
  have p11 : At a u11 44 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have run := r7.append (r8.append (r9.append (r10)))
  have atSpan : reg u10 1 = a.b.span := span
  simp only [observe,atSpan,List.cons_append,List.nil_append] at run
  refine ⟨u11,run,⟨p11,stk,bank,out,c.vector,c.thread,c.fpsr,c.kept _ (by decide),
    rfl⟩,base,?_,?_⟩
  · change s.mem.read64 (reg s 1) = _
    rw [span,v0]
  · change s.mem.read64 (reg s 1+8) = _
    rw [span,v1]

end Quic.CertExts.ARM64
