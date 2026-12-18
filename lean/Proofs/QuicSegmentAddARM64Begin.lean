import Proofs.QuicSegmentAddARM64Live
import Proofs.QuicSegmentAddWords


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def beginLog (b : Buffers) : List Event :=
  [⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 32,4,[]⟩,
   ⟨b.entry + 36,4,[(.read,b.args,16)]⟩,
   ⟨b.entry + 40,4,[(.read,b.args+16,16)]⟩,
   ⟨b.entry + 44,4,[]⟩,
   ⟨b.entry + 48,4,[]⟩,
   ⟨b.entry + 52,4,[]⟩]

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  have ok9 : inside a.b.input (a.b.args) 16 := by
    have fit : 0 + 16 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    simpa [Buffers.input] using seen
  have ok10 : inside a.b.input (a.b.args+16) 16 := by
    have fit : 16 + 16 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    exact seen
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.args,16) from .inl ok9))) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.args+16,16) from .inl ok10))) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginPath (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Iteration a t 56 a.x.arena
      a.x.request.start (StreamDropRx.headField a.x.request.stream) := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  obtain ⟨arena,w0,w1,w2,w3⟩ := seen.inputs e.geometry e.input
  have arg0 : reg s 0 = a.b.state := (c.kept 0 (by decide)).trans e.state
  have arg1 : reg s 1 = a.b.args := (c.kept 1 (by decide)).trans e.args
  have arg2 : reg s 2 = a.b.data := (c.kept 2 (by decide)).trans e.data
  have arg3 : reg s 3 = a.b.outcome := (c.kept 3 (by decide)).trans e.outcome
  have p := c.atPC
  have val0 : s.mem.read64 (a.b.args) = BitVec.ofNat 64 a.x.request.stream := (read_word _ _ w0.fit).trans w0.value
  have val1 : s.mem.read64 (a.b.args+8) = BitVec.ofNat 64 a.x.request.start := (read_word _ _ w1.fit).trans w1.value
  have val2 : s.mem.read64 (a.b.args+16) = BitVec.ofNat 64 a.x.request.stop := (read_word _ _ w2.fit).trans w2.value
  have val3 : s.mem.read64 (a.b.args+24) = BitVec.ofNat 64 a.x.request.skip := (read_word _ _ w3.fit).trans w3.value
  have endArg : a.b.args+16+8 = a.b.args+24 := by rw [BitVec.add_assoc];rfl
  let u8 := opaa0003fb s
  have r7 := site7 e p
  have p8 : At a u8 32 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u9 := opaa0303f3 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opa9405429 u9
  have r9 := site9 e p9 (by change s.mem.canRead (reg s 1) 8 = true;rw [arg1];exact p.frame.read e _ _ w0.scope) (by change s.mem.canRead (reg s 1+8) 8 = true;rw [arg1];exact p.frame.read e _ _ w1.scope)
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := opa9412837 u10
  have r10 := site10 e p10 (by change s.mem.canRead (reg s 1+16) 8 = true;rw [arg1];exact p.frame.read e _ _ w2.scope) (by change s.mem.canRead (reg s 1+16+8) 8 = true;rw [arg1,endArg];exact p.frame.read e _ _ w3.scope)
  have p11 : At a u11 44 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op8b0a0056 u11
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op8b090378 u12
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := op9104c318 u13
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,p13.live,p13.frame⟩
    change u13.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have run := r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13))))))
  refine ⟨u14,?_,⟨p14,?_,bank,arg3,c.vector,c.thread,c.fpsr,c.kept _ (by decide),c.kept _ (by decide)⟩,
    arg0,?_,?_,?_,?_,arena⟩
  · simp only [observe,List.cons_append,List.nil_append] at run
    have q : reg u9 1 = a.b.args := arg1
    have z : reg u10 1 = a.b.args := arg1
    rw [q,z] at run
    exact run
  · exact c.sp.trans (show saveBase (buffers a) = frameBase a.b from BitVec.add_zero _)
  · change s.mem.read64 (reg s 1+16) = _
    rw [arg1,val2]
  · change s.mem.read64 (reg s 1+8) = _
    rw [arg1,val1]
  · change reg s 2 + s.mem.read64 (reg s 1+16+8) = _
    rw [arg1,endArg,arg2,val3,Request.source,Nat.sub_self,Nat.add_zero]
  · change reg s 0 + s.mem.read64 (reg s 1) + 304 = _
    rw [arg0,arg1,val0,StreamDropRx.headField,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

end Quic.SegmentAdd.ARM64
