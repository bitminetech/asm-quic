import Proofs.QuicSegmentAddX86Live
import Proofs.QuicSegmentAddWords


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure LoadedArgs (a : Invocation os) (s : Cpu) : Prop where
  active : Live a s 35
  arena : Mirror a.b.extent (view (bytes s.mem) a.b.state) a.x.arena
  state : s.regs.r15 = a.b.state
  data : s.regs.rdx = a.b.data
  stream : s.regs.rbp = BitVec.ofNat 64 a.x.request.stream
  start : s.regs.r12 = BitVec.ofNat 64 a.x.request.start
  stop : s.regs.r14 = BitVec.ofNat 64 a.x.request.stop
  skip : s.regs.r13 = BitVec.ofNat 64 a.x.request.skip

def beginLog (b : Buffers) : List Event :=
  [⟨b.entry + 10,4,[]⟩,
   ⟨b.entry + 14,3,[]⟩,
   ⟨b.entry + 17,3,[]⟩,
   ⟨b.entry + 20,3,[(.read,b.args,8)]⟩,
   ⟨b.entry + 23,4,[(.read,b.args+8,8)]⟩,
   ⟨b.entry + 27,4,[(.read,b.args+16,8)]⟩,
   ⟨b.entry + 31,4,[(.read,b.args+24,8)]⟩,
   ⟨b.entry + 35,3,[]⟩,
   ⟨b.entry + 38,3,[]⟩,
   ⟨b.entry + 41,7,[]⟩]

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  have ok9 : inside a.b.input (a.b.args) 8 := by
    have fit : 0 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    simpa [Buffers.input] using seen
  have ok10 : inside a.b.input (a.b.args+8) 8 := by
    have fit : 8 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    exact seen
  have ok11 : inside a.b.input (a.b.args+16) 8 := by
    have fit : 16 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    exact seen
  have ok12 : inside a.b.input (a.b.args+24) 8 := by
    have fit : 24 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    exact seen
  refine Scoped.cons (g.observed (d := 10) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.args,8) from .inl ok9))) ?_
  refine Scoped.cons (g.observed (d := 23) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.args+8,8) from .inl ok10))) ?_
  refine Scoped.cons (g.observed (d := 27) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.args+16,8) from .inl ok11))) ?_
  refine Scoped.cons (g.observed (d := 31) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.args+24,8) from .inl ok12))) ?_
  refine Scoped.cons (g.observed (d := 35) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 38) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 41) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def loadLog (b : Buffers) : List Event :=
  [⟨b.entry + 10,4,[]⟩,
   ⟨b.entry + 14,3,[]⟩,
   ⟨b.entry + 17,3,[]⟩,
   ⟨b.entry + 20,3,[(.read,b.args,8)]⟩,
   ⟨b.entry + 23,4,[(.read,b.args+8,8)]⟩,
   ⟨b.entry + 27,4,[(.read,b.args+16,8)]⟩,
   ⟨b.entry + 31,4,[(.read,b.args+24,8)]⟩]

def addressLog (b : Buffers) : List Event := [⟨b.entry + 35,3,[]⟩,
   ⟨b.entry + 38,3,[]⟩,
   ⟨b.entry + 41,7,[]⟩]

theorem loadArgs (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a (loadLog a.b) s t ∧ LoadedArgs a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  obtain ⟨arena,w0,w1,w2,w3⟩ := seen.inputs e.geometry e.input
  have arg0 : s.regs.rdi = a.b.state := by rw [c.regs];exact e.state
  have arg1 : s.regs.rsi = a.b.args := by rw [c.regs];exact e.args
  have arg2 : s.regs.rdx = a.b.data := by rw [c.regs];exact e.data
  have arg3 : s.regs.rcx = a.b.outcome := by rw [c.regs];exact e.outcome
  have p := c.atPC
  have val0 : s.mem.readSize .q (a.b.args) = BitVec.ofNat 64 a.x.request.stream := (read_word _ _ w0.fit).trans w0.value
  have val1 : s.mem.readSize .q (a.b.args+8) = BitVec.ofNat 64 a.x.request.start := (read_word _ _ w1.fit).trans w1.value
  have val2 : s.mem.readSize .q (a.b.args+16) = BitVec.ofNat 64 a.x.request.stop := (read_word _ _ w2.fit).trans w2.value
  have val3 : s.mem.readSize .q (a.b.args+24) = BitVec.ofNat 64 a.x.request.skip := (read_word _ _ w3.fit).trans w3.value
  let u7 := op4883ec38 s
  have r6 := site6 e p
  have p7 : At a u7 14 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989ff u7
  have r7 := site7 e p7
  have p8 : At a u8 17 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4889cb u8
  have r8 := site8 e p8
  have p9 : At a u9 20 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op488b2e u9
  have r9 := site9 e p9
  have p10 : At a u10 23 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op4c8b6608 u10
  have r10 := site10 e p10
  have p11 : At a u11 27 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op4c8b7610 u11
  have r11 := site11 e p11
  have p12 : At a u12 31 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.rip + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op4c8b6e18 u12
  have r12 := site12 e p12
  have p13 : At a u13 35 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.rip + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have run := r6.append (r7.append (r8.append (r9.append (r10.append (r11.append r12)))))
  simp only [observe,p.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,p12.pc,List.cons_append,List.nil_append] at run
  refine ⟨u13,?_,⟨p13,?_,bank,?_,arg3⟩,arena,arg0,arg2,?_,?_,?_,?_⟩
  · have at0 : u9.regs.rsi = a.b.args := arg1
    have at1 : u10.regs.rsi = a.b.args := arg1
    have at2 : u11.regs.rsi = a.b.args := arg1
    have at3 : u12.regs.rsi = a.b.args := arg1
    simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,at0,at1,at2,at3,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
    exact run
  · change s.regs.rsp-56 = frameBase a.b
    rw [c.sp];unfold buffers frameBase;bv_omega
  · exact c.ambient
  · change s.mem.readSize .q (s.regs.rsi+0#64) = _
    rw [arg1,BitVec.add_zero,val0]
  · change s.mem.readSize .q (s.regs.rsi+8) = _
    rw [arg1,val1]
  · change s.mem.readSize .q (s.regs.rsi+16) = _
    rw [arg1,val2]
  · change s.mem.readSize .q (s.regs.rsi+24) = _
    rw [arg1,val3]

theorem setPointers (e : Loaded load a) (c : LoadedArgs a s) :
    ∃ t, Runs a (addressLog a.b) s t ∧ Iteration a t 48 a.x.arena
      a.x.request.start (StreamDropRx.headField a.x.request.stream) := by
  have h := c.active
  have p := h.atPC
  let u14 := op4901d5 s
  have r13 := site13 e p
  have p14 : At a u14 38 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u15 := op4c01fd u14
  have r14 := site14 e p14
  have p15 : At a u15 41 := by
    refine ⟨?_,p14.live,p14.frame⟩
    change u14.rip + 3 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := op4881c530010000 u15
  have r15 := site15 e p15
  have p16 : At a u16 48 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change u15.rip + 7 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have run := r13.append (r14.append (r15))
  simp only [observe,p.pc,p14.pc,p15.pc,List.cons_append,List.nil_append] at run
  refine ⟨u16,run,⟨p16,h.stack,h.bank,h.ambient,h.out⟩,c.state,c.stop,c.start,?_,?_,c.arena⟩
  · change s.regs.r13 + s.regs.rdx = _
    rw [c.skip,c.data,Request.source,Nat.sub_self,Nat.add_zero,BitVec.add_comm]
  · change s.regs.rbp + s.regs.r15 + 304 = _
    rw [c.stream,c.state,StreamDropRx.headField,BitVec.ofNat_add,BitVec.add_comm _ a.b.state,BitVec.add_assoc]
    rfl

theorem beginPath (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Iteration a t 48 a.x.arena
      a.x.request.start (StreamDropRx.headField a.x.request.stream) := by
  obtain ⟨u,r,c'⟩ := loadArgs e c
  obtain ⟨t,q,k⟩ := setPointers e c'
  exact ⟨t,r.append q,k⟩

end Quic.SegmentAdd.X86_64
