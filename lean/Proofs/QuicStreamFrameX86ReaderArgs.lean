import Proofs.QuicStreamFrameReaderKey
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ReaderSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

def stagedReader (q : Request) (fit : representable q) :=
  (96,arenaWord q)::(88,lengthValue q fit)::(80,q.offset.toBitVec)::sizeSlots q fit

theorem usedSlots (q : Request) (fit : representable q) :
    ∀ x ∈ readerSlots q fit, x ∈ stagedReader q fit := by
  intro x hx
  simp only [readerSlots,List.mem_cons,List.not_mem_nil] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|no <;> simp_all [stagedReader,sizeSlots,lengthSlots]

structure BeforeReader {os : OS} (a : Invocation os) (fit : representable a.b.q) (t : Cpu) : Prop where
  active : Active a t (callOffset .reader)
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (stagedReader a.b.q fit)
  pair : LengthPair os.profile a.b fit (bytes t.mem)
  arg0 : t.regs.rdi = a.b.stream
  arg1 : t.regs.rsi = a.b.arena
  arg2 : t.regs.rdx = localPtr os.profile a.b 80
  arg3 : t.regs.rcx = localPtr os.profile a.b 96
  arg4 : t.regs.r8 = a.b.output

theorem arenaFirst (g : Geometry os.profile a.b) : inside a.b.state a.b.arena 8 :=
  includes (by change 8 ≤ a.b.q.arena;have := g.conn;omega)

def readerArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+282,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+286,5,[(.write,localPtr p b 80,8)]⟩,
   ⟨b.entry+291,5,[(.read,localPtr p b 40,8)]⟩,
   ⟨b.entry+296,5,[(.write,localPtr p b 88,8)]⟩,
   ⟨b.entry+301,3,[(.read,b.arena,8)]⟩,
   ⟨b.entry+304,5,[(.write,localPtr p b 96,8)]⟩,
   ⟨b.entry+309,3,[]⟩,
   ⟨b.entry+312,3,[]⟩,
   ⟨b.entry+315,5,[]⟩,
   ⟨b.entry+320,5,[]⟩,
   ⟨b.entry+325,3,[]⟩]

theorem readerArgsScope (e : Loaded l a) : Scoped os.profile a.b (readerArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 282)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b a.b.request 8 from
        .inr (.inr (.inl g.firstArg))))) ?_
  refine Scoped.cons (g.observed (d := 286)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 80,8)) (show writes os.profile a.b (localPtr os.profile a.b 80) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 291)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 40,8)) (show reads os.profile a.b (localPtr os.profile a.b 40) 8 from
        .inr (.inr (.inr (.inr (g.localInside (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 88,8)) (show writes os.profile a.b (localPtr os.profile a.b 88) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 301)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena,8)) (show reads os.profile a.b a.b.arena 8 from
        .inl (arenaFirst g)))) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 96,8)) (show writes os.profile a.b (localPtr os.profile a.b 96) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 309)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 315)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 325)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private structure StagedArgs {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) (pc : Nat) (xs : List (Nat × Address)) : Prop where
  active : Active a t pc
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) xs
  pair : LengthPair os.profile a.b fit (bytes t.mem)

private theorem prepare282 (e : Loaded l a)
    (h : SizedFrame a fit s) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+282,4,[(.read,a.b.request,8)]⟩,
      ⟨a.b.entry+286,5,[(.write,localPtr os.profile a.b 80,8)]⟩] s t ∧
      StagedArgs a fit t 291 ((80,a.b.q.offset.toBitVec)::sizeSlots a.b.q fit) := by
  have g := e.geometry
  have act := h.active
  have ptr (d : Nat) : s.regs.rsp+BitVec.ofNat 64 d = localPtr os.profile a.b d := by
    rw [act.sp];exact localCell d
  have p0 : s.rip = a.b.entry+282 := act.pc
  have v282 : s.regs.r13 = a.b.request := act.request
  let s1 := inst282 s
  have r0 := at_inst282 (s := s) e act.frame act.live p0
  have p1 : s1.rip = a.b.entry+286 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have step0 : Path engine os.profile a.b [⟨a.b.entry+282,4,[(.read,a.b.request,8)]⟩] s s1 := by
    rw [← v282]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p0] using r0
  have data80 : s.mem.readSize .q (s.regs.r13) = a.b.q.offset.toBitVec := by
    erw [v282,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.args g.firstArg)]
    exact h.setup.bank.offset_eq g e.fields (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
  have v286 : s1.regs.rsp+80 = localPtr os.profile a.b 80 := ptr 80
  have w80 : writes os.profile a.b (localPtr os.profile a.b 80) 8 := localWrite g (by decide) (by decide)
  let s2 := inst286 s1
  have r1 := at_inst286 (s := s1) e act.frame act.live p1
  have p2 : s2.rip = a.b.entry+291 := by
    change s1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have step1 : Path engine os.profile a.b [⟨a.b.entry+286,5,[(.write,localPtr os.profile a.b 80,8)]⟩] s1 s2 := by
    rw [← v286]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p1] using r1
  obtain ⟨f80,m80⟩ := store_at (s := s1) e act.frame (t := s2) (w := a.b.q.offset.toBitVec) w80
    (by rw [← v286,← data80];rfl)
  have b80 := h.setup.add (i := 80) g (by decide)
    (by simp [sizeSlots,lengthSlots] <;> decide) m80
  have l80 := h.pair.store (i := 80) g (by decide) m80
  exact ⟨s2,step0.append (step1),
    ⟨f80,p2,b80.original,act.sp,act.arena,act.stream,act.request,act.packet,
      act.output,act.report,act.live,act.direction,act.ambient⟩,
    b80,l80⟩

private theorem prepare291 (e : Loaded l a)
    (h : StagedArgs a fit s 291 ((80,a.b.q.offset.toBitVec)::sizeSlots a.b.q fit)) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+291,5,[(.read,localPtr os.profile a.b 40,8)]⟩,
      ⟨a.b.entry+296,5,[(.write,localPtr os.profile a.b 88,8)]⟩] s t ∧
      StagedArgs a fit t 301 ((88,lengthValue a.b.q fit)::(80,a.b.q.offset.toBitVec)::sizeSlots a.b.q fit) := by
  have g := e.geometry
  have act := h.active
  have ptr (d : Nat) : s.regs.rsp+BitVec.ofNat 64 d = localPtr os.profile a.b d := by
    rw [act.sp];exact localCell d
  have p2 : s.rip = a.b.entry+291 := act.pc
  have v291 : s.regs.rsp+40 = localPtr os.profile a.b 40 := ptr 40
  let s3 := inst291 s
  have r2 := at_inst291 (s := s) e act.frame act.live p2
  have p3 : s3.rip = a.b.entry+296 := by
    change s.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have step2 : Path engine os.profile a.b [⟨a.b.entry+291,5,[(.read,localPtr os.profile a.b 40,8)]⟩] s s3 := by
    rw [← v291]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p2] using r2
  have data88 : s.mem.readSize .q (s.regs.rsp+40) = lengthValue a.b.q fit := by
    erw [v291,Quic.TPWrite.X86_64.read_word _ _ (lengthInput g)]
    exact h.setup.get (i := 40) (by simp [sizeSlots,lengthSlots])
  have v296 : s3.regs.rsp+88 = localPtr os.profile a.b 88 := ptr 88
  have w88 : writes os.profile a.b (localPtr os.profile a.b 88) 8 := localWrite g (by decide) (by decide)
  let s4 := inst296 s3
  have r3 := at_inst296 (s := s3) e act.frame act.live p3
  have p4 : s4.rip = a.b.entry+301 := by
    change s3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have step3 : Path engine os.profile a.b [⟨a.b.entry+296,5,[(.write,localPtr os.profile a.b 88,8)]⟩] s3 s4 := by
    rw [← v296]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p3] using r3
  obtain ⟨f88,m88⟩ := store_at (s := s3) e act.frame (t := s4) (w := lengthValue a.b.q fit) w88
    (by rw [← v296,← data88];rfl)
  have b88 := h.setup.add (i := 88) g (by decide)
    (by simp [sizeSlots,lengthSlots] <;> decide) m88
  have l88 := h.pair.store (i := 88) g (by decide) m88
  exact ⟨s4,step2.append (step3),
    ⟨f88,p4,b88.original,act.sp,act.arena,act.stream,act.request,act.packet,
      act.output,act.report,act.live,act.direction,act.ambient⟩,
    b88,l88⟩

private theorem prepare301 (e : Loaded l a)
    (h : StagedArgs a fit s 301 ((88,lengthValue a.b.q fit)::(80,a.b.q.offset.toBitVec)::sizeSlots a.b.q fit)) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+301,3,[(.read,a.b.arena,8)]⟩,
      ⟨a.b.entry+304,5,[(.write,localPtr os.profile a.b 96,8)]⟩] s t ∧
      StagedArgs a fit t 309 (stagedReader a.b.q fit) := by
  have g := e.geometry
  have act := h.active
  have ptr (d : Nat) : s.regs.rsp+BitVec.ofNat 64 d = localPtr os.profile a.b d := by
    rw [act.sp];exact localCell d
  have p4 : s.rip = a.b.entry+301 := act.pc
  have v301 : s.regs.r15 = a.b.arena := act.arena
  let s5 := inst301 s
  have r4 := at_inst301 (s := s) e act.frame act.live p4
  have p5 : s5.rip = a.b.entry+304 := by
    change s.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have step4 : Path engine os.profile a.b [⟨a.b.entry+301,3,[(.read,a.b.arena,8)]⟩] s s5 := by
    rw [← v301]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p4] using r4
  have data96 : s.mem.readSize .q (s.regs.r15) = arenaWord a.b.q := by
    erw [v301,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.state (arenaFirst g))]
    exact h.setup.bank.arenaWord_eq g e.fields (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
  have v304 : s5.regs.rsp+96 = localPtr os.profile a.b 96 := ptr 96
  have w96 : writes os.profile a.b (localPtr os.profile a.b 96) 8 := localWrite g (by decide) (by decide)
  let s6 := inst304 s5
  have r5 := at_inst304 (s := s5) e act.frame act.live p5
  have p6 : s6.rip = a.b.entry+309 := by
    change s5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  have step5 : Path engine os.profile a.b [⟨a.b.entry+304,5,[(.write,localPtr os.profile a.b 96,8)]⟩] s5 s6 := by
    rw [← v304]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p5] using r5
  obtain ⟨f96,m96⟩ := store_at (s := s5) e act.frame (t := s6) (w := arenaWord a.b.q) w96
    (by rw [← v304,← data96];rfl)
  have b96 := h.setup.add (i := 96) g (by decide)
    (by simp [sizeSlots,lengthSlots] <;> decide) m96
  have l96 := h.pair.store (i := 96) g (by decide) m96
  exact ⟨s6,step4.append (step5),
    ⟨f96,p6,b96.original,act.sp,act.arena,act.stream,act.request,act.packet,
      act.output,act.report,act.live,act.direction,act.ambient⟩,
    b96,l96⟩

private theorem prepare309 (e : Loaded l a)
    (h : StagedArgs a fit s 309 (stagedReader a.b.q fit)) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+309,3,[]⟩,
      ⟨a.b.entry+312,3,[]⟩,
      ⟨a.b.entry+315,5,[]⟩,
      ⟨a.b.entry+320,5,[]⟩,
      ⟨a.b.entry+325,3,[]⟩] s t ∧
      BeforeReader a fit t := by
  have g := e.geometry
  have act := h.active
  have ptr (d : Nat) : s.regs.rsp+BitVec.ofNat 64 d = localPtr os.profile a.b d := by
    rw [act.sp];exact localCell d
  have p6 : s.rip = a.b.entry+309 := act.pc
  let s7 := inst309 s
  have r6 := at_inst309 (s := s) e act.frame act.live p6
  have p7 : s7.rip = a.b.entry+312 := by
    change s.rip+3 = _
    rw [p6,BitVec.add_assoc];rfl
  have step6 : Path engine os.profile a.b [⟨a.b.entry+309,3,[]⟩] s s7 := by
    simpa [observe,p6] using r6
  let s8 := inst312 s7
  have r7 := at_inst312 (s := s7) e act.frame act.live p7
  have p8 : s8.rip = a.b.entry+315 := by
    change s7.rip+3 = _
    rw [p7,BitVec.add_assoc];rfl
  have step7 : Path engine os.profile a.b [⟨a.b.entry+312,3,[]⟩] s7 s8 := by
    simpa [observe,p7] using r7
  let s9 := inst315 s8
  have r8 := at_inst315 (s := s8) e act.frame act.live p8
  have p9 : s9.rip = a.b.entry+320 := by
    change s8.rip+5 = _
    rw [p8,BitVec.add_assoc];rfl
  have step8 : Path engine os.profile a.b [⟨a.b.entry+315,5,[]⟩] s8 s9 := by
    simpa [observe,p8] using r8
  let s10 := inst320 s9
  have r9 := at_inst320 (s := s9) e act.frame act.live p9
  have p10 : s10.rip = a.b.entry+325 := by
    change s9.rip+5 = _
    rw [p9,BitVec.add_assoc];rfl
  have step9 : Path engine os.profile a.b [⟨a.b.entry+320,5,[]⟩] s9 s10 := by
    simpa [observe,p9] using r9
  let s11 := inst325 s10
  have r10 := at_inst325 (s := s10) e act.frame act.live p10
  have p11 : s11.rip = a.b.entry+328 := by
    change s10.rip+3 = _
    rw [p10,BitVec.add_assoc];rfl
  have step10 : Path engine os.profile a.b [⟨a.b.entry+325,3,[]⟩] s10 s11 := by
    simpa [observe,p10] using r10
  exact ⟨s11,step6.append (step7.append (step8.append (step9.append (step10)))),
    ⟨act.frame,p11,act.bank,act.sp,act.arena,act.stream,act.request,act.packet,
      act.output,act.report,act.live,act.direction,act.ambient⟩,
    h.setup,h.pair,act.stream,act.arena,ptr 80,ptr 96,act.output⟩

theorem readerArgs (e : Loaded l a) (h : SizedFrame a fit s) :
    ∃ t, Path engine os.profile a.b (readerArgsLog os.profile a.b) s t ∧ BeforeReader a fit t := by
  obtain ⟨u,r1,h1⟩ := prepare282 e h
  obtain ⟨v,r2,h2⟩ := prepare291 e h1
  obtain ⟨w,r3,h3⟩ := prepare301 e h2
  obtain ⟨t,r4,h4⟩ := prepare309 e h3
  exact ⟨t,r1.append (r2.append (r3.append r4)),h4⟩

end Quic.StreamFrame.X86_64
