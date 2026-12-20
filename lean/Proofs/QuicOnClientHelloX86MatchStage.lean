import Proofs.QuicOnClientHelloX86MatchStageSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

namespace Sig

def prepareCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2139,5,[(.write,slot p b 0,8)]⟩,
   ⟨b.entry+2144,3,[]⟩,
   ⟨b.entry+2147,7,[]⟩]

theorem prepareCopyScope (e : Loaded l a) : Scoped os.profile a.b (prepareCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2139)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 2144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2147)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareCopy (e : Loaded l a) (c : Children Cpu)
    (h : SizedAt a s 2139 cur payload xs q mark) (len : payload.length ≤ 4080) :
    ∃ t, Route engine os.profile a.b c ((prepareCopyLog os.profile a.b).map Observation.step) s t ∧
      CopyAt .signature a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have length := h.count
  have p0 : s.rip = a.b.entry + 2139 := f.pc
  have addr : s.regs.rsp+32 = slot os.profile a.b 0 := by
    rw [f.sp];cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have ok := e.geometry.slotWord (i := 0) (by omega)
  let u1 := inst2139 s
  have r0 := at_inst2139 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 2144 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e f.frame (t := u1) (w := BitVec.ofNat 64 payload.length) ok
    (by rw [← addr,← length];rfl)
  obtain ⟨change,count⟩ := stageLength e.geometry store
  let u3 := inst2144 u1
  have r2 := at_inst2144 (s := u1) e fr f.live p1
  have p3 : u3.rip = a.b.entry + 2147 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u4 := inst2147 u3
  have r3 := at_inst2147 (s := u3) e fr f.live p3
  have p4 : u4.rip = a.b.entry + 2154 := by
    change u3.rip+7 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (prepareCopyLog os.profile a.b) s u4 := by
    unfold prepareCopyLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p3] using r0.append (r2.append (r3))
  have done := loopChange (t := u4) (next := 2154) e h.loop change fr f.live p4
    rfl rfl rfl rfl rfl rfl rfl rfl
  have dest : u4.regs.rdi = a.b.stage := congrArg (fun v => v+8024) g.work
  refine ⟨_,.block path (prepareCopyScope e),⟨done,h.input.preserved e.geometry change.kept,
    len,count,?_⟩,?_,?_,length⟩
  · intro i hi;omega
  · rw [plus_zero];exact h.start
  · rw [plus_zero];exact dest

end Sig

namespace Alpn

def prepareCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2221,5,[(.write,slot p b 0,8)]⟩,
   ⟨b.entry+2226,3,[]⟩,
   ⟨b.entry+2229,7,[]⟩]

theorem prepareCopyScope (e : Loaded l a) : Scoped os.profile a.b (prepareCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2221)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 2226)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2229)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareCopy (e : Loaded l a) (c : Children Cpu)
    (h : SizedAt a s 2221 cur payload xs q mark) (len : payload.length ≤ 4080) :
    ∃ t, Route engine os.profile a.b c ((prepareCopyLog os.profile a.b).map Observation.step) s t ∧
      CopyAt .alpn a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have length := h.count
  have p0 : s.rip = a.b.entry + 2221 := f.pc
  have addr : s.regs.rsp+32 = slot os.profile a.b 0 := by
    rw [f.sp];cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have ok := e.geometry.slotWord (i := 0) (by omega)
  let u1 := inst2221 s
  have r0 := at_inst2221 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 2226 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e f.frame (t := u1) (w := BitVec.ofNat 64 payload.length) ok
    (by rw [← addr,← length];rfl)
  obtain ⟨change,count⟩ := stageLength e.geometry store
  let u3 := inst2226 u1
  have r2 := at_inst2226 (s := u1) e fr f.live p1
  have p3 : u3.rip = a.b.entry + 2229 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u4 := inst2229 u3
  have r3 := at_inst2229 (s := u3) e fr f.live p3
  have p4 : u4.rip = a.b.entry + 2236 := by
    change u3.rip+7 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (prepareCopyLog os.profile a.b) s u4 := by
    unfold prepareCopyLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p3] using r0.append (r2.append (r3))
  have done := loopChange (t := u4) (next := 2236) e h.loop change fr f.live p4
    rfl rfl rfl rfl rfl rfl rfl rfl
  have dest : u4.regs.rdi = a.b.stage := congrArg (fun v => v+8024) g.work
  refine ⟨_,.block path (prepareCopyScope e),⟨done,h.input.preserved e.geometry change.kept,
    len,count,?_⟩,?_,?_,length⟩
  · intro i hi;omega
  · rw [plus_zero];exact h.start
  · rw [plus_zero];exact dest

end Alpn

end Quic.OnClientHello.X86_64
