import Proofs.QuicOnEEX86CopyAt

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def stageALPNLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+415,5,[(.write,slot p b 0,8)]⟩,
   ⟨b.entry+420,3,[]⟩,
   ⟨b.entry+423,3,[]⟩,
   ⟨b.entry+426,7,[]⟩]

theorem stageALPNScope (e : Loaded l a) : Scoped os.profile a.b (stageALPNLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 415)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 423)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 426)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageALPN (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 415 cur payload xs q mark 16) (len : payload.length = 9) :
    ∃ t, Route engine os.profile a.b c ((stageALPNLog os.profile a.b).map Observation.step) s t ∧
      CopyAt a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have nine := h.size
  rw [len] at nine
  have p0 : s.rip = a.b.entry + 415 := f.pc
  have addr : s.regs.rsp+32 = slot os.profile a.b 0 := by
    rw [f.sp];cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have ok := e.geometry.slotWord (i := 0) (by omega)
  let u1 := inst415 s
  have r0 := at_inst415 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 420 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e f.frame (t := u1) (w := BitVec.ofNat 64 9) ok
    (by rw [← addr,← nine];rfl)
  obtain ⟨change,count⟩ := stageLength e.geometry store
  let u2 := inst420 u1
  have r1 := at_inst420 (s := u1) e fr f.live p1
  have p2 : u2.rip = a.b.entry + 423 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst423 u2
  have r2 := at_inst423 (s := u2) e fr f.live p2
  have p3 : u3.rip = a.b.entry + 426 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst426 u3
  have r3 := at_inst426 (s := u3) e fr f.live p3
  have p4 : u4.rip = a.b.entry + 433 := by
    change u3.rip+7 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (stageALPNLog os.profile a.b) s u4 := by
    unfold stageALPNLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p2,p3] using r0.append (r1.append (r2.append (r3)))
  have done := loopChange (t := u4) (next := 433) e h.loop change fr f.live p4
    rfl rfl rfl rfl rfl rfl
  have dest : u4.regs.rdi = a.b.tls := congrArg (fun v => v+8024) g.work
  refine ⟨_,.block path (stageALPNScope e),⟨done,h.input.preserved e.geometry change.kept,
    len,count,?_⟩,?_,?_,nine⟩
  · intro i hi;omega
  · rw [plus_zero];exact h.start
  · rw [plus_zero];exact dest

end Quic.OnEE.X86_64
