import Proofs.QuicOnEEARM64CopyAt

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def stageALPNLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+344,4,[(.write,slot p b 0,8)]⟩,
   ⟨b.entry+348,4,[]⟩,
   ⟨b.entry+352,4,[]⟩,
   ⟨b.entry+356,4,[]⟩,
   ⟨b.entry+360,4,[]⟩,
   ⟨b.entry+364,4,[]⟩,
   ⟨b.entry+368,4,[]⟩,
   ⟨b.entry+372,4,[]⟩]

theorem stageALPNScope (e : Loaded l a) : Scoped os.profile a.b (stageALPNLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageALPN (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 344 cur payload xs q mark 16) (len : payload.length = 9) :
    ∃ t, Route engine os.profile a.b c ((stageALPNLog os.profile a.b).map Observation.step) s t ∧
      CopyAt a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have nine := h.size
  rw [len] at nine
  have p0 : s.pc = a.b.entry + 344 := f.pc
  have addr : s.sp = slot os.profile a.b 0 := by
    rw [f.sp];cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have ok := e.geometry.slotWord (i := 0) (by omega)
  let u1 := inst344 s
  have r0 := at_inst344 (s := s) e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (Framed.write e f.frame _ _ (by rw [addr];exact ok))
  have p1 : u1.pc = a.b.entry + 348 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e f.frame (t := u1) (w := BitVec.ofNat 64 9) ok
    (by rw [← addr,← nine];rfl)
  obtain ⟨change,count⟩ := stageLength e.geometry store
  let u2 := inst348 u1
  have r1 := at_inst348 (s := u1) e fr f.live p1
  have p2 : u2.pc = a.b.entry + 352 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst352 u2
  have r2 := at_inst352 (s := u2) e fr f.live p2
  have p3 : u3.pc = a.b.entry + 356 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst356 u3
  have r3 := at_inst356 (s := u3) e fr f.live p3 rfl
  have p4 : u4.pc = a.b.entry + 360 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst360 u4
  have r4 := at_inst360 (s := u4) e fr f.live p4 rfl
  have p5 : u5.pc = a.b.entry + 364 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst364 u5
  have r5 := at_inst364 (s := u5) e fr f.live p5 rfl
  have p6 : u6.pc = a.b.entry + 368 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst368 u6
  have r6 := at_inst368 (s := u6) e fr f.live p6
  have p7 : u7.pc = a.b.entry + 372 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst372 u7
  have r7 := at_inst372 (s := u7) e fr f.live p7
  have p8 : u8.pc = a.b.entry + 376 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (stageALPNLog os.profile a.b) s u8 := by
    unfold stageALPNLog
    rw [← addr]
    exact r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
  have done := loopChange (t := u8) (next := 376) e h.loop change fr f.live p8
    rfl rfl (by
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have dest : reg u8 11 = a.b.tls := congrArg (fun v => v+8024) g.work
  refine ⟨_,.block path (stageALPNScope e),⟨done,h.input.preserved e.geometry change.kept,
    len,count,?_⟩,?_,?_,nine,dest⟩
  · intro i hi;omega
  · rw [plus_zero];exact h.start
  · rw [plus_zero];exact dest

end Quic.OnEE.ARM64
