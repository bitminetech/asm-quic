import Proofs.QuicOnClientHelloARM64MatchStageSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

namespace Sig

def prepareCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1680,4,[(.write,slot p b 0,8)]⟩,
   ⟨b.entry+1684,4,[]⟩,
   ⟨b.entry+1688,4,[]⟩,
   ⟨b.entry+1692,4,[]⟩,
   ⟨b.entry+1696,4,[]⟩,
   ⟨b.entry+1700,4,[]⟩,
   ⟨b.entry+1704,4,[]⟩]

theorem prepareCopyScope (e : Loaded l a) : Scoped os.profile a.b (prepareCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1680)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 1684)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1688)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1692)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1696)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1700)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1704)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareCopy (e : Loaded l a) (c : Children Arm64.State)
    (h : SizedAt a s 1680 cur payload xs q mark) (len : payload.length ≤ 4080) :
    ∃ t, Route engine os.profile a.b c ((prepareCopyLog os.profile a.b).map Observation.step) s t ∧
      CopyAt .signature a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have length := h.count
  have p0 : s.pc = a.b.entry + 1680 := f.pc
  have addr : s.sp = slot os.profile a.b 0 := by
    rw [f.sp];cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have ok := e.geometry.slotWord (i := 0) (by omega)
  let u1 := inst1680 s
  have r0 := at_inst1680 (s := s) e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (Framed.write e f.frame _ _ (by rw [addr];exact ok))
  have p1 : u1.pc = a.b.entry + 1684 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e f.frame (t := u1) (w := BitVec.ofNat 64 payload.length) ok
    (by rw [← addr,← length];rfl)
  obtain ⟨change,count⟩ := stageLength e.geometry store
  let u3 := inst1684 u1
  have r2 := at_inst1684 (s := u1) e fr f.live p1
  have p3 : u3.pc = a.b.entry + 1688 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u4 := inst1688 u3
  have r3 := at_inst1688 (s := u3) e fr f.live p3 rfl
  have p4 : u4.pc = a.b.entry + 1692 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst1692 u4
  have r4 := at_inst1692 (s := u4) e fr f.live p4 rfl
  have p5 : u5.pc = a.b.entry + 1696 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst1696 u5
  have r5 := at_inst1696 (s := u5) e fr f.live p5 rfl
  have p6 : u6.pc = a.b.entry + 1700 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst1700 u6
  have r6 := at_inst1700 (s := u6) e fr f.live p6
  have p7 : u7.pc = a.b.entry + 1704 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst1704 u7
  have r7 := at_inst1704 (s := u7) e fr f.live p7
  have p8 : u8.pc = a.b.entry + 1708 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (prepareCopyLog os.profile a.b) s u8 := by
    unfold prepareCopyLog
    rw [← addr]
    exact r0.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))
  have done := loopChange (t := u8) (next := 1708) e h.loop change fr f.live p8
    rfl rfl (by
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have dest : reg u8 11 = a.b.stage := congrArg (fun v => v+8024) g.work
  refine ⟨_,.block path (prepareCopyScope e),⟨done,h.input.preserved e.geometry change.kept,
    len,count,?_⟩,?_,?_,length,dest⟩
  · intro i hi;omega
  · rw [plus_zero];exact h.start
  · rw [plus_zero];exact dest

end Sig

namespace Alpn

def prepareCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1772,4,[(.write,slot p b 0,8)]⟩,
   ⟨b.entry+1776,4,[]⟩,
   ⟨b.entry+1780,4,[]⟩,
   ⟨b.entry+1784,4,[]⟩,
   ⟨b.entry+1788,4,[]⟩,
   ⟨b.entry+1792,4,[]⟩,
   ⟨b.entry+1796,4,[]⟩]

theorem prepareCopyScope (e : Loaded l a) : Scoped os.profile a.b (prepareCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1772)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 1776)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1780)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1784)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1788)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1792)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1796)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareCopy (e : Loaded l a) (c : Children Arm64.State)
    (h : SizedAt a s 1772 cur payload xs q mark) (len : payload.length ≤ 4080) :
    ∃ t, Route engine os.profile a.b c ((prepareCopyLog os.profile a.b).map Observation.step) s t ∧
      CopyAt .alpn a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have length := h.count
  have p0 : s.pc = a.b.entry + 1772 := f.pc
  have addr : s.sp = slot os.profile a.b 0 := by
    rw [f.sp];cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have ok := e.geometry.slotWord (i := 0) (by omega)
  let u1 := inst1772 s
  have r0 := at_inst1772 (s := s) e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (Framed.write e f.frame _ _ (by rw [addr];exact ok))
  have p1 : u1.pc = a.b.entry + 1776 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e f.frame (t := u1) (w := BitVec.ofNat 64 payload.length) ok
    (by rw [← addr,← length];rfl)
  obtain ⟨change,count⟩ := stageLength e.geometry store
  let u3 := inst1776 u1
  have r2 := at_inst1776 (s := u1) e fr f.live p1
  have p3 : u3.pc = a.b.entry + 1780 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u4 := inst1780 u3
  have r3 := at_inst1780 (s := u3) e fr f.live p3 rfl
  have p4 : u4.pc = a.b.entry + 1784 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst1784 u4
  have r4 := at_inst1784 (s := u4) e fr f.live p4 rfl
  have p5 : u5.pc = a.b.entry + 1788 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst1788 u5
  have r5 := at_inst1788 (s := u5) e fr f.live p5 rfl
  have p6 : u6.pc = a.b.entry + 1792 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst1792 u6
  have r6 := at_inst1792 (s := u6) e fr f.live p6
  have p7 : u7.pc = a.b.entry + 1796 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst1796 u7
  have r7 := at_inst1796 (s := u7) e fr f.live p7
  have p8 : u8.pc = a.b.entry + 1800 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (prepareCopyLog os.profile a.b) s u8 := by
    unfold prepareCopyLog
    rw [← addr]
    exact r0.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))
  have done := loopChange (t := u8) (next := 1800) e h.loop change fr f.live p8
    rfl rfl (by
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have dest : reg u8 11 = a.b.stage := congrArg (fun v => v+8024) g.work
  refine ⟨_,.block path (prepareCopyScope e),⟨done,h.input.preserved e.geometry change.kept,
    len,count,?_⟩,?_,?_,length,dest⟩
  · intro i hi;omega
  · rw [plus_zero];exact h.start
  · rw [plus_zero];exact dest

end Alpn

end Quic.OnClientHello.ARM64
