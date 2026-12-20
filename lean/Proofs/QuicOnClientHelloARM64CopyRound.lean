import Proofs.QuicOnClientHelloARM64CopyByte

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
open Quic.TPWrite.Registered (ByteWrite)
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {i : Nat}

namespace Sig

def roundLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry+1708,4,[]⟩,
   ⟨b.entry+1712,4,[(.read,plus cur i,1)]⟩,
   ⟨b.entry+1716,4,[(.write,plus b.stage i,1)]⟩,
   ⟨b.entry+1720,4,[]⟩,
   ⟨b.entry+1724,4,[]⟩]

theorem roundScope (e : Loaded l a) (hi : i < 4080)
    (read : inside a.b.input (plus cur i) 1) : Scoped os.profile a.b (roundLog a.b cur i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1708)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1712)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,plus cur i,1)) (show reads os.profile a.b (plus cur i) 1 from .inr (.inl read)))) ?_
  refine Scoped.cons (g.observed (d := 1716)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,plus a.b.stage i,1))
      (show writes os.profile a.b (plus a.b.stage i) 1 from .inr (.inr (.inl (g.stage_byte hi).1))))) ?_
  refine Scoped.cons (g.observed (d := 1720)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1724)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem copyRound (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt .signature a s cur payload xs q mark i) (hi : i < payload.length) :
    ∃ t, Route engine os.profile a.b c ((roundLog a.b cur i).map Observation.step) s t ∧
      CopyAt .signature a t cur payload xs q mark (i+1) := by
  have st := h.stage
  have small := Nat.lt_of_lt_of_le hi st.size
  have f := st.loop.scan.exit
  have idx : i < payload.length := hi
  obtain ⟨read,byte⟩ := st.input.payloadByte idx
  have ok := e.geometry.stage_byte small
  have nz := remainingPositive st.size hi
  have p0 : s.pc = a.b.entry+1708 := f.pc
  have r0 := at_inst1708 e f.frame f.live p0
  have nonzero : reg s 9 ≠ 0 := by rw [h.left];exact nz
  rw [inst1708,if_neg nonzero] at r0
  let u := {s with pc := s.pc+4}
  have p1 : u.pc = a.b.entry+1712 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have src : reg u 0 = plus cur i := h.src
  have r1 := at_inst1712 (s := u) e f.frame f.live p1
    (by rw [src];exact Framed.read e f.frame _ _ (.inr (.inl read)))
  let v := inst1712 u
  have p2 : v.pc = a.b.entry+1716 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have dst : reg v 11 = plus a.b.stage i := h.dst
  have r2 := at_inst1716 (s := v) e f.frame f.live p2
    (by rw [dst];exact Framed.write e f.frame _ _ (.inr (.inr (.inl ok.1))))
  let w := inst1716 v
  have data : (reg v 12).setWidth 8 = payload[i].toBitVec := by
    change ((s.mem.read8 (reg u 0)).setWidth 64).setWidth 8 = _
    rw [src,← byte,
      show bytes s.mem (plus cur i).toNat = UInt8.ofBitVec (s.mem.read8 (plus cur i)) from
        Quic.StreamAdvance.ARM64.bytes_address _ _]
    simp
  obtain ⟨frame,store⟩ := storeOctet (s := s) (t := w) (x := payload[i])
    f.frame (e.geometry.stage_write small) (by rw [← dst,← data];rfl)
  have p3 : w.pc = a.b.entry+1720 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1720 (s := w) e frame f.live p3
  let y := inst1720 w
  have p4 : y.pc = a.b.entry+1724 := by
    change w.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst1724 (s := y) e frame f.live p4
  let t := inst1724 y
  have p5 : t.pc = a.b.entry+1708 := by
    change y.pc+(-16) = _
    rw [p4,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (roundLog a.b cur i) s t := by
    unfold roundLog
    rw [← src,← dst]
    exact r0.append (r1.append (r2.append (r3.append r4)))
  obtain ⟨change,count⟩ := stepScratch e.geometry small store st.count
  have loop := loopChange (t := t) (next := 1708) e st.loop change frame f.live p5 rfl rfl (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine ⟨t,.block path (roundScope e small read),⟨loop,st.input.preserved e.geometry change.kept,
    st.size,count,st.copied.next e.geometry st.size idx store⟩,?_,?_,?_,h.base⟩
  · change reg s 0+1 = _
    rw [h.src,plus_next]
  · change reg s 11+1 = _
    rw [h.dst,plus_next]
  · change reg s 9-1 = _
    rw [h.left,countStep hi]

end Sig

namespace Alpn

def roundLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry+1800,4,[]⟩,
   ⟨b.entry+1804,4,[(.read,plus cur i,1)]⟩,
   ⟨b.entry+1808,4,[(.write,plus b.stage i,1)]⟩,
   ⟨b.entry+1812,4,[]⟩,
   ⟨b.entry+1816,4,[]⟩]

theorem roundScope (e : Loaded l a) (hi : i < 4080)
    (read : inside a.b.input (plus cur i) 1) : Scoped os.profile a.b (roundLog a.b cur i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1800)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1804)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,plus cur i,1)) (show reads os.profile a.b (plus cur i) 1 from .inr (.inl read)))) ?_
  refine Scoped.cons (g.observed (d := 1808)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,plus a.b.stage i,1))
      (show writes os.profile a.b (plus a.b.stage i) 1 from .inr (.inr (.inl (g.stage_byte hi).1))))) ?_
  refine Scoped.cons (g.observed (d := 1812)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1816)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem copyRound (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt .alpn a s cur payload xs q mark i) (hi : i < payload.length) :
    ∃ t, Route engine os.profile a.b c ((roundLog a.b cur i).map Observation.step) s t ∧
      CopyAt .alpn a t cur payload xs q mark (i+1) := by
  have st := h.stage
  have small := Nat.lt_of_lt_of_le hi st.size
  have f := st.loop.scan.exit
  have idx : i < payload.length := hi
  obtain ⟨read,byte⟩ := st.input.payloadByte idx
  have ok := e.geometry.stage_byte small
  have nz := remainingPositive st.size hi
  have p0 : s.pc = a.b.entry+1800 := f.pc
  have r0 := at_inst1800 e f.frame f.live p0
  have nonzero : reg s 9 ≠ 0 := by rw [h.left];exact nz
  rw [inst1800,if_neg nonzero] at r0
  let u := {s with pc := s.pc+4}
  have p1 : u.pc = a.b.entry+1804 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have src : reg u 0 = plus cur i := h.src
  have r1 := at_inst1804 (s := u) e f.frame f.live p1
    (by rw [src];exact Framed.read e f.frame _ _ (.inr (.inl read)))
  let v := inst1804 u
  have p2 : v.pc = a.b.entry+1808 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have dst : reg v 11 = plus a.b.stage i := h.dst
  have r2 := at_inst1808 (s := v) e f.frame f.live p2
    (by rw [dst];exact Framed.write e f.frame _ _ (.inr (.inr (.inl ok.1))))
  let w := inst1808 v
  have data : (reg v 12).setWidth 8 = payload[i].toBitVec := by
    change ((s.mem.read8 (reg u 0)).setWidth 64).setWidth 8 = _
    rw [src,← byte,
      show bytes s.mem (plus cur i).toNat = UInt8.ofBitVec (s.mem.read8 (plus cur i)) from
        Quic.StreamAdvance.ARM64.bytes_address _ _]
    simp
  obtain ⟨frame,store⟩ := storeOctet (s := s) (t := w) (x := payload[i])
    f.frame (e.geometry.stage_write small) (by rw [← dst,← data];rfl)
  have p3 : w.pc = a.b.entry+1812 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1812 (s := w) e frame f.live p3
  let y := inst1812 w
  have p4 : y.pc = a.b.entry+1816 := by
    change w.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst1816 (s := y) e frame f.live p4
  let t := inst1816 y
  have p5 : t.pc = a.b.entry+1800 := by
    change y.pc+(-16) = _
    rw [p4,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (roundLog a.b cur i) s t := by
    unfold roundLog
    rw [← src,← dst]
    exact r0.append (r1.append (r2.append (r3.append r4)))
  obtain ⟨change,count⟩ := stepScratch e.geometry small store st.count
  have loop := loopChange (t := t) (next := 1800) e st.loop change frame f.live p5 rfl rfl (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine ⟨t,.block path (roundScope e small read),⟨loop,st.input.preserved e.geometry change.kept,
    st.size,count,st.copied.next e.geometry st.size idx store⟩,?_,?_,?_,h.base⟩
  · change reg s 0+1 = _
    rw [h.src,plus_next]
  · change reg s 11+1 = _
    rw [h.dst,plus_next]
  · change reg s 9-1 = _
    rw [h.left,countStep hi]

end Alpn

end Quic.OnClientHello.ARM64
