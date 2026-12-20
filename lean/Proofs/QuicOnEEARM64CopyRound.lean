import Proofs.QuicOnEEARM64StageALPN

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
open Quic.TPWrite.Registered (ByteWrite)
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {i : Nat}

def roundLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry+376,4,[]⟩,
   ⟨b.entry+380,4,[(.read,plus cur i,1)]⟩,
   ⟨b.entry+384,4,[(.write,plus b.tls i,1)]⟩,
   ⟨b.entry+388,4,[]⟩,
   ⟨b.entry+392,4,[]⟩]

theorem roundScope (e : Loaded l a) (hi : i < 9)
    (read : inside a.b.input (plus cur i) 1) : Scoped os.profile a.b (roundLog a.b cur i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,plus cur i,1)) (show reads os.profile a.b (plus cur i) 1 from .inr (.inl read)))) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,plus a.b.tls i,1))
      (show writes os.profile a.b (plus a.b.tls i) 1 from .inr (.inr (g.tls_byte hi).1)))) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem copyRound (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt a s cur payload xs q mark i) (hi : i < 9) :
    ∃ t, Route engine os.profile a.b c ((roundLog a.b cur i).map Observation.step) s t ∧
      CopyAt a t cur payload xs q mark (i+1) := by
  have st := h.stage
  have f := st.loop.scan.exit
  have idx : i < payload.length := by rw [st.size];exact hi
  obtain ⟨read,byte⟩ := st.input.payloadByte idx
  have ok := e.geometry.tls_byte hi
  have nz := remainingPositive hi
  have p0 : s.pc = a.b.entry+376 := f.pc
  have r0 := at_inst376 e f.frame f.live p0
  have nonzero : reg s 9 ≠ 0 := by rw [h.left];exact nz
  rw [inst376,if_neg nonzero] at r0
  let u := {s with pc := s.pc+4}
  have p1 : u.pc = a.b.entry+380 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have src : reg u 0 = plus cur i := h.src
  have r1 := at_inst380 (s := u) e f.frame f.live p1
    (by rw [src];exact Framed.read e f.frame _ _ (.inr (.inl read)))
  let v := inst380 u
  have p2 : v.pc = a.b.entry+384 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have dst : reg v 11 = plus a.b.tls i := h.dst
  have r2 := at_inst384 (s := v) e f.frame f.live p2
    (by rw [dst];exact Framed.write e f.frame _ _ (.inr (.inr ok.1)))
  let w := inst384 v
  have data : (reg v 12).setWidth 8 = payload[i].toBitVec := by
    change ((s.mem.read8 (reg u 0)).setWidth 64).setWidth 8 = _
    rw [src,← byte,
      show bytes s.mem (plus cur i).toNat = UInt8.ofBitVec (s.mem.read8 (plus cur i)) from
        Quic.StreamAdvance.ARM64.bytes_address _ _]
    simp
  obtain ⟨frame,store⟩ := storeOctet (s := s) (t := w) (x := payload[i])
    f.frame (e.geometry.tls_write hi) (by rw [← dst,← data];rfl)
  have p3 : w.pc = a.b.entry+388 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst388 (s := w) e frame f.live p3
  let y := inst388 w
  have p4 : y.pc = a.b.entry+392 := by
    change w.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst392 (s := y) e frame f.live p4
  let t := inst392 y
  have p5 : t.pc = a.b.entry+376 := by
    change y.pc+(-16) = _
    rw [p4,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (roundLog a.b cur i) s t := by
    unfold roundLog
    rw [← src,← dst]
    exact r0.append (r1.append (r2.append (r3.append r4)))
  obtain ⟨change,count⟩ := stepScratch e.geometry hi store st.count
  have loop := loopChange (t := t) (next := 376) e st.loop change frame f.live p5 rfl rfl (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine ⟨t,.block path (roundScope e hi read),⟨loop,st.input.preserved e.geometry change.kept,
    st.size,count,st.copied.next e.geometry st.size idx store⟩,?_,?_,?_,h.base⟩
  · change reg s 0+1 = _
    rw [h.src,plus_next]
  · change reg s 11+1 = _
    rw [h.dst,plus_next]
  · change reg s 9-1 = _
    rw [h.left,countStep hi]

end Quic.OnEE.ARM64
