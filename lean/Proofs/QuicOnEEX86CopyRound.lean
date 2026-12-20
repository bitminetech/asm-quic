import Proofs.QuicOnEEX86StageALPN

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
open Quic.TPWrite.Registered (ByteWrite)
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {i : Nat}

def roundLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry+433,2,[(.read,plus cur i,1),(.write,plus b.tls i,1)]⟩]

theorem roundScope (e : Loaded l a) (hi : i < 9)
    (read : inside a.b.input (plus cur i) 1) : Scoped os.profile a.b (roundLog a.b cur i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 433)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (plus cur i) 1 from .inr (.inl read))
    · exact (show writes os.profile a.b (plus a.b.tls i) 1 from .inr (.inr (g.tls_byte hi).1))
  exact .empty

theorem copyRound (e : Loaded l a) (c : Children Cpu)
    (h : CopyAt a s cur payload xs q mark i) (hi : i < 9) :
    ∃ t, Route engine os.profile a.b c ((roundLog a.b cur i).map Observation.step) s t ∧
      CopyAt a t cur payload xs q mark (i+1) := by
  have st := h.stage
  have f := st.loop.scan.exit
  have idx : i < payload.length := by rw [st.size];exact hi
  obtain ⟨read,byte⟩ := st.input.payloadByte idx
  have ok := e.geometry.tls_byte hi
  have nz := remainingPositive hi
  have source : s.mem.read s.regs.rsi = payload[i].toBitVec := by
    rw [h.src,← byte,
      show bytes s.mem (plus cur i).toNat = UInt8.ofBitVec (s.mem.read (plus cur i)) from
        Quic.StreamAdvance.X86_64.bytes_address _ _]
  let t := {s with
    regs := {s.regs with rcx := s.regs.rcx-1,rsi := s.regs.rsi+1,rdi := s.regs.rdi+1}
    mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)}
  have step : X86.step Quic.TPWrite.X86_64.moveByte s = t :=
    Quic.TPWrite.X86_64.repeatStep s f.live st.loop.scan.direction (by rw [h.left];exact nz)
  have path : Path engine os.profile a.b [observe s Quic.TPWrite.X86_64.moveByte] s t := by
    exact wrapperAt e.geometry (size os _) 433 _ (by decide) (Framed.text e f.frame).wrapper
      f.pc f.live (by decide +kernel) step (.nil _)
  have pc : s.rip = a.b.entry + 433 := f.pc
  have events : [observe s Quic.TPWrite.X86_64.moveByte] = roundLog a.b cur i := by
    simp [observe,Quic.TPWrite.X86_64.moveByte,roundLog,pc,h.src,h.dst,h.left]
    exact nz
  rw [events] at path
  obtain ⟨frame,store⟩ := storeOctet (s := s) (t := t) (x := payload[i])
    f.frame (e.geometry.tls_write hi) (by rw [← h.dst,← source])
  obtain ⟨change,count⟩ := stepScratch e.geometry hi store st.count
  have loop := loopChange (t := t) (next := 433) e st.loop change frame f.live f.pc
    rfl rfl rfl rfl rfl rfl
  refine ⟨t,.block path (roundScope e hi read),⟨loop,st.input.preserved e.geometry change.kept,
    st.size,count,st.copied.next e.geometry st.size idx store⟩,?_,?_,?_⟩
  · change s.regs.rsi+1 = _
    rw [h.src,plus_next]
  · change s.regs.rdi+1 = _
    rw [h.dst,plus_next]
  · change s.regs.rcx-1 = _
    rw [h.left,countStep hi]

end Quic.OnEE.X86_64
