import Proofs.QuicSegmentAddX86Choose
import Proofs.QuicSegmentAddX86Allocate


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


variable {m : Bytes} {g : Gap} {ns : List Nat}

theorem requestAddr (b : Buffers) : b.request os.profile = frameBase b + 32 := by
  cases os <;> rfl

theorem outputAddr (b : Buffers) : b.output os.profile = frameBase b + 40 := by
  rw [Buffers.output,requestAddr,BitVec.add_assoc];rfl

theorem lengthWord (lt : g.start < g.stop) :
    BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start = BitVec.ofNat 64 g.length := by
  have w := congrArg (BitVec.ofNat 64) (show g.stop = g.length + g.start by unfold Gap.length;omega)
  rw [BitVec.ofNat_add] at w
  rw [w,BitVec.add_sub_cancel]

theorem requestWord (lt : g.start < g.stop) :
    BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start + 24 = BitVec.ofNat 64 g.requested := by
  rw [lengthWord lt,Gap.requested,Nat.add_comm,BitVec.ofNat_add];rfl

structure Locals (a : Invocation os) (s : Cpu) (g : Gap) : Prop where
  successor : wordAt (bytes s.mem) (frameBase a.b + 16) = BitVec.ofNat 64 g.successor
  stop : wordAt (bytes s.mem) (frameBase a.b + 24) = BitVec.ofNat 64 g.stop

structure Packed (a : Invocation os) (s : Cpu) (m : Bytes) (g : Gap) : Prop where
  iter : Iteration a s 149 m g.start g.link
  locals : Locals a s g
  stage : Staged os.profile a.b (bytes s.mem) m g

theorem makeStage (e : Loaded load a) (c : Cursor a.x m g.start g.link ns)
    (p : Pending a.x ns g) (same : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (rq : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 g.requested) :
    Staged os.profile a.b (bytes s.mem) m g := by
  obtain ⟨v⟩ := e.input.valid
  have hi := v.limit
  have le := p.stop
  unfold StreamRead.streamLimit at hi
  exact ⟨by rw [e.input.extent];exact ⟨c.heap⟩,same,rq,by unfold Gap.requested Gap.length;omega⟩

theorem localPreserve (e : Loaded load a) {d j : Nat} (small : j + 8 ≤ d) (fit : d + 8 ≤ 56)
    {w : Address} (eq : t.mem = s.mem.writeSize .q (frameBase a.b + BitVec.ofNat 64 d) w) :
    wordAt (bytes t.mem) (frameBase a.b + BitVec.ofNat 64 j) =
      wordAt (bytes s.mem) (frameBase a.b + BitVec.ofNat 64 j) := by
  have valid : (Region.mk (frameBase a.b) 104).Valid := by
    rw [frame_eq _ os]
    have sz : Registered.frame os.profile = 104 := by cases os <;> rfl
    rw [← sz]
    exact e.geometry.frameValid
  have addr (k : Nat) (hk : k + 8 ≤ 104) :
      (frameBase a.b + BitVec.ofNat 64 k).toNat = (frameBase a.b).toNat+k :=
    HeapAlloc.Registered.offset_nat valid (d := k) (w := 8) hk (by decide)
  have room : (frameBase a.b + BitVec.ofNat 64 d).toNat + 8 ≤ 2^64 :=
    subvalid e.geometry.scratch (frameStore e d 8 (by omega) (by decide))
  rw [eq,store8_bytes _ _ _ room]
  apply wordPreserved
  right
  rw [addr d (by omega),addr j (by omega)];omega

end Quic.SegmentAdd.X86_64
