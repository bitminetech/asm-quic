import Proofs.QuicFrameStreamARM64Room

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.Vget (firstPayload appendByte)

private theorem firstMask (b : BitVec 8) : b.zeroExtend 64 &&& 63#64 = firstPayload b := by
  apply BitVec.eq_of_toNat_eq
  simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]


def leadLog (p : Buffers) : List Event :=
  [⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 4, []⟩]

theorem lead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Selected a xs k i s) (p26 : At a s 104) :
    ∃ t, Runs a (leadLog (buffers a)) s t ∧
      Accumulating a xs k (i+1) (i+widthAt a i) (firstPayload (octet a i)) t ∧ At a t 116 := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  let u27 := op8b040124 s
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine ⟨?_,p26.live,p26.frame⟩
    change s.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op92401466 u27
  have r27 := site27 e p27
  have p28 : At a u28 112 := by
    refine ⟨?_,p27.live,p27.frame⟩
    change u27.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  let u29 := op91000529 u28
  have r28 := site28 e p28
  have p29 : At a u29 116 := by
    refine ⟨?_,p28.live,p28.frame⟩
    change u28.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have run := r26.append (r27.append (r28))
  refine ⟨u29,run,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,?_⟩,?_⟩,?_⟩,p29⟩
  · change reg s 9 + 1 = _
    rw [z.cursor,BitVec.ofNat_add]; rfl
  · change reg s 3 &&& 63#64 = _
    rw [q.first,firstMask]
  · change reg s 9 + reg s 4 = _
    rw [z.cursor,q.width,BitVec.ofNat_add]

def appendLog (p : Buffers) : List Event :=
  [⟨p.entry + 128, 4, []⟩,
   ⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩]

theorem appendOctet (e : Loaded load a) {xs : List Address} {k v : Address} {i stop : Nat}
    (q : Accumulating a xs k i stop v s) (p32 : At a s 128)
    (byte : reg s 3 = (octet a i).zeroExtend 64) :
    ∃ t, Runs a (appendLog (buffers a)) s t ∧
      Accumulating a xs k (i+1) stop (appendByte v (octet a i)) t ∧ At a t 116 := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  let u33 := opaa062066 s
  have r32 := site32 e p32
  have p33 : At a u33 132 := by
    refine ⟨?_,p32.live,p32.frame⟩
    change s.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  let u34 := op91000529 u33
  have r33 := site33 e p33
  have p34 : At a u34 136 := by
    refine ⟨?_,p33.live,p33.frame⟩
    change u33.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have pre := r32.append (r33)
  have run := pre.append (site34 e p34)
  refine ⟨op17fffffb u34,?_,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,?_⟩,?_⟩,q.bound⟩,?_,c.live,c.frame⟩
  · simpa only [appendLog,observe,List.cons_append,List.nil_append] using run
  · change reg s 9 + 1 = _
    rw [z.cursor,BitVec.ofNat_add]; rfl
  · change reg s 3 ||| (reg s 6 <<< (8 : Nat)) = _
    rw [q.partialValue.result,byte,BitVec.or_comm]; rfl
  · change u34.pc + (-20) = _
    rw [p34.pc,BitVec.add_assoc]
    rfl

end Quic.FrameStream.ARM64
