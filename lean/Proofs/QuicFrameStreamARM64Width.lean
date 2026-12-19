import Proofs.QuicFrameStreamARM64Read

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


open Quic.Vget (tagWidth Word)

private theorem widthWord (b : BitVec 8) :
    (1#64 <<< ((((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat) % 64)) = BitVec.ofNat 64 (tagWidth b) := by
  have h := b.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : b.toNat / 2^6 < 64)]
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]


structure Selected (a : Invocation os) (xs : List Address) (k : Address) (i : Nat) (s : State) : Prop where
  reading : Reading a xs k i s
  first : reg s 3 = (octet a i).zeroExtend 64
  width : reg s 4 = BitVec.ofNat 64 (widthAt a i)
  available : reg s 5 = BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i

def widthLog (p : Buffers) : List Event :=
  [⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩]

theorem selectWidth (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Reading a xs k i s) (p20 : At a s 80)
    (first : reg s 3 = (octet a i).zeroExtend 64) :
    ∃ t, Runs a (widthLog (buffers a)) s t ∧ Selected a xs k i t ∧ At a t 96 := by
  have h := q.fixed
  have c := h.base
  let u21 := opd346fc66 s
  have r20 := site20 e p20
  have p21 : At a u21 84 := by
    refine ⟨?_,p20.live,p20.frame⟩
    change s.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := opd2800024 u21
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,p21.live,p21.frame⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := op9ac62084 u22
  have r22 := site22 e p22
  have p23 : At a u23 92 := by
    refine ⟨?_,p22.live,p22.frame⟩
    change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := opcb090025 u23
  have r23 := site23 e p23
  have p24 : At a u24 96 := by
    refine ⟨?_,p23.live,p23.frame⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have run := r20.append (r21.append (r22.append (r23)))
  refine ⟨u24,run,⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,q.cursor⟩,first,?_,?_⟩,p24⟩
  · change 1#64 <<< ((reg s 3 >>> (6 : Nat)).toNat % 64) = _
    rw [first]
    exact widthWord _
  · change reg s 1 - reg s 9 = _
    rw [h.stop,q.cursor]

end Quic.FrameStream.ARM64
