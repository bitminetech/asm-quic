import Proofs.QuicFrameNewCidARM64Bounds

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.Vget (relativeAddress)

abbrev octet (a : Invocation os) (i : Nat) :=
  cpuRead (original a) (relativeAddress a.b.packet i)

abbrev widthAt (a : Invocation os) (i : Nat) :=
  V3.span (cpuRead (original a)) a.b.packet i

theorem octet_scope (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop) :
    inside a.b.source (relativeAddress a.b.packet i) 1 := by
  have cap : a.input.q.stop ≤ a.b.capacity := Nat.le_refl _
  exact Quic.HeapAlloc.Registered.inside_offset (d := i) (w := 1) e.geometry.source
    (by change i + 1 ≤ a.b.capacity; omega) (by decide)

theorem Framed.packet (e : Loaded load a) (f : Framed a s) (v : Address)
    (scope : inside a.b.source v 1) : s.mem.canRead v 1 = true :=
  MemoryFrame.readable f _ _ (e.payload v 1 scope)

theorem read_octet (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop)
    (c : Epilogue a (original a) s) :
    let v := relativeAddress a.b.packet i
    s.mem.read8 v = octet a i := by
  let v := relativeAddress a.b.packet i
  have hit : a.b.source.Contains v := submem (octet_scope e hi)
    (x := v) (by change v.toNat ≤ v.toNat ∧ v.toNat < v.toNat + 1; omega)
  have val := c.view.packet v hit
  change s.mem.read8 v = cpuRead (original a) v
  simpa [cpuRead,bytes,Quic.HeapFree.ARM64.bytes,v.isLt] using val

def leadReadLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 64, 4, [(.read, relativeAddress p.packet i, 1)]⟩]

theorem leadRead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop)
    (q : Reading a xs k i s) (p19 : At a s 64) :
    ∃ t, Runs a (leadReadLog (buffers a) i) s t ∧ Reading a xs k i t ∧
      reg t 3 = (octet a i).zeroExtend 64 ∧ At a t 68 := by
  have z := q
  have h := z.fixed
  have c := h.base
  have val := read_octet e hi c
  have permit : s.mem.canRead (reg s 0 + reg s 9) 1 = true := by
    rw [h.src,z.cursor]
    exact c.frame.packet e _ (octet_scope e hi)
  let u20 := op38696803 s
  have r19 := site16 e p19 permit
  have p20 : At a u20 68 := by
    refine ⟨?_,p19.live,p19.frame⟩
    change s.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have run := r19
  refine ⟨u20,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,?_,p20⟩
  · simpa only [observe,leadReadLog,h.src,z.cursor] using run
  · change (s.mem.read8 (reg s 0 + reg s 9)).setWidth 64 = _
    rw [h.src,z.cursor]
    exact congrArg (BitVec.setWidth 64) val

def tailReadLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 112, 4, [(.read, relativeAddress p.packet i, 1)]⟩]

theorem tailRead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {v : Address} {endAt : Nat} (hi : i < a.input.q.stop)
    (q : Accumulating a xs k i endAt v s) (p31 : At a s 112) :
    ∃ t, Runs a (tailReadLog (buffers a) i) s t ∧ Accumulating a xs k i endAt v t ∧
      reg t 3 = (octet a i).zeroExtend 64 ∧ At a t 116 := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  have val := read_octet e hi c
  have permit : s.mem.canRead (reg s 0 + reg s 9) 1 = true := by
    rw [h.src,z.cursor]
    exact c.frame.packet e _ (octet_scope e hi)
  let u32 := op38696803 s
  have r31 := site28 e p31 permit
  have p32 : At a u32 116 := by
    refine ⟨?_,p31.live,p31.frame⟩
    change s.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have run := r31
  refine ⟨u32,?_,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,q.partialValue.result⟩,q.bound⟩,?_,p32⟩
  · simpa only [observe,tailReadLog,h.src,z.cursor] using run
  · change (s.mem.read8 (reg s 0 + reg s 9)).setWidth 64 = _
    rw [h.src,z.cursor]
    exact congrArg (BitVec.setWidth 64) val


end Quic.FrameNewCid.ARM64
