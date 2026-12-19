import Proofs.QuicFrameNewCidX86Bounds

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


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

private theorem byteMask (byte : BitVec 8) : byte.zeroExtend 64 &&& 0xff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt byte.isLt]

theorem read_single (m : Mem) (v : Address) :
    Value.trunc .b (m.readSize .b v) = (m.read v).zeroExtend 64 := by
  simp [Value.trunc,Mem.readSize,Mem.readN,Size.mask,Size.bytes,byteMask]

theorem read_octet (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop)
    (c : Epilogue a (original a) s) :
    let v := relativeAddress a.b.packet i
    s.mem.read v = octet a i := by
  let v := relativeAddress a.b.packet i
  have hit : a.b.source.Contains v := submem (octet_scope e hi)
    (x := v) (by change v.toNat ≤ v.toNat ∧ v.toNat < v.toNat + 1; omega)
  have val := c.view.packet v hit
  change s.mem.read v = cpuRead (original a) v
  simpa [cpuRead,bytes,Quic.HeapFree.X86_64.bytes,v.isLt] using val

def leadReadLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 58, 5, [(.read, relativeAddress p.packet i, 1)]⟩]

theorem leadRead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop)
    (q : Reading a xs k i s) (p21 : At a s 58) :
    ∃ t, Runs a (leadReadLog (buffers a) i) s t ∧ Reading a xs k i t ∧
      t.regs.rcx = (octet a i).zeroExtend 64 ∧ At a t 63 := by
  have z := q
  have h := z.fixed
  have c := h.base
  have val := read_octet e hi c
  let u22 := op420fb60c17 s
  have r21 := site17 e p21
  have p22 : At a u22 63 := by
    refine ⟨?_,p21.live,p21.frame⟩
    change s.rip + 5 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have run := r21
  simp only [observe,p21.pc,List.cons_append,List.nil_append] at run
  refine ⟨u22,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,?_,p22⟩
  · have pp : s.regs.rdi = a.b.packet := h.src
    have cc : s.regs.r10 = BitVec.ofNat 64 i := z.cursor
    simpa [leadReadLog,relativeAddress,Ea.addr,Ea.offset,Regs.get,Scale.toVal,pp,cc,Size.bytes] using run
  · change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.r10)) = _
    rw [read_single,h.src,z.cursor]
    exact congrArg (BitVec.setWidth 64) val

def tailReadLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 5, [(.read, relativeAddress p.packet i, 1)]⟩]

theorem tailRead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {v : Address} {endAt : Nat} (hi : i < a.input.q.stop)
    (q : Accumulating a xs k i endAt v s) (p35 : At a s 108) :
    ∃ t, Runs a (tailReadLog (buffers a) i) s t ∧ Accumulating a xs k i endAt (v <<< (8 : Nat)) t ∧
      t.regs.rcx = (octet a i).zeroExtend 64 ∧ At a t 117 := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  have val := read_octet e hi c
  let u36 := op49c1e108 s
  have r35 := site31 e p35
  have p36 : At a u36 112 := by
    refine ⟨?_,p35.live,p35.frame⟩
    change s.rip + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  let u37 := op420fb60c17 u36
  have r36 := site32 e p36
  have p37 : At a u37 117 := by
    refine ⟨?_,p36.live,p36.frame⟩
    change u36.rip + 5 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  have run := r35.append (r36)
  simp only [observe,p35.pc,p36.pc,List.cons_append,List.nil_append] at run
  refine ⟨u37,?_,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,(by change s.regs.r9 <<< (8 : Nat) = _; rw [q.partialValue.result])⟩,q.bound⟩,?_,p37⟩
  · have pp : u36.regs.rdi = a.b.packet := h.src
    have cc : u36.regs.r10 = BitVec.ofNat 64 i := z.cursor
    simpa [tailReadLog,relativeAddress,Ea.addr,Ea.offset,Regs.get,Scale.toVal,pp,cc,Size.bytes] using run
  · change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.r10)) = _
    rw [read_single,h.src,z.cursor]
    exact congrArg (BitVec.setWidth 64) val


end Quic.FrameNewCid.X86_64
