import Proofs.QuicFrameStreamRISCV64Bounds

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Vget (relativeAddress)

abbrev octet (a : Invocation) (i : Nat) :=
  cpuRead (original a) (relativeAddress a.b.packet i)

abbrev widthAt (a : Invocation) (i : Nat) :=
  V3.span (cpuRead (original a)) a.b.packet i

theorem octet_scope (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop) :
    inside a.b.source (relativeAddress a.b.packet i) 1 := by
  have cap := a.input.extent
  exact Quic.HeapAlloc.Registered.inside_offset (d := i) (w := 1) e.geometry.source
    (by change i + 1 ≤ a.b.capacity; omega) (by decide)

theorem read_octet (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop)
    (c : Epilogue a (original a) s) :
    let v := relativeAddress a.b.packet i
    mappedBytes (mapping a s) v 1 = octet a i := by
  let v := relativeAddress a.b.packet i
  have hit : a.b.source.Contains v := submem (octet_scope e hi)
    (x := v) (by change v.toNat ≤ v.toNat ∧ v.toNat < v.toNat + 1; omega)
  have val := c.view.packet v hit
  change mappedBytes (mapping a s) v 1 = cpuRead (original a) v
  simpa [cpuRead,bytes,mappedBytesView,v.isLt] using val

def leadReadLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 68, 4, [(.read, relativeAddress p.packet i, 1)]⟩]

theorem leadRead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop)
    (q : Reading a xs k i s) (p26 : At (a := a) load s 64) :
    ∃ t, Runs a (leadReadLog (buffers a) i) s t ∧ Reading a xs k i t ∧
      HasWord t 13 ((octet a i).zeroExtend 64) ∧ At (a := a) load t 72 := by
  have z := q
  have h := z.fixed
  have c := h.base
  have val := read_octet e hi c
  obtain ⟨r26,p27⟩ := one_add e p26 (by decide) (lhs := 10) (rhs := 5) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.src z.cursor rfl
  let ptr := relativeAddress a.b.packet i
  let u := regStep load.actualEntry 64 s 17 ptr
  change At (a := a) load u 68 at p27
  have base : HasWord u 17 ptr := word_set (validReg _ (by decide)) _
  have showPtr : reg u .x17 = ptr := by
    have g : u.regs.get? .x17 = some ptr := base
    simp [reg,g]
  have scope : canRead a.b ptr 1 := ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (.inr (octet_scope e hi))))⟩
  obtain ⟨r27,p28⟩ := one_load1 e p27 (by decide) (src := 17) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 0 rfl ptr (BitVec.add_zero _) scope (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have byteVal : mappedBytes (mapping a u) ptr 1 = octet a i := val
  rw [byteVal] at r27 p28
  have run := r26.append r27
  refine ⟨_,?_,⟨⟨⟨c.frame.mem p28.frame rfl,c.view,c.spill,((c.sp).regKeep (by decide)).regKeep (by decide)⟩,
    h.words,
    ((h.state).regKeep (by decide)).regKeep (by decide),
    ((h.packet).regKeep (by decide)).regKeep (by decide),
    ((h.output).regKeep (by decide)).regKeep (by decide),
    ((h.kind).regKeep (by decide)).regKeep (by decide),
    ((h.stop).regKeep (by decide)).regKeep (by decide),
    ((h.src).regKeep (by decide)).regKeep (by decide),
    ((h.ptr).regKeep (by decide)).regKeep (by decide),
    ((h.mask).regKeep (by decide)).regKeep (by decide),
    h.init.write.write⟩,((z.cursor).regKeep (by decide)).regKeep (by decide)⟩,word_set (validReg _ (by decide)) _,p28⟩
  simpa only [observe,leadReadLog,e.entry,e.width,showPtr,List.cons_append,List.nil_append] using run

def tailReadLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 102, 4, []⟩,
   ⟨p.entry + 106, 4, [(.read, relativeAddress p.packet i, 1)]⟩]

theorem tailRead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {v : Address} {endAt : Nat} (hi : i < a.input.q.stop)
    (q : Accumulating a xs k i endAt v s) (p37 : At (a := a) load s 102) :
    ∃ t, Runs a (tailReadLog (buffers a) i) s t ∧ Accumulating a xs k i endAt v t ∧
      HasWord t 17 ((octet a i).zeroExtend 64) ∧ At (a := a) load t 110 := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  have val := read_octet e hi c
  obtain ⟨r37,p38⟩ := one_add e p37 (by decide) (lhs := 10) (rhs := 5) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.src z.cursor rfl
  let ptr := relativeAddress a.b.packet i
  let u := regStep load.actualEntry 102 s 17 ptr
  change At (a := a) load u 106 at p38
  have base : HasWord u 17 ptr := word_set (validReg _ (by decide)) _
  have showPtr : reg u .x17 = ptr := by
    have g : u.regs.get? .x17 = some ptr := base
    simp [reg,g]
  have scope : canRead a.b ptr 1 := ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (.inr (octet_scope e hi))))⟩
  obtain ⟨r38,p39⟩ := one_load1 e p38 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 0 rfl ptr (BitVec.add_zero _) scope (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have byteVal : mappedBytes (mapping a u) ptr 1 = octet a i := val
  rw [byteVal] at r38 p39
  have run := r37.append r38
  refine ⟨_,?_,⟨⟨⟨⟨⟨c.frame.mem p39.frame rfl,c.view,c.spill,((c.sp).regKeep (by decide)).regKeep (by decide)⟩,
    h.words,
    ((h.state).regKeep (by decide)).regKeep (by decide),
    ((h.packet).regKeep (by decide)).regKeep (by decide),
    ((h.output).regKeep (by decide)).regKeep (by decide),
    ((h.kind).regKeep (by decide)).regKeep (by decide),
    ((h.stop).regKeep (by decide)).regKeep (by decide),
    ((h.src).regKeep (by decide)).regKeep (by decide),
    ((h.ptr).regKeep (by decide)).regKeep (by decide),
    ((h.mask).regKeep (by decide)).regKeep (by decide),
    h.init.write.write⟩,((z.cursor).regKeep (by decide)).regKeep (by decide)⟩,((q.partialValue.result).regKeep (by decide)).regKeep (by decide)⟩,((q.bound).regKeep (by decide)).regKeep (by decide)⟩,word_set (validReg _ (by decide)) _,p39⟩
  simpa only [observe,tailReadLog,e.entry,e.width,showPtr,List.cons_append,List.nil_append] using run


end Quic.FrameStream.RISCV64
