import Proofs.QuicAckFrameServed
import Proofs.QuicAckFrameRISCV64Journal

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}

open EthLib.Networking.Quic (Varint.encodeList)

open Quic.StreamFree.Registered (wordWritten)
open Quic.StreamDropRx (readLE_agree)

structure Back (a : Invocation) (k : Fin 6) (v : Varint) (s t : RAMMachine) : Prop where
  framed : CallFrame a t
  result : Served .linuxRV a.b (bytes a s) (bytes a t) v
  pc : t.regs.get? .PC = some (continuation (a.calls k))
  zero : t.regs.get? .x10 = some 0
  kept : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 →
    r ≠ .x15 → t.regs.get? r = s.regs.get? r

def widthAddr (a : Invocation) := a.physical (a.b.out .linuxRV)

structure Writes (a : Invocation) (s t : RAMMachine) (bs : List UInt8) : Prop where
  size : ∀ i < 8, t.mem[(widthAddr a + BitVec.ofNat 64 i).toNat]? =
    some ((BitVec.ofNat 64 bs.length >>> (8 * i)).setWidth 8)
  wire : ∀ i (h : i < bs.length), t.mem[(Vput.wireAddress (widthAddr a) i).toNat]? =
    some bs[i].toBitVec
  kept : ∀ i, (∀ j < 8 + bs.length, i ≠ (widthAddr a + BitVec.ofNat 64 j).toNat) →
    t.mem[i]? = s.mem[i]?

variable {bs : List UInt8}

theorem Writes.retains (h : Writes a s t bs) : RetainsRAM s t := by
  intro i hi
  by_cases hit : ∃ j < 8 + bs.length, i = (widthAddr a + BitVec.ofNat 64 j).toNat
  · obtain ⟨j,hj,rfl⟩ := hit
    by_cases first : j < 8
    · rw [h.size j first];rfl
    · have eq : widthAddr a + BitVec.ofNat 64 j = Vput.wireAddress (widthAddr a) (j-8) := by
        rw [Vput.wireAddress,Nat.add_sub_of_le (by omega : 8 ≤ j)]
      rw [eq,h.wire _ (by omega)]
      rfl
  · rw [h.kept i (fun j hj eq => hit ⟨j,hj,eq⟩)]
    exact hi

theorem Writes.ram (h : Writes a s t bs) (e : Loaded l a) (z : Environment a) (le : bs.length ≤ 8)
    (i : Nat) (hi : a.footprint i) : s.mem[i]? = t.mem[i]? := by
  symm
  apply h.kept
  intro j hj eq
  have hit := e.writesApart (a.b.out .linuxRV) 8
    ⟨by decide,e.geometry.outCell.aligned,.inr (.inr e.geometry.outCell.write)⟩
  by_cases first : j < 8
  · apply hit j first
    rw [Buffers.out,z.contiguous j (by omega)]
    exact eq ▸ hi
  · have w := e.writesApart (a.b.wire .linuxRV) 8
      ⟨by decide,e.geometry.wireCell.aligned,.inr (.inr e.geometry.wireCell.write)⟩
    apply w (j-8) (by omega)
    have addr : a.b.wire .linuxRV + BitVec.ofNat 64 (j-8) =
        a.b.out .linuxRV + BitVec.ofNat 64 j := by
      rw [Buffers.wire,Buffers.out]
      rw [BitVec.add_assoc,BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 24 + _) = _ + (BitVec.ofNat 64 16 + _)
      rw [← BitVec.ofNat_add,← BitVec.ofNat_add,show 24 + (j-8) = 16 + j by omega]
    rw [addr,Buffers.out,z.contiguous j (by omega)]
    exact eq ▸ hi


open Quic.StreamFree.Registered (subinside)

theorem rvByte (a : Invocation) (s : RAMMachine) (x : Address) :
    bytes a s x.toNat = UInt8.ofBitVec (mappedRead a.physical s x) := by
  simp [bytes,mappedBytesView,x.isLt]

theorem Writes.outside (h : Writes a s t bs) (e : Loaded l a) (z : Environment a) (le : bs.length ≤ 8)
    (x : Address) (no : ¬ (Region.mk (a.b.out .linuxRV) 16).Contains x) :
    bytes a t x.toNat = bytes a s x.toNat := by
  rw [rvByte,rvByte]
  unfold mappedRead
  rw [h.kept]
  intro i hi eq
  have pos : i < 16 := by omega
  let ptr := a.b.out .linuxRV + BitVec.ofNat 64 i
  have ok : canWrite a.b ptr 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (subinside e.geometry.outArea
      (inside_offset e.geometry.outValid (d := i) (w := 1) pos (by decide))))⟩
  have alias : a.physical x = a.physical ptr := by
    unfold ptr Buffers.out
    rw [z.contiguous i pos]
    exact BitVec.eq_of_toNat_eq eq
  have addr := e.writeInjective ptr x 1 ok 0 (by decide) (by simpa using alias.symm)
  simp at addr
  exact e.geometry.outAddress x no le i hi addr.symm

theorem Writes.served (h : Writes a s t (Varint.encodeList v)) (e : Loaded l a) (z : Environment a) :
    Served .linuxRV a.b (bytes a s) (bytes a t) v := by
  have g := e.geometry
  refine ⟨h.outside e z (length_le v),?_,?_⟩
  · let n := BitVec.ofNat 64 (Varint.encodeList v).length
    let out := a.b.out .linuxRV
    refine Eq.trans ?_ (wordWritten (bytes a s) out n)
    apply congrArg (BitVec.ofNat 64)
    apply readLE_agree
    intro i hi
    have addr : (out + BitVec.ofNat 64 i).toNat = out.toNat + i :=
      offset_nat g.outValid (d := i) (w := 1) (by change i+1 ≤ 16;omega) (by decide)
    change bytes a t (out.toNat + i) = written (bytes a s) out n (out.toNat + i)
    have atByte : a.physical (out + BitVec.ofNat 64 i) = widthAddr a + BitVec.ofNat 64 i :=
      z.contiguous i (by omega)
    rw [← addr,rvByte,mappedRead,atByte,h.size i hi,addr]
    simp only [written,Write.apply,if_pos (show out.toNat ≤ out.toNat + i ∧
      out.toNat + i < out.toNat + 8 by omega),Nat.add_sub_cancel_left,toLE_shift _ _ n i hi]
    rfl
  · intro i hi
    have small := Nat.lt_of_lt_of_le hi (length_le v)
    rw [← g.wireByte small,rvByte,mappedRead,z.wire i small]
    change UInt8.ofBitVec ((t.mem[(Vput.wireAddress (widthAddr a) i).toNat]?).getD 0) = _
    rw [h.wire i hi]
    rfl

theorem Prepared.invoke (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    ∃ t, Route engine .linuxRV a.b (children a z)
      [.nested .put (putLog .linuxRV a.b (continuation (a.calls k)) v)] s t ∧
      Back a k v s t := by
  obtain ⟨u,route,status,mode,grant,ran⟩ := h.execute e z
  let c := putContext a z s status mode
  obtain ⟨num,len⟩ := h.data (status := status) (mode := mode) e z
  have result := Vput.RISCV64.equal.referenceOutput c grant.core u _ ran
  rw [put_success num len grant.core.valueBound] at result
  dsimp only at result
  obtain ⟨zero,size,wire⟩ := result
  have frame := Vput.RISCV64.equal.memoryBounds c grant.core u _ ran
  change ∀ i, (∀ j < 8 + Vput.widthClass (Vput.RISCV64.value (putContext a z s status mode)),
    i ≠ (widthAddr a + BitVec.ofNat 64 j).toNat) → u.mem[i]? = s.mem[i]? at frame
  rw [num,widthNumber] at frame
  have effect : Writes a s u (Varint.encodeList v) := ⟨size,wire,frame⟩
  obtain ⟨pc,regs⟩ := Vput.RISCV64.equal.callingConvention c grant.core u _ ran
  have keep : ControlsAgree s u := by
    intro r hr
    exact (regs r (fun x => hr (.inl x)) (fun x => hr (.inr (.inl x)))
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])).symm
  exact ⟨u,route,h.framed.trans ⟨keep,effect.ram e z (length_le v),effect.retains⟩,
    effect.served e z,pc.trans (congrArg some h.target),zero,regs⟩

end Quic.AckFrame.RISCV64
