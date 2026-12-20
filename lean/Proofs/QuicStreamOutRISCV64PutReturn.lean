import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64PutAdmit

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {t : RAMMachine} {k : Field}
open Quic.StreamFree.Registered (wordWritten)
open Quic.StreamDropRx (readLE_agree)
open Quic.Baseline (Region)
open Quic.HeapAlloc (Write)
open Quic.Put24.Contract (Profile)

structure PutBack (a : Invocation) (k : Field) (s t : RAMMachine) : Prop where
  framed : CallFrame a t
  result : Served .linuxRV a.b k (bytes a s) (bytes a t)
  pc : t.regs.get? .PC = some (continuation (a.calls (k.site .linuxRV)))
  zero : t.regs.get? .x10 = some 0
  kept : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 →
    r ≠ .x15 → t.regs.get? r = s.regs.get? r

def widthAddr (k : Field) (a : Invocation) := a.physical (Field.out .linuxRV a.b)

structure Writes (k : Field) (a : Invocation) (s t : RAMMachine) (bs : List UInt8) : Prop where
  size : ∀ i < 8, t.mem[(widthAddr k a + BitVec.ofNat 64 i).toNat]? =
    some ((BitVec.ofNat 64 bs.length >>> (8 * i)).setWidth 8)
  wire : ∀ i (h : i < bs.length), t.mem[(Vput.wireAddress (widthAddr k a) i).toNat]? =
    some bs[i].toBitVec
  kept : ∀ i, (∀ j < 8 + bs.length, i ≠ (widthAddr k a + BitVec.ofNat 64 j).toNat) →
    t.mem[i]? = s.mem[i]?

variable {bs : List UInt8}

theorem Writes.retains (h : Writes k a s t bs) : RetainsRAM s t := by
  intro i hi
  by_cases hit : ∃ j < 8 + bs.length, i = (widthAddr k a + BitVec.ofNat 64 j).toNat
  · obtain ⟨j,hj,rfl⟩ := hit
    by_cases first : j < 8
    · rw [h.size j first];rfl
    · have eq : widthAddr k a + BitVec.ofNat 64 j = Vput.wireAddress (widthAddr k a) (j-8) := by
        rw [Vput.wireAddress,Nat.add_sub_of_le (by omega : 8 ≤ j)]
      rw [eq,h.wire _ (by omega)]
      rfl
  · rw [h.kept i (fun j hj eq => hit ⟨j,hj,eq⟩)]
    exact hi

theorem Writes.ram (h : Writes k a s t bs) (e : Loaded l a) (z : PutImage a) (le : bs.length ≤ 8)
    (i : Nat) (hi : a.footprint i) : s.mem[i]? = t.mem[i]? := by
  symm
  apply h.kept
  intro j hj eq
  have pos : j < 16 := by omega
  let ptr := Field.out .linuxRV a.b + BitVec.ofNat 64 j
  have ok : canWrite a.b ptr 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (.inr (subinside (Field.outArea e.geometry)
      (inside_offset (Field.outValid e.geometry) (d := j) (w := 1) pos (by decide))))))⟩
  have miss := e.writesApart ptr 1 ok 0 (by decide)
  apply miss
  have inFoot : a.footprint (a.physical (Field.out .linuxRV a.b) + BitVec.ofNat 64 j).toNat := eq ▸ hi
  simpa [ptr,z.contiguous k j pos] using inFoot


theorem rvByte (a : Invocation) (s : RAMMachine) (x : Address) :
    bytes a s x.toNat = UInt8.ofBitVec (mappedRead a.physical s x) := by
  simp [bytes,mappedBytesView,x.isLt]

theorem Writes.outside (h : Writes k a s t bs) (e : Loaded l a) (z : PutImage a) (le : bs.length ≤ 8)
    (x : Address) (no : ¬ (Region.mk (Field.out .linuxRV a.b) 16).Contains x) :
    bytes a t x.toNat = bytes a s x.toNat := by
  rw [rvByte,rvByte]
  unfold mappedRead
  rw [h.kept]
  intro i hi eq
  have pos : i < 16 := by omega
  let ptr := Field.out .linuxRV a.b + BitVec.ofNat 64 i
  have ok : canWrite a.b ptr 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (.inr (subinside (Field.outArea e.geometry)
      (inside_offset (Field.outValid e.geometry) (d := i) (w := 1) pos (by decide))))))⟩
  have alias : a.physical x = a.physical ptr := by
    unfold ptr
    rw [z.contiguous k i pos]
    exact BitVec.eq_of_toNat_eq eq
  have addr := e.writeInjective ptr x 1 ok 0 (by decide) (by simpa using alias.symm)
  simp at addr
  exact Field.outAddress e.geometry x no le i hi addr.symm

theorem Writes.served (h : Writes k a s t (k.encoded a.b.q)) (e : Loaded l a) (z : PutImage a) :
    Served .linuxRV a.b k (bytes a s) (bytes a t) := by
  have g := e.geometry
  refine ⟨⟨?_,?_⟩,h.outside e z (k.small _)⟩
  · let n := BitVec.ofNat 64 (k.encoded a.b.q).length
    let out := Field.out .linuxRV a.b
    refine Eq.trans ?_ (wordWritten (bytes a s) out n)
    apply congrArg (BitVec.ofNat 64)
    apply readLE_agree
    intro i hi
    have addr : (out + BitVec.ofNat 64 i).toNat = out.toNat + i :=
      offset_nat (Field.outValid g) (d := i) (w := 1) (by change i+1 ≤ 16;omega) (by decide)
    change bytes a t (out.toNat + i) = Quic.StreamFree.Registered.written (bytes a s) out n (out.toNat + i)
    have atByte : a.physical (out + BitVec.ofNat 64 i) = widthAddr k a + BitVec.ofNat 64 i :=
      z.contiguous k i (by omega)
    rw [← addr,rvByte,mappedRead,atByte,h.size i hi,addr]
    simp only [Quic.StreamFree.Registered.written,Write.apply,if_pos (show out.toNat ≤ out.toNat + i ∧
      out.toNat + i < out.toNat + 8 by omega),Nat.add_sub_cancel_left,toLE_shift _ _ n i hi]
    rfl
  · intro i hi
    have small := Nat.lt_of_lt_of_le hi (k.small _)
    rw [rvByte,mappedRead,z.wire k i small]
    change UInt8.ofBitVec ((t.mem[(Vput.wireAddress (widthAddr k a) i).toNat]?).getD 0) = _
    rw [h.wire i hi]
    rfl

theorem AtPut.invoke (h : AtPut a k s) (e : Loaded l a) (z : PutImage a)
    (ring : Load .linuxRV) (rest : Children RAMMachine) :
    let log := putLog .linuxRV a.b (continuation (a.calls (k.site .linuxRV))) k
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
      [.nested .varint (.inr (.inl log))] s t ∧ PutBack a k s t := by
  intro log
  obtain ⟨status,mode,grant⟩ := h.granted e z
  let c := putContext k a z s status mode
  obtain ⟨num,len⟩ := h.data (status := status) (mode := mode) e z
  obtain ⟨u,route,ran⟩ := runPut e ring rest z status mode (j := k) grant h.pc h.target num len
  have result := Vput.RISCV64.equal.referenceOutput c grant.core u _ ran
  rw [k.success _ num len grant.core.valueBound] at result
  dsimp only at result
  obtain ⟨zero,size,wire⟩ := result
  have frame := Vput.RISCV64.equal.memoryBounds c grant.core u _ ran
  change ∀ i, (∀ j < 8 + Vput.widthClass (Vput.RISCV64.value (putContext k a z s status mode)),
    i ≠ (widthAddr k a + BitVec.ofNat 64 j).toNat) → u.mem[i]? = s.mem[i]? at frame
  rw [num,k.width _] at frame
  have effect : Writes k a s u (k.encoded a.b.q) := ⟨size,wire,frame⟩
  obtain ⟨pc,regs⟩ := Vput.RISCV64.equal.callingConvention c grant.core u _ ran
  have keep : ControlsAgree s u := by
    intro r hr
    exact (regs r (fun x => hr (.inl x)) (fun x => hr (.inr (.inl x)))
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])).symm
  have f : CallFrame a u :=
    ⟨fun r hr => (h.framed.regs r hr).trans (keep r fun h => hr (.inl (.inl h))),
      fun i hi => (h.framed.ram i hi).trans (effect.ram e z (k.small _) i hi),
      fun i hi => effect.retains i (h.framed.retains i hi),by
        intro r mem live
        have pres := h.framed.present r mem live
        have nonscratch : ¬ ScratchRegister r := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ScratchRegister]
        rw [← keep r nonscratch]
        exact pres⟩
  exact ⟨u,route,f,effect.served e z,pc.trans (congrArg some h.target),zero,regs⟩

end Quic.StreamOut.RISCV64
