import Proofs.QuicVput2RVBaseline
import Proofs.QuicStreamFrameLengthEffect
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64LengthAdmit

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

open Quic.Vput2.RISCV64Entry (Context final value publicKey outputBytes output_memory_values)
variable {fit : representable a.b.q} {c : Context}

structure LengthBack (a : Invocation) (fit : representable a.b.q) (s t : RAMMachine) : Prop where
  framed : CallFrame a t t
  result : LengthEffect .linuxRV a.b fit (bytes a s) (bytes a t)
  pc : t.regs.get? .PC = some (continuation (a.calls (lengthSite .linuxRV)))
  kept : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x13 → r ≠ .x10 → r ≠ .x12 →
    t.regs.get? r = s.regs.get? r

theorem LengthContext.retains (d : LengthContext a s c) : RetainsRAM s (final c) := by
  intro i hi
  have writes := output_memory_values c.state c.physical0 c.physical1 (value c) c.entry.physicalDistinct01
  have low : (final c).mem[c.physical0.toNat]?.isSome = true := congrArg Option.isSome writes.1
  have high : (final c).mem[c.physical1.toNat]?.isSome = true := congrArg Option.isSome writes.2
  by_cases x : i = c.physical0.toNat
  · exact x.symm ▸ low
  by_cases y : i = c.physical1.toNat
  · exact y.symm ▸ high
  rw [Vput2.RISCV64Entry.linux_equal.memoryBounds.1 c i x y,d.state]
  exact hi

theorem LengthContext.ram (d : LengthContext a s c) (e : Loaded l a)
    (i : Nat) (hi : a.footprint i) : s.mem[i]? = (final c).mem[i]? := by
  have miss (j : Nat) (hj : j < 8) :
      i ≠ (a.physical (lenOut a + BitVec.ofNat 64 j)).toNat := by
    intro eq
    apply e.writesApart _ _ (lenStore e j hj) 0 (by decide)
    simpa using (eq ▸ hi : a.footprint (a.physical (lenOut a + BitVec.ofNat 64 j)).toNat)
  rw [Vput2.RISCV64Entry.linux_equal.memoryBounds.1 c i,d.state]
  · rw [d.low,d.out];simpa using miss 0 (by decide)
  · rw [d.high,d.out];exact miss 1 (by decide)

theorem LengthContext.effect (d : LengthContext a s c) (h : AtLength a fit s) (e : Loaded l a) :
    LengthEffect .linuxRV a.b fit (bytes a s) (bytes a (final c)) := by
  have checked := Vput2.RISCV64Entry.linux_equal
  have val : value c = lengthValue a.b.q fit := by rw [value,d.map,d.arg,h.input e]
  constructor
  · have result := checked.referenceOutput c
    have convert (v : BitVec 64) (hv : (UInt64.ofBitVec v).toNat < 16384)
        (eq : v = lengthValue a.b.q fit) :
        Vput2.encode (UInt64.ofBitVec v) hv = lengthBytes a.b.q fit := by subst v;rfl
    rw [convert _ _ val,outputBytes,d.low,d.high,d.out] at result
    have both := congrArg (List.map UInt8.ofBitVec) result
    rw [LengthPair,rvByte,rvByte]
    simpa [mappedRead,lenOut,Function.comp_def] using both
  · intro v hv
    have miss (j : Nat) (hj : j < 8) (away : v ≠ lenOut a + BitVec.ofNat 64 j) :
        (a.physical v).toNat ≠ (a.physical (lenOut a + BitVec.ofNat 64 j)).toNat := by
      intro eq
      have alias := e.writeInjective _ v _ (lenStore e j hj) 0 (by decide)
        (by simpa using (BitVec.eq_of_toNat_eq eq).symm)
      apply away
      simpa using alias.symm
    obtain ⟨lo,hi⟩ := lengthMiss e.geometry v hv
    rw [rvByte,rvByte,mappedRead,mappedRead,checked.memoryBounds.1 c,d.state]
    · rw [d.low,d.out];simpa using miss 0 (by decide) (by simpa [lenOut] using lo)
    · rw [d.high,d.out];exact miss 1 (by decide) hi

theorem AtLength.invoke (h : AtLength a fit s) (e : Loaded l a) (z : LengthImage a)
    (put : PutImage a) (ring : Load .linuxRV) (rest : Children RAMMachine) :
    let key := lengthKey .linuxRV a.b a.calls
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a put (lengthChildren a rest)))
      [.nested .length (.inr (.inr (.inl key)))] s t ∧ LengthBack a fit s t := by
  intro key
  obtain ⟨c,d⟩ := h.granted e z
  have checked := Vput2.RISCV64Entry.linux_equal
  have eq : publicKey c (childSP .linuxRV a.b) = key := by
    rw [publicKey,d.arg,d.out,d.text.atEntry,lengthTarget e.located,d.text.continuation]
    rfl
  have footprint := checked.memoryBounds.2 _ _ _ d.text
  dsimp only at footprint
  rw [eq] at footprint
  have run : lengthRun s (final c) := by rw [lengthRun,← d.state];exact checked.terminationAndBounds c
  refine ⟨final c,.call .length (lengthPresent _) h.pc run
    ⟨c,d.state,d.map,d.low,d.high,d.text,eq,checked.publicControlAndAddresses.1 _ _ _ d.text,footprint,run⟩ ?_,?_⟩
  · intro other r
    change lengthRun s other at r
    unfold lengthRun at run r
    rw [run] at r
    injection r
  obtain ⟨_,pc,regs⟩ := checked.referenceStatus c
  rw [d.state] at regs
  have keep : ControlsAgree s (final c) := by
    intro r hr
    exact (regs r (fun x => hr (.inl x)) (fun x => hr (.inr (.inl x)))
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])
      (by intro x;subst r;apply hr;simp [ScratchRegister])).symm
  exact ⟨⟨fun r hr => (h.frame.regs r hr).trans (keep r fun q => hr (.inl (.inl q))),
      fun i hi => (h.frame.ram i hi).trans (d.ram e i hi),
      fun i hi => d.retains i (h.frame.retains i hi),.refl _⟩,
    d.effect h e,pc.trans (congrArg some d.text.continuation),regs⟩

end Quic.StreamFrame.RISCV64
