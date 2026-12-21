import Proofs.QuicVput2RVBaseline
import Proofs.QuicFramesOutLengthEffect
import Proofs.QuicFramesOutRISCV64ThroughOffset
import Proofs.QuicFramesOutRISCV64LengthAdmit

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

open Quic.Vput2.RISCV64Entry (Context final value publicKey outputBytes output_memory_values)
variable {q : Quic.FramesOut.State} {c : Context}

structure LengthBack (a : Invocation) (q : Quic.FramesOut.State) (s t : RAMMachine) : Prop where
  framed : CallFrame a t
  result : LengthEffect .linuxRV a.b q (bytes a s) (bytes a t)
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

theorem LengthContext.effect (d : LengthContext a s c) (h : AtLength a q s) (e : Loaded l a) :
    LengthEffect .linuxRV a.b q (bytes a s) (bytes a (final c)) := by
  have checked := Vput2.RISCV64Entry.linux_equal
  have val : value c = lengthValue a.b q := by rw [value,d.map,d.arg,h.input e]
  constructor
  · have result := checked.referenceOutput c
    have convert (v : BitVec 64) (hv : (UInt64.ofBitVec v).toNat < 16384)
        (eq : v = lengthValue a.b q) :
        Vput2.encode (UInt64.ofBitVec v) hv = lengthBytes a.b q := by subst v;rfl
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

theorem AtLength.invoke (h : AtLength a q s) (e : Loaded l a) (z : LengthImage a)
    (rest : Children RAMMachine) :
    let key := lengthKey .linuxRV a.b a.calls
    ∃ t, Route engine .linuxRV a.b (lengthChildren a rest)
      [.nested .length (.inl key)] s t ∧ LengthBack a q s t := by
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
  refine ⟨⟨fun r hr => (h.frame.regs r hr).trans (keep r fun q => hr (.inl (.inl q))),
      fun i hi => (h.frame.ram i hi).trans (d.ram e i hi),
      fun i hi => d.retains i (h.frame.retains i hi),?_⟩,
    d.effect h e,pc.trans (congrArg some d.text.continuation),regs⟩
  intro r mem first
  have present := h.frame.present r mem first
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rw [regs _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;> exact present

end Quic.FramesOut.RISCV64
