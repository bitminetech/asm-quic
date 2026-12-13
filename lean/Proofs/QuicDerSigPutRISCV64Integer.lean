import Proofs.QuicDerSigPutRISCV64Call

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address address_add address_nat callReturn contains_address region slice slice_ext traceRV)
open Quic.DerIntPut.RISCV64 (Guest view word liveByte)
open Quic.Put24.Contract (Load)

structure Called (l c : Load .linuxRV) (g : Guest) (u : RAMMachine) (t : Guest) (second : Bool) : Prop where
  loaded : Quic.DerIntPut.RISCV64.Loaded c (GuestAt g u)
  sameKey : Quic.DerIntPut.RISCV64.key c (GuestAt g u) =
    integerKey .linuxRV (key l g) second (continuation second)
  run : Quic.DerIntPut.RISCV64.registered.run c (GuestAt g u)
    (Quic.DerIntPut.traceRV (integerKey .linuxRV (key l g) second (continuation second))) t
  lifted : Executes (Quic.DerIntPut.traceRV (integerKey .linuxRV (key l g) second (continuation second))) u t.machine
  active : Active g t.machine
  pcret : t.machine.regs.get? .PC = some (address l.actualEntry (continuation second))
  sp : t.machine.regs.get? .x2 = some ((key l g).stackBase .linuxRV)
  link : t.machine.regs.get? .x1 = some (address l.actualEntry (continuation second))
  count : mappedBytes (view g t.machine) (integerKey .linuxRV (key l g) second (continuation second)).written 8 =
    BitVec.ofNat 64 (if second then (key l g).s.bytes else (key l g).r.bytes)
  encodedBytes : slice (liveByte g t.machine) (integerKey .linuxRV (key l g) second (continuation second)).dst
      (if second then (key l g).s.bytes else (key l g).r.bytes) =
    Quic.DerIntPut.reference (slice (liveByte g g.machine) (address (key l g).src (if second then 32 else 0)) 32)
  memory : ByteFrame g (fun a =>
      (region (integerKey .linuxRV (key l g) second (continuation second)).dst
        (if second then (key l g).s.bytes else (key l g).r.bytes)).Contains a ∨
      (region (integerKey .linuxRV (key l g) second (continuation second)).written 8).Contains a) u t.machine

theorem invoke {l a b : Load .linuxRV} {g : Guest} {u : RAMMachine} {second : Bool}
    (entry : Loaded l g) (links : Linked l a b) (ready : NestedReady l.actualEntry (key l g) g u second) :
    ∃ t, Called l (if second then b else a) g u t second := by
  let p := key l g
  let c := if second then b else a
  let offset := if second then 32 else 0
  let bytes := if second then p.s.bytes else p.r.bytes
  let q := integerKey .linuxRV p second (continuation second)
  obtain ⟨loaded, eqKey⟩ := nestedLoad entry links ready
  change Quic.DerIntPut.RISCV64.key c (GuestAt g u) = q at eqKey
  obtain ⟨t, run, _, _, frame, _⟩ := Quic.DerIntPut.RISCV64.witness loaded
  have same : t = GuestAt g t.machine := run.1
  have viewEq := activeView same t.machine
  have inBound : offset + 32 ≤ 64 := by cases second <;> decide
  have inputEq := sameInput entry ready.active.frame offset inBound
  have length : (Quic.DerIntPut.reference (slice (liveByte g g.machine) (address p.src offset) 32)).length =
      bytes := by
    cases second
    · change (Quic.DerIntPut.reference (slice (liveByte g g.machine) (address p.src 0) 32)).length = p.r.bytes
      rw [Quic.DerIntPut.address_zero]
      exact (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).1
    · exact (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).1
  have encoded : Quic.DerIntPut.reference ((Quic.DerIntPut.RISCV64.registered).input c (GuestAt g u)) =
      Quic.DerIntPut.reference (slice (liveByte g g.machine) (address p.src offset) 32) := by
    change Quic.DerIntPut.reference (slice (liveByte g u) (Quic.DerIntPut.RISCV64.key c (GuestAt g u)).src 32) = _
    rw [eqKey]
    exact congrArg Quic.DerIntPut.reference inputEq
  obtain ⟨_, written, dst, untouched, _⟩ := Quic.DerIntPut.RISCV64.output c (GuestAt g u) t _ loaded run
  have rr : Quic.DerIntPut.RISCV64.registered.run c (GuestAt g u) (Quic.DerIntPut.traceRV q) t := by
    rw [← eqKey]
    exact run
  have ⟨_, ret, _, _⟩ := innerCoordinates links second
  have endFrame : Active g t.machine := ready.active.patch frame.1 frame.2.1
  have endPC : t.machine.regs.get? .PC = some (address l.actualEntry (continuation second)) :=
    run.2.2.1.trans (congrArg some ret)
  have endSP : t.machine.regs.get? .x2 = some (p.stackBase .linuxRV) :=
    (frame.1.1 .x2 (by simp [ScratchRegister])).symm.trans ready.sp
  have endLink : t.machine.regs.get? .x1 = some (address l.actualEntry (continuation second)) :=
    (frame.1.1 .x1 (by simp [ScratchRegister])).symm.trans ready.link
  have byteEq : liveByte t t.machine = liveByte g t.machine := congrArg LinuxMapping.byteAt viewEq
  refine ⟨t, loaded, eqKey, rr, liftInteger rr.2.1, endFrame, endPC, endSP, endLink, ?_, ?_, ?_⟩
  · change mappedBytes (view t t.machine) (Quic.DerIntPut.RISCV64.key c (GuestAt g u)).written 8 = _ at written
    rwa [viewEq, eqKey, encoded, length] at written
  · change slice (liveByte t t.machine) (Quic.DerIntPut.RISCV64.key c (GuestAt g u)).dst _ = _ at dst
    rwa [byteEq, eqKey, encoded, length] at dst
  · intro addr excludes
    have outsideDst : ¬ (region q.dst bytes).Contains addr := fun h => excludes (.inl h)
    have outsideCount : ¬ (region q.written 8).Contains addr := fun h => excludes (.inr h)
    have fact := untouched addr
    change (¬ (region (Quic.DerIntPut.RISCV64.key c (GuestAt g u)).dst
        (Quic.DerIntPut.reference (Quic.DerIntPut.RISCV64.registered.input c (GuestAt g u))).length).Contains addr) →
      (¬ (region (Quic.DerIntPut.RISCV64.key c (GuestAt g u)).written 8).Contains addr) →
      liveByte t t.machine addr = liveByte g u addr at fact
    rw [eqKey, encoded, length, byteEq] at fact
    exact fact outsideDst outsideCount

theorem calleeKeptWord {l c : Load .linuxRV} {g : Guest} {u : RAMMachine} {t : Guest} {second : Bool}
    (entry : Loaded l g) (call : Called l c g u t second) (i : Nat) (hi : i < 6)
    (slot : i ≠ if second then 4 else 3) :
    let f := (key l g).stackBase .linuxRV
    mappedBytes (view g t.machine) (address f (8 * i)) 8 =
      mappedBytes (view g u) (address f (8 * i)) 8 := by
  dsimp only
  let p := key l g
  let f := p.stackBase .linuxRV
  let q := integerKey .linuxRV p second (continuation second)
  let len := if second then p.s.bytes else p.r.bytes
  have capR : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  have capS : p.s.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  have lenCap : len ≤ 35 := by cases second <;> first | exact capR | exact capS
  have valid : (region f 48).Valid := entry.geometry.stackValid
  obtain ⟨_, dstFit⟩ := integerDestinationFits entry.geometry capR second (continuation second)
  apply ByteFrame.word call.memory
  intro j hj h
  rw [address_add] at h
  have ij : 8 * i + j < 48 := by omega
  rcases h with hd | hw
  · exact entry.geometry.outputDisjoint.2.1 _ (dstFit _ (Quic.DerIntPut.contains_mono lenCap hd))
      (contains_address valid ij)
  · let slotIdx := if second then 4 else 3
    have w : q.written = address f (8 * slotIdx) := by cases second <;> rfl
    change (region q.written 8).Contains (address f (8 * i+j)) at hw
    rw [w] at hw
    change (address f (8 * slotIdx)).toNat ≤ (address f (8 * i+j)).toNat ∧
      (address f (8 * i+j)).toNat < (address f (8 * slotIdx)).toNat + 8 at hw
    have sb : 8 * slotIdx < 48 := by cases second <;> decide
    rw [address_nat valid sb, address_nat valid ij] at hw
    exact slot (by change i = slotIdx; omega)

theorem calleeSaves {l c : Load .linuxRV} {g : Guest} {u : RAMMachine} {t : Guest} {second : Bool}
    (entry : Loaded l g) (call : Called l c g u t second) (s : SavedWords (key l g) g u) :
    SavedWords (key l g) g t.machine := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (calleeKeptWord entry call 0 (by decide) (by cases second <;> decide)).trans s.first
  · exact (calleeKeptWord entry call 1 (by decide) (by cases second <;> decide)).trans s.dst
  · exact (calleeKeptWord entry call 2 (by decide) (by cases second <;> decide)).trans s.written
  · exact (calleeKeptWord entry call 5 (by decide) (by cases second <;> decide)).trans s.returnWord

end Quic.DerSigPut.RISCV64
