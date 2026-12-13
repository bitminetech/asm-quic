import Proofs.QuicRecvPNARM64Effects

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)
open Quic.RangeInsert Quic.RangeRemove

structure InsertArguments {os : OS} (l : Load os.profile) (s : Guest)
    (q a : State) : Prop where
  callPC : a.pc = addr l.actualEntry 220
  stack : a.sp = (localStack os.profile s.machine.sp).base
  space : w a 0 = s.layout.space.base
  index : w a 1 = addr (localStack os.profile s.machine.sp).base 96
  packet : w a 2 = addr (localStack os.profile s.machine.sp).base 104
  memory : a.mem = (q.mem.write64 (addr (localStack os.profile s.machine.sp).base 96) (w q 13)).write64
    (addr (localStack os.profile s.machine.sp).base 104) (w q 22)

structure RemoveArguments {os : OS} (l : Load os.profile) (s : Guest)
    (q a : State) : Prop where
  callPC : a.pc = addr l.actualEntry 152
  stack : a.sp = (localStack os.profile s.machine.sp).base
  space : w a 0 = s.layout.space.base
  index : w a 1 = addr (localStack os.profile s.machine.sp).base 96
  memory : a.mem = q.mem.write64 (addr (localStack os.profile s.machine.sp).base 96) (w q 13)

theorem insertTraceParameters (entry : Address) (s t : State)
    (space : w s 0 = w t 0) (index : w s 1 = w t 1) (packet : w s 2 = w t 2)
    (countWord : Quic.RangeInsert.ARM64.entryCount s = Quic.RangeInsert.ARM64.entryCount t)
    (indexWord : Quic.RangeInsert.ARM64.entryIndex s = Quic.RangeInsert.ARM64.entryIndex t) :
    Quic.RangeInsert.ARM64.callTrace entry s = Quic.RangeInsert.ARM64.callTrace entry t := by
  change Quic.RangeInsert.ARM64.w s 0 = Quic.RangeInsert.ARM64.w t 0 at space
  change Quic.RangeInsert.ARM64.w s 1 = Quic.RangeInsert.ARM64.w t 1 at index
  change Quic.RangeInsert.ARM64.w s 2 = Quic.RangeInsert.ARM64.w t 2 at packet
  simp only [Quic.RangeInsert.ARM64.callTrace, Quic.RangeInsert.ARM64.entryTrace,
    Quic.RangeInsert.ARM64.adjustedCount, countWord, indexWord, space, index, packet]

theorem removeTraceParameters (entry : Address) (s t : State)
    (space : w s 0 = w t 0) (index : w s 1 = w t 1)
    (countWord : Quic.RangeRemove.ARM64.count s = Quic.RangeRemove.ARM64.count t)
    (indexWord : Quic.RangeRemove.ARM64.index s = Quic.RangeRemove.ARM64.index t) :
    Quic.RangeRemove.ARM64.callTrace entry s = Quic.RangeRemove.ARM64.callTrace entry t := by
  change s.readReg64 (.gpr 0) = t.readReg64 (.gpr 0) at space
  change s.readReg64 (.gpr 1) = t.readReg64 (.gpr 1) at index
  simp only [Quic.RangeRemove.ARM64.callTrace, Quic.RangeRemove.ARM64.entryTrace,
    Quic.RangeRemove.ARM64.preloadTrace, countWord, indexWord, space, index]

theorem insertMarshalledWords {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q a : State}
    (inputSpace : w a 0 = s.layout.space.base)
    (inputIndex : w a 1 = addr (localStack os.profile s.machine.sp).base 96)
    (inputPacket : w a 2 = addr (localStack os.profile s.machine.sp).base 104)
    (memory : a.mem =
      (q.mem.write64 (addr (localStack os.profile s.machine.sp).base 96) (w q 13)).write64
        (addr (localStack os.profile s.machine.sp).base 104) (w q 22)) :
    let linked := branchLink a (Linked.insertEntry l)
    (Quic.RangeInsert.ARM64.entryCount linked = q.mem.read64 (s.layout.space.base + 72)) ∧
      Quic.RangeInsert.ARM64.entryIndex linked = w q 13 ∧
      Quic.RangeInsert.ARM64.entryPN linked = w q 22 := by
  let p := (localStack os.profile s.machine.sp).base
  let lo := addr p 96
  let hi := addr p 104
  have fp : p = s.machine.sp - 112 := by simp [p, localStack, stackRegion, frameBytes]
  have countFit := helperWriteFits loaded.geom (show HelperWrites s.layout.space.base
    (s.layout.space.base + 72) from Or.inl rfl)
  have apart := spaceApartFrame loaded _ countFit
  have countApart (o : Nat) (fit : o + 8 ≤ 112) :
      ∀ i < 8, ∀ j < 8, addr (s.layout.space.base + 72) i ≠ addr (addr p o) j := by
    intro i hi j hj
    rw [fp, adjacentAdd]
    exact apart i hi (o+j) (by omega)
  have indexApart : ∀ i < 8, ∀ j < 8, addr lo i ≠ addr hi j :=
    differentFrameWords p (a := 12) (b := 13) (by decide) (by decide) (by decide)
  change a.mem.read64 (w a 0 + 72) = q.mem.read64 (s.layout.space.base + 72) ∧
    a.mem.read64 (w a 1) = w q 13 ∧ a.mem.read64 (w a 2) = w q 22
  rw [inputSpace, inputIndex, inputPacket, memory]
  refine ⟨?_, ?_, wordOnWrite64 _ _ _⟩
  · exact (wordOutsideWrite64 _ _ _ _ (countApart 104 (by decide))).trans
      (wordOutsideWrite64 _ _ _ _ (countApart 96 (by decide)))
  · exact (wordOutsideWrite64 _ _ _ _ indexApart).trans (wordOnWrite64 _ _ _)

theorem removeMarshalledWords {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q a : State}
    (inputSpace : w a 0 = s.layout.space.base)
    (inputIndex : w a 1 = addr (localStack os.profile s.machine.sp).base 96)
    (memory : a.mem = q.mem.write64 (addr (localStack os.profile s.machine.sp).base 96) (w q 13)) :
    let linked := branchLink a (Linked.removeEntry l)
    Quic.RangeRemove.ARM64.count linked = q.mem.read64 (s.layout.space.base + 72) ∧
      Quic.RangeRemove.ARM64.index linked = w q 13 := by
  let p := (localStack os.profile s.machine.sp).base
  have fp : p = s.machine.sp - 112 := by simp [p, localStack, stackRegion, frameBytes]
  have countFit := helperWriteFits loaded.geom (show HelperWrites s.layout.space.base
    (s.layout.space.base + 72) from Or.inl rfl)
  have apart := spaceApartFrame loaded _ countFit
  change a.mem.read64 (w a 0 + 72) = q.mem.read64 (s.layout.space.base + 72) ∧
    a.mem.read64 (w a 1) = w q 13
  rw [inputSpace, inputIndex, memory]
  refine ⟨wordOutsideWrite64 _ _ _ _ ?_, wordOnWrite64 _ _ _⟩
  intro i hi j hj
  change addr (s.layout.space.base + 72) i ≠ addr (addr p 96) j
  rw [fp, adjacentAdd]
  exact apart i hi (96+j) (by omega)

end Quic.RecvPN.ARM64
