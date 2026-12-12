import Proofs.QuicAllocSlotARM64Block
import Proofs.QuicAllocSlotARM64Read

namespace Quic.AllocSlot.ARM64

open Arm64 Quic.Baseline Registered

structure ScanHead (p : Public) (initial current : State) (index : Nat) : Prop where
  pc : current.pc = p.entry + 12
  base : reg current 0 = p.table
  output : reg current 3 = p.output
  slot : reg current 4 = p.table + BitVec.ofNat 64 (index * p.stride)
  count : reg current 1 = BitVec.ofNat 64 (p.count - index)
  stride : reg current 2 = BitVec.ofNat 64 p.stride
  memory : current.mem = initial.mem
  live : current.status = .Running
  sp : current.sp = initial.sp
  vecs : current.vregs = initial.vregs
  saved : ∀ r : BitVec 5, 6 ≤ r.toNat → current.regs.read r = initial.regs.read r

set_option maxHeartbeats 1000000 in
theorem scanPreload {profile} {load : Quic.Put24.Contract.Load profile} {s : State}
    (entry : LoadedEntry load s) :
    let p := key load.actualEntry s
    Steps p.entry [event p 0 (some (.read, p.countPtr, 8)), event p 1 (some (.read, p.stridePtr, 8)), event p 2]
      s (preloadState p.entry s) ∧ ScanHead p s (preloadState p.entry s) 0 := by
  let p := key load.actualEntry s
  have cv := entry.leases.valid ⟨p.countPtr,8⟩ (by simp [p])
  have sv := entry.leases.valid ⟨p.stridePtr,8⟩ (by simp [p])
  have sameCount : loadCount s = BitVec.ofNat 64 p.count := by
    have eq := le64 s.mem (reg s 1) cv
    change readLE (bytes s.mem) (reg s 1).toNat 8 = (loadCount s).toNat at eq
    have h : p.count = readLE (bytes s.mem) (reg s 1).toNat 8 := by
      simp only [p, key, publicKey]
    rw [h, eq, BitVec.ofNat_toNat]
    apply BitVec.eq_of_toNat_eq
    simp
  have sameStride : loadStride s = BitVec.ofNat 64 p.stride := by
    have eq := le64 s.mem (reg s 2) sv
    change readLE (bytes s.mem) (reg s 2).toNat 8 = (loadStride s).toNat at eq
    have h : p.stride = readLE (bytes s.mem) (reg s 2).toNat 8 := by
      simp only [p, key, publicKey]
    rw [h, eq, BitVec.ofNat_toNat]
    apply BitVec.eq_of_toNat_eq
    simp
  have run := preload load.actualEntry s entry.image entry.live entry.pc entry.countRead entry.strideRead
  have observed : Steps p.entry
      [event p 0 (some (.read, p.countPtr, 8)), event p 1 (some (.read, p.stridePtr, 8)),
        event p 2] s (preloadState p.entry s) := by
    simpa [p, key, publicKey, event] using run
  refine ⟨observed, rfl, ?_, ?_, ?_, ?_, ?_, rfl, entry.live, rfl, rfl, ?_⟩
  · simp [key, publicKey, preloadState, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write]
  · simp [key, publicKey, preloadState, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write]
  · simp [key, publicKey, preloadState, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write]
  · simp [preloadState, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write, sameCount, p]
  · simp [preloadState, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write, sameStride, p]
  · intro r h
    have a : r ≠ 1#5 := fun eq => by subst r; contradiction
    have b : r ≠ 2#5 := fun eq => by subst r; contradiction
    have c : r ≠ 4#5 := fun eq => by subst r; contradiction
    simp [preloadState, State.writeReg64, State.setPC, RegFile.read, RegFile.write, a, b, c]

private theorem countFits (p : Public) (size : p.tableRegion.Valid)
    (stride : supportedStride p.stride) : p.count < 2^64 := by
  have bound : 2 * p.count ≤ p.tableRegion.size := by
    have two : 2 ≤ p.stride := by rcases stride with s | s <;> omega
    exact Nat.mul_comm 2 p.count ▸ Nat.mul_le_mul_left p.count two
  unfold Region.Valid at size
  omega

private theorem usedFits {p : Public} (leases : Leases p image.length 0) {index : Nat}
    (bound : index < p.count) :
    RegionFits p.tableRegion (p.table + BitVec.ofNat 64 (index * p.stride) + 4) 4 := by
  have size := leases.valid p.tableRegion (by simp)
  have stride : 8 ≤ p.stride := by rcases leases.stride with h | h <;> omega
  have extent : index * p.stride + 4 + 4 ≤ p.tableRegion.size := slotExtent bound (by omega)
  rw [show (4 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact fitsOffset size extent (by decide)

private theorem countNonzero {p : Public} {initial current : State} {index : Nat}
    (head : ScanHead p initial current index) (countBound : p.count < 2^64)
    (active : index < p.count) : reg current 1 ≠ 0 := by
  rw [head.count]
  intro h
  have nat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at nat
  change p.count - index = 0 at nat
  omega

private theorem nextHead {p : Public} {s u : State} {index : Nat}
    (head : ScanHead p s u index) (active : index < p.count) :
    ScanHead p s (skipState p.entry u) (index+1) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, head.memory, head.live, head.sp, head.vecs, ?_⟩
  · change reg (skipState p.entry u) 0 = p.table
    simpa [skipState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write] using head.base
  · simpa [skipState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write] using head.output
  · have a : reg (skipState p.entry u) 4 = reg u 4 + reg u 2 := by
      simp [skipState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    rw [a, head.slot, head.stride, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]
  · have a : reg (skipState p.entry u) 1 = reg u 1 - 1 := by
      simp [skipState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    have positive : p.count - index = (p.count - (index+1)) + 1 := by omega
    rw [a, head.count, positive, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · simpa [skipState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write] using head.stride
  · intro r h
    have a : r ≠ 1#5 := fun eq => by subst r; contradiction
    have b : r ≠ 4#5 := fun eq => by subst r; contradiction
    have c : r ≠ 5#5 := fun eq => by subst r; contradiction
    simp [skipState, State.writeReg64, State.setPC, RegFile.read, RegFile.write, a, b, c]
    exact head.saved r h

private theorem nonzeroUsed {p : Public} {s u : State} {index : Nat}
    (head : ScanHead p s u index) (leases : Leases p image.length 0) (bound : index < p.count)
    (prior : available (tableBytes (bytes s.mem) p.table.toNat) p.stride index = false) :
    usedWord u ≠ 0 := by
  have fit := leases.valid p.tableRegion (by simp)
  rw [freeWord p s.mem index bound leases.stride fit] at prior
  have slotEq : reg u 4#5 = _ := head.slot
  simpa [usedWord, head.memory, slotEq] using prior

theorem scanPrefix {p : Public} {s u : State} {index : Nat} (fuel : Nat)
    (head : ScanHead p s u index) (fit : index + fuel ≤ p.count)
    (leases : Leases p image.length 0) (im : HasImage p.entry s.mem)
    (read : ∀ a w, RegionFits p.tableRegion a w → s.mem.canRead a w = true)
    (prior : ∀ j, index ≤ j → j < index + fuel →
      available (tableBytes (bytes s.mem) p.table.toNat) p.stride j = false) :
    ∃ t, Steps p.entry (scanTrace p index fuel) u t ∧ ScanHead p s t (index+fuel) := by
  induction fuel generalizing index u with
  | zero => exact ⟨u, .nil _, by simpa using head⟩
  | succ fuel ih =>
    have bound : index < p.count := by omega
    have liveCount := countFits p (leases.valid p.tableRegion (by simp)) leases.stride
    have readable : u.mem.canRead (reg u 4 + 4) 4 = true := by
      rw [head.memory, head.slot]
      exact read _ _ (usedFits leases bound)
    have imageU : HasImage p.entry u.mem := by rw [head.memory]; exact im
    have block := scanSkip p.entry u imageU head.live head.pc (countNonzero head liveCount bound)
      readable (nonzeroUsed head leases bound (prior index (by omega) (by omega)))
    have traceBlock : Steps p.entry (skipTrace p index) u (skipState p.entry u) := by
      have slotEq : reg u 4#5 = _ := head.slot
      simpa [skipTrace, event, slotEq] using block
    obtain ⟨t, r, h⟩ := ih (nextHead head bound) (by omega)
      (fun j lo hi => prior j (by omega) (by omega))
    refine ⟨t, steps_append traceBlock r, ?_⟩
    rwa [show index + (fuel + 1) = index + 1 + fuel by omega]

end Quic.AllocSlot.ARM64
