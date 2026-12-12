import Proofs.QuicAllocSlotX86Read

namespace Quic.AllocSlot.X86_64

open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load)

def Saved (s t : Cpu) : Prop :=
  t.ms = s.ms ∧ ∀ r, preserved r → t.regs.get r = s.regs.get r

theorem Saved.trans {s t u : Cpu} (a : Saved s t) (b : Saved t u) : Saved s u :=
  ⟨b.1.trans a.1, fun r h => (b.2 r h).trans (a.2 r h)⟩

structure ScanHead (p : Public) (s t : Cpu) (i : Nat) : Prop where
  pc : t.rip = addr p.entry 9
  table : t.regs.rdi = p.table
  out : t.regs.rcx = p.output
  slot : t.regs.r8 = p.table + BitVec.ofNat 64 (i*p.stride)
  count : t.regs.rsi = BitVec.ofNat 64 (p.count-i)
  stride : t.regs.rdx = BitVec.ofNat 64 p.stride
  mem : t.mem = s.mem
  stack : t.regs.rsp = p.stack
  saved : Saved s t

set_option maxHeartbeats 1000000 in
theorem preload_head {profile} (load : Load profile) (s : Cpu) (h : LoadedEntry load s) :
    ScanHead (key load.actualEntry s) s (preload load.actualEntry s) 0 := by
  let p := key load.actualEntry s
  have lease : Leases p image.length 8 := h.leases
  have cnt := lease.valid ⟨p.countPtr, 8⟩ (by simp)
  have str := lease.valid ⟨p.stridePtr, 8⟩ (by simp)
  have countNat : p.count = (s.mem.readSize .q s.regs.rsi).toNat :=
    by simpa only [p, key, publicKey] using le8 s.mem s.regs.rsi cnt
  have strideNat : p.stride = (s.mem.readSize .q s.regs.rdx).toNat :=
    by simpa only [p, key, publicKey] using le8 s.mem s.regs.rdx str
  change ScanHead p s (preload load.actualEntry s) 0
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · change s.regs.rdi = s.regs.rdi + BitVec.ofNat 64 (0*p.stride)
    simp
  · change s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 (p.count-0)
    rw [Nat.sub_zero, countNat, BitVec.ofNat_toNat]
    rfl
  · change s.mem.readSize .q s.regs.rdx = BitVec.ofNat 64 p.stride
    rw [strideNat, BitVec.ofNat_toNat]
    rfl
  · intro r rPres
    rcases rPres with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem occupiedFit (p : Public) (leases : Leases p image.length 8) {i : Nat} (hi : i < p.count) :
    RegionFits p.tableRegion (p.table + BitVec.ofNat 64 (i*p.stride) + 4) 4 := by
  have wide : 8 ≤ p.stride := by rcases leases.stride with h | h <;> omega
  have ext : i*p.stride + 4 + 4 ≤ p.tableRegion.size := slotExtent hi (by omega)
  rw [show (4 : Val) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact fitsOffset (leases.valid p.tableRegion (by simp)) ext (by decide)

theorem checkedFree {p : Public} {s t : Cpu} {i : Nat} (head : ScanHead p s t i)
    (leases : Leases p image.length 8) (hi : i < p.count) :
    (checked t p.entry).flags.zf = available (tableBytes (bytes s.mem) p.table.toNat) p.stride i := by
  let a := p.table + BitVec.ofNat 64 (i*p.stride) + 4
  have valid := leases.valid p.tableRegion (by simp)
  have fit := occupiedFit p leases hi
  have bound : a.toNat+4 ≤ 2^64 := Nat.le_trans fit.2 valid
  have offset : a.toNat = p.table.toNat + (i*p.stride+4) := by
    unfold a
    rw [show (4 : Val) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply toNat_offset
    have wide : 8 ≤ p.stride := by rcases leases.stride with h | h <;> omega
    have endFit : i*p.stride+4+4 ≤ p.tableRegion.size := slotExtent hi (by omega)
    change p.table.toNat + p.tableRegion.size ≤ 2^64 at valid
    omega
  have le : readLE (tableBytes (bytes s.mem) p.table.toNat) (i*p.stride+4) 4 =
      (s.mem.readSize .d a).toNat := by
    rw [← le4 s.mem a bound, offset]
    simp only [readLE, tableBytes, Nat.add_assoc]
  unfold checked
  rw [checkOccupied_zero]
  change (Value.trunc .d (t.mem.readSize .d (t.regs.r8+4)) == 0) = _
  rw [head.mem, head.slot]
  change (Value.trunc .d (s.mem.readSize .d a) == 0) = _
  rw [dword s.mem a bound]
  unfold available
  rw [le]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩

theorem checkedPC (p : Public) (t : Cpu) : (checked t p.entry).rip = addr p.entry 19 :=
  addr_add _ 14 5

theorem advance_head {p : Public} {s t : Cpu} {i : Nat}
    (h : ScanHead p s t i) (hi : i < p.count) :
    ScanHead p s (afterSkip p.entry (checked t p.entry)) (i+1) := by
  refine ⟨rfl, h.table, h.out, ?_, ?_, h.stride, h.mem, h.stack, h.saved.1, ?_⟩
  · change t.regs.r8 + t.regs.rdx = _
    rw [h.slot, h.stride, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]
  · change t.regs.rsi - 1 = _
    rw [h.count, show p.count-i = (p.count-(i+1))+1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · intro r rPres
    cases r <;> first
      | have eq := h.saved.2 _ rPres
        exact eq
      | simp [preserved] at rPres

theorem scanPrefix {p : Public} {s : Cpu} (leases : Leases p image.length 8)
    (im : HasImage p.entry s.mem) (live : s.ms = none)
    (canon : canonical (addr p.entry 9) = true) (countFits : p.count < 2^64)
    (fuel : Nat) {i : Nat} {t : Cpu} (head : ScanHead p s t i) (enough : i+fuel ≤ p.count)
    (prior : ∀ j, i ≤ j → j < i+fuel →
      available (tableBytes (bytes s.mem) p.table.toNat) p.stride j = false) :
    ∃ u, Steps p.entry (scanTrace p i fuel) t u ∧ ScanHead p s u (i+fuel) := by
  induction fuel generalizing i t with
  | zero => exact ⟨t, .nil _, by simpa using head⟩
  | succ fuel ih =>
    have h : i < p.count := by omega
    have imT : HasImage p.entry t.mem := head.mem.symm ▸ im
    have liveT : t.ms = none := head.saved.1.trans live
    have nonzero : t.regs.rsi ≠ 0 := by
      rw [head.count]
      intro eq
      have n := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at n
      change p.count-i = 0 at n
      omega
    have before := check_steps p t imT liveT head.pc nonzero
    have busy := (checkedFree head leases h).trans (prior i (by omega) (by omega))
    have after := occupied_steps p (checked t p.entry) imT liveT (checkedPC p t) busy canon
    have traceOne : Steps p.entry (skipTrace p i) t (afterSkip p.entry (checked t p.entry)) := by
      simpa only [skipTrace, ← head.slot] using steps_append before after
    obtain ⟨u, traceRest, hRest⟩ := ih (advance_head head h) (by omega)
      (fun j lo hi => prior j (by omega) (by omega))
    refine ⟨u, steps_append traceOne traceRest, ?_⟩
    rwa [show i+(fuel+1) = i+1+fuel by omega]

end Quic.AllocSlot.X86_64
