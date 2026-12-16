import Proofs.QuicAllocSlotRISCV64Read

noncomputable section
namespace Quic.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

structure ScanHead (a : Invocation) (load : Load .linuxRV) (s : RAMMachine) (i : Nat) : Prop where
  live : At (a := a) load s 12
  base : let p := key load.actualEntry a; HasWord s 10 p.table
  out : let p := key load.actualEntry a; HasWord s 13 p.output
  slot : let p := key load.actualEntry a; HasWord s 5 (p.table + BitVec.ofNat 64 (i * p.stride))
  count : let p := key load.actualEntry a; HasWord s 11 (BitVec.ofNat 64 (p.count - i))
  stride : let p := key load.actualEntry a; HasWord s 12 (BitVec.ofNat 64 p.stride)
  mem : s.mem = a.initial.mem

set_option maxHeartbeats 2000000 in
theorem preload {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a) :
    let p := key load.actualEntry a
    ∃ s, Steps p.entry
      [event p 0 (some (.read, p.countPtr, 8)), event p 4 (some (.read, p.stridePtr, 8)), event p 8]
      a.initial s ∧ ScanHead a load s 0 := by
  let p := key load.actualEntry a
  let b := load.actualEntry
  let c := mappedBytes (mapping a a.initial) p.countPtr 8
  let w := mappedBytes (mapping a a.initial) p.stridePtr 8
  let s := regStep b 0 a.initial 11 c
  let t := regStep b 4 s 12 w
  let u := regStep b 8 t 5 p.table
  have lease : Leases p imageBytes.length 0 := e.leases
  have countValid := lease.valid ⟨p.countPtr, 8⟩ (by simp)
  have strideValid := lease.valid ⟨p.stridePtr, 8⟩ (by simp)
  have cn : p.count = c.toNat := by
    simpa only [p, key, publicKey, c] using readLE_mapped a a.initial p.countPtr 8 countValid
  have wn : p.stride = w.toNat := by
    simpa only [p, key, publicKey, w] using readLE_mapped a a.initial p.stridePtr 8 strideValid
  have h0 : At (a := a) load a.initial 0 := ⟨by simpa [address] using e.pc, resident_refl _ _⟩
  have readCount : HasWord a.initial 11 p.countPtr := e.countReg
  have r0 := one_load8 e h0 (by decide) (src := 11) (by decide) (by decide)
    p.countPtr readCount rfl (Or.inl ⟨rfl, rfl⟩) (lease.aligned _ (by simp))
  have readStride : HasWord s 12 p.stridePtr := regStep_keeps
    (show HasWord a.initial 12 p.stridePtr from e.strideReg) (by decide) (by decide) (by decide)
  have r1 : Steps b [observe (address b 4) 4 s] s t ∧ At (a := a) load t 8 :=
    one_load8 e r0.2 (by decide) (src := 12) (by decide) (by decide)
      p.stridePtr readStride rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (lease.aligned _ (by simp))
  have readsTable : HasWord t 10 p.table := regStep_keeps
    (regStep_keeps (show HasWord a.initial 10 p.table from e.tableReg)
      (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have r2 : Steps b [event p 8] t u ∧ At (a := a) load u 12 := by
    have step := one_addi e r1.2 (by decide) (src := 10) (dst := 5) (by decide) (by decide)
      p.table readsTable 0 rfl
    have z : p.table + sign_extend (m := 64) (0 : BitVec 12) = p.table := BitVec.add_zero _
    rwa [z] at step
  have r0' : Steps b [event p 0 (some (.read, p.countPtr, 8))] a.initial s := by
    have obs : observe (address b 0) 0 a.initial = event p 0 (some (.read, p.countPtr, 8)) := by
      have C : a.initial.regs.get? .x11 = some p.countPtr := e.countReg
      simp only [observe, event, address, reg, C, Option.getD_some]
      rfl
    rw [← obs]
    exact r0.1
  have r1' : Steps b [event p 4 (some (.read, p.stridePtr, 8))] s t := by
    have obs : observe (address b 4) 4 s = event p 4 (some (.read, p.stridePtr, 8)) := by
      have S : s.regs.get? .x12 = some p.stridePtr := word_seen readStride (by decide)
      simp only [observe, event, address, reg, S, Option.getD_some]
      rfl
    rw [← obs]
    exact r1.1
  refine ⟨u, steps_append r0' (steps_append r1' r2.1), r2.2, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact regStep_keeps readsTable (by decide) (by decide) (by decide)
  · exact regStep_keeps (regStep_keeps (regStep_keeps
      (show HasWord a.initial 13 p.output from e.outputReg) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · change HasWord u 5 (p.table + BitVec.ofNat 64 (0 * p.stride))
    rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact word_set (by decide) _
  · change HasWord u 11 (BitVec.ofNat 64 (p.count - 0))
    rw [Nat.sub_zero, cn, BitVec.ofNat_toNat]
    exact regStep_keeps (regStep_keeps (word_set (by decide) c) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)
  · change HasWord u 12 (BitVec.ofNat 64 p.stride)
    rw [wn, BitVec.ofNat_toNat]
    exact regStep_keeps (word_set (by decide) w) (by decide) (by decide) (by decide)

def scanTest (b : Address) (a : Invocation) (s : RAMMachine) (slot : Address) : RAMMachine :=
  let t := skipStep b 12 s
  regStep b 16 t 6 ((mappedBytes (mapping a t) (slot + 4) 4).zeroExtend 64)

theorem count_nonzero {a : Invocation} {load : Load .linuxRV} {i : Nat}
    (e : LoadedEntry load a)
    (bound : i < (key load.actualEntry a).count) :
    BitVec.ofNat 64 ((key load.actualEntry a).count - i) ≠ 0#64 := by
  let p := key load.actualEntry a
  have lease : Leases p imageBytes.length 0 := e.leases
  have fit := lease.valid p.tableRegion (by simp)
  have enough : 2 ≤ p.stride := by rcases lease.stride with h | h <;> omega
  have dbl : p.count * 2 ≤ p.tableRegion.size := Nat.mul_le_mul_left _ enough
  have total : p.table.toNat + p.tableRegion.size ≤ 2^64 := fit
  change BitVec.ofNat 64 (p.count - i) ≠ 0#64
  intro zero
  have h := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  change p.count - i = 0 at h
  change i < p.count at bound
  omega

def slotAt (p : Public) (i : Nat) : Address := p.table + BitVec.ofNat 64 (i * p.stride)

def usedValue (a : Invocation) (s : RAMMachine) (slot : Address) : Address :=
  (mappedBytes (mapping a s) (slot + 4#64) 4).zeroExtend 64

theorem scanTest_keeps {a : Invocation} {b slot : Address} {s : RAMMachine}
    {n : Nat} {v : Address} (word : HasWord s n v)
    (not6 : xreg n ≠ .x6) (notPC : xreg n ≠ .PC) (notNext : xreg n ≠ .nextPC) :
    HasWord (scanTest b a s slot) n v :=
  regStep_keeps (skip_keeps word notPC notNext) not6 notPC notNext

theorem scannedWord (a : Invocation) (b : Address) (s : RAMMachine) (slot : Address) :
    HasWord (scanTest b a s slot) 6 (usedValue a s slot) :=
  word_set (by decide) _

theorem test_steps {a : Invocation} {load : Load .linuxRV} {s : RAMMachine} {i : Nat}
    (e : LoadedEntry load a) (head : ScanHead a load s i) (hi : i < (key load.actualEntry a).count) :
    let p := key load.actualEntry a
    let slot := slotAt p i
    Steps p.entry [event p 12, event p 16 (some (.read, slot + 4, 4))] s (scanTest p.entry a s slot) ∧
      At (a := a) load (scanTest p.entry a s slot) 20 := by
  let p := key load.actualEntry a
  let slot := slotAt p i
  let b := load.actualEntry
  let t := skipStep b 12 s
  let u := scanTest b a s slot
  have lease : Leases p imageBytes.length 0 := e.leases
  have dest : address b 12 + sign_extend (m := 64) (80 : BitVec 13) = address b 92 := by
    change b + 12#64 + 80#64 = b + 92#64
    bv_omega
  have first := one_branch e (dest := 92) head.live (by decide) (src := 11) (by decide)
    _ head.count 80 true rfl dest (by decide)
  have run0 : Steps b [event p 12] s t ∧ At (a := a) load t 16 := by
    have notZero := count_nonzero e hi
    simpa [notZero] using first
  have tSlot : HasWord t 5 slot := skip_keeps head.slot (by decide) (by decide)
  have addr : slot + sign_extend (m := 64) (4 : BitVec 12) =
      p.table + BitVec.ofNat 64 (i * p.stride + 4) := slotAddress_add p i 4
  have scope : siteRead p (slot + 4#64) 4 := by
    rw [show slot + 4#64 = p.table + BitVec.ofNat 64 (i * p.stride + 4) from addr]
    exact Or.inr (Or.inr ⟨i, hi, 4, Or.inr rfl, rfl, rfl⟩)
  have align : (slot + 4#64).toNat % 4 = 0 := by
    rw [show slot + 4#64 = p.table + BitVec.ofNat 64 (i * p.stride + 4) from addr]
    exact table_aligned4 lease i 4 (by decide)
  have run1 := one_load4 e run0.2 (by decide) slot (slot + 4#64) tSlot 4 rfl rfl scope align
  have obs : observe (address b 16) 16 t = event p 16 (some (.read, slot + 4, 4)) := by
    have R : t.regs.get? .x5 = some slot := word_seen tSlot (by decide)
    simp only [observe, event, address, reg, R, Option.getD_some]
    rfl
  rw [obs] at run1
  exact ⟨steps_append run0.1 run1.1, run1.2⟩

theorem used_zero {a : Invocation} {load : Load .linuxRV} {s : RAMMachine} {i : Nat}
    (e : LoadedEntry load a) (head : ScanHead a load s i) (hi : i < (key load.actualEntry a).count) :
    let p := key load.actualEntry a
    (usedValue a s (slotAt p i) == 0#64) =
      available (tableBytes (bytes a a.initial) p.table.toNat) p.stride i := by
  let p := key load.actualEntry a
  have lease : Leases p imageBytes.length 0 := e.leases
  have wide : 8 ≤ p.stride := by rcases lease.stride with h | h <;> omega
  have nat := slot_read_nat a a.initial p lease i 4 4 hi (by omega) (by decide)
  change (_ == 0#64) = _
  unfold available
  rw [nat]
  unfold usedValue
  rw [mapping_eq a head.mem]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    simpa [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using h
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using h

set_option maxHeartbeats 1200000 in
theorem scan_one {a : Invocation} {load : Load .linuxRV} {s : RAMMachine} {i : Nat}
    (e : LoadedEntry load a) (head : ScanHead a load s i) (hi : i < (key load.actualEntry a).count)
    (busy : let p := key load.actualEntry a
      available (tableBytes (bytes a a.initial) p.table.toNat) p.stride i = false) :
    let p := key load.actualEntry a
    ∃ t, Steps p.entry (skipTrace p i) s t ∧ ScanHead a load t (i + 1) := by
  let p := key load.actualEntry a
  let b := load.actualEntry
  let slot := slotAt p i
  let v := scanTest b a s slot
  let x := skipStep b 20 v
  let y := regStep b 24 x 5 (slot + BitVec.ofNat 64 p.stride)
  let remain := BitVec.ofNat 64 (p.count - i)
  let z := regStep b 28 y 11 (remain + sign_extend (m := 64) (-1 : BitVec 12))
  let t := jumpStep b 32 z (address b 12)
  have tested := test_steps e head hi
  have occupied : usedValue a s slot ≠ 0#64 := by
    apply beq_eq_false_iff_ne.mp
    exact (used_zero e head hi).trans busy
  have dest : address b 20 + sign_extend (m := 64) (16 : BitVec 13) = address b 36 := by
    change b + 20#64 + 16#64 = b + 36#64
    bv_omega
  have run0 : Steps b [event p 20] v x ∧ At (a := a) load x 24 := by
    have step := one_branch e (dest := 36) tested.2 (by decide) (src := 6) (by decide)
      _ (scannedWord a b s slot) 16 true rfl dest (by decide)
    simpa [occupied] using step
  have xKeep {n : Nat} {val : Address} (h : HasWord s n val)
      (n6 : xreg n ≠ .x6) (pc : xreg n ≠ .PC) (np : xreg n ≠ .nextPC) : HasWord x n val :=
    skip_keeps (scanTest_keeps h n6 pc np) pc np
  have rSlot : HasWord x 5 slot := xKeep head.slot (by decide) (by decide) (by decide)
  have rStride : HasWord x 12 (BitVec.ofNat 64 p.stride) :=
    xKeep head.stride (by decide) (by decide) (by decide)
  have run1 : Steps b [event p 24] x y ∧ At (a := a) load y 28 :=
    one_add e run0.2 (by decide) (lhs := 5) (rhs := 12) (dst := 5)
      (by decide) (by decide) (by decide) _ _ rSlot rStride rfl
  have rCount : HasWord y 11 remain := regStep_keeps
    (xKeep head.count (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have run2 : Steps b [event p 28] y z ∧ At (a := a) load z 32 :=
    one_addi e run1.2 (by decide) (src := 11) (dst := 11) (by decide) (by decide) _ rCount (-1) rfl
  have back : address b 32 + sign_extend (m := 64) (-20 : BitVec 21) = address b 12 := by
    change b + 32#64 + 18446744073709551596#64 = b + 12#64
    bv_omega
  have run3 : Steps b [event p 32] z t ∧ At (a := a) load t 12 :=
    one_jal e run2.2 (by decide) (-20) rfl back (by decide)
  have kept {n : Nat} {val : Address} (h : HasWord x n val)
      (n5 : xreg n ≠ .x5) (n11 : xreg n ≠ .x11) (pc : xreg n ≠ .PC) (np : xreg n ≠ .nextPC) :
      HasWord t n val := jump_keeps (regStep_keeps (regStep_keeps h n5 pc np) n11 pc np) pc np
  refine ⟨t, steps_append tested.1 (steps_append run0.1 (steps_append run1.1 (steps_append run2.1 run3.1))),
    run3.2, ?_, ?_, ?_, ?_, ?_, head.mem⟩
  · exact kept (xKeep head.base (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact kept (xKeep head.out (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · change HasWord t 5 (slotAt p (i + 1))
    have newSlot : slotAt p (i + 1) = slot + BitVec.ofNat 64 p.stride := by
      simp only [slotAt, slot, Nat.succ_mul, BitVec.ofNat_add, BitVec.add_assoc]
    rw [newSlot]
    exact jump_keeps (regStep_keeps (word_set (by decide) _) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  · change HasWord t 11 (BitVec.ofNat 64 (p.count - (i + 1)))
    have c : BitVec.ofNat 64 (p.count - (i + 1)) = remain + sign_extend (m := 64) (-1 : BitVec 12) := by
      have h : p.count - i = (p.count - (i + 1)) + 1 := by change i < p.count at hi; omega
      unfold remain
      rw [h, BitVec.ofNat_add]
      change _ = _ + 1#64 + 18446744073709551615#64
      bv_omega
    rw [c]
    exact jump_keeps (word_set (by decide) _) (by decide) (by decide)
  · exact kept rStride (by decide) (by decide) (by decide) (by decide)

theorem scan_prefix {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    (fuel : Nat) {i : Nat} {s : RAMMachine} (head : ScanHead a load s i)
    (enough : i + fuel ≤ (key load.actualEntry a).count)
    (prior : let p := key load.actualEntry a
      ∀ j, i ≤ j → j < i + fuel →
        available (tableBytes (bytes a a.initial) p.table.toNat) p.stride j = false) :
    let p := key load.actualEntry a
    ∃ t, Steps p.entry (scanTrace p i fuel) s t ∧ ScanHead a load t (i + fuel) := by
  induction fuel generalizing i s with
  | zero => exact ⟨s, .nil _, by simpa using head⟩
  | succ fuel ih =>
    obtain ⟨x, block, next⟩ := scan_one e head (by omega) (prior i (by omega) (by omega))
    obtain ⟨y, tail, done⟩ := ih next (by omega) (fun j lo hi => prior j (by omega) (by omega))
    exact ⟨y, steps_append block tail, by rwa [show i + (fuel + 1) = i + 1 + fuel by omega]⟩

end Quic.AllocSlot.RISCV64
