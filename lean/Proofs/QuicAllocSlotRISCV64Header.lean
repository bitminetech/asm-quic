import Proofs.QuicAllocSlotRISCV64Scan

noncomputable section
namespace Quic.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

def genValue (a : Invocation) (s : RAMMachine) (slot : Address) : Address :=
  (mappedBytes (mapping a s) slot 4).zeroExtend 64

def increment (v : Address) : Address := BitVec.signExtend 64 ((v + 1).truncate 32)

def header (a : Invocation) (s : RAMMachine) (slot : Address) : RAMMachine :=
  patch (patch s (a.physical slot) 4 ((increment (genValue a s slot)).setWidth 32))
    (a.physical (slot + 4#64)) 4 1

def headerTrace (p : Public) (slot : Address) : List Event :=
  [event p 12, event p 16 (some (.read, slot + 4, 4)), event p 20,
   event p 36 (some (.read, slot, 4)), event p 40, event p 44 (some (.write, slot, 4)),
   event p 48, event p 52 (some (.write, slot + 4, 4))]

structure BodyRegs (p : Public) (s : RAMMachine) (slot : Address) : Prop where
  base : HasWord s 10 p.table
  slot : HasWord s 5 slot
  out : HasWord s 13 p.output

theorem BodyRegs.reg_step {p : Public} {s : RAMMachine} {slot b v : Address} {off n : Nat}
    (h : BodyRegs p s slot) (n10 : .x10 ≠ xreg n) (n5 : .x5 ≠ xreg n) (n13 : .x13 ≠ xreg n) :
    BodyRegs p (regStep b off s n v) slot :=
  ⟨regStep_keeps h.base n10 (by decide) (by decide),
    regStep_keeps h.slot n5 (by decide) (by decide),
    regStep_keeps h.out n13 (by decide) (by decide)⟩

theorem BodyRegs.jump_step {p : Public} {s : RAMMachine} {slot b dest : Address} {off : Nat}
    (h : BodyRegs p s slot) : BodyRegs p (jumpStep b off s dest) slot :=
  ⟨jump_keeps h.base (by decide) (by decide), jump_keeps h.slot (by decide) (by decide),
    jump_keeps h.out (by decide) (by decide)⟩

theorem BodyRegs.skip_step {p : Public} {s : RAMMachine} {slot b : Address} {off : Nat}
    (h : BodyRegs p s slot) : BodyRegs p (skipStep b off s) slot :=
  ⟨skip_keeps h.base (by decide) (by decide), skip_keeps h.slot (by decide) (by decide),
    skip_keeps h.out (by decide) (by decide)⟩

theorem BodyRegs.store_step {p : Public} {s : RAMMachine} {slot b dest : Address} {off w : Nat}
    {data : BitVec (8*w)} (h : BodyRegs p s slot) :
    BodyRegs p (storeStep b off s dest w data) slot :=
  ⟨store_keeps h.base (by decide) (by decide), store_keeps h.slot (by decide) (by decide),
    store_keeps h.out (by decide) (by decide)⟩

theorem patch_mem_congr {s t : RAMMachine} (h : s.mem = t.mem) (p : Address) (w : Nat) (v : BitVec (8*w)) :
    (patch s p w v).mem = (patch t p w v).mem := by
  have fold (l : List Nat) (s t : RAMMachine) (h : s.mem = t.mem) :
      (l.foldl (fun q i => patchRAM q (p+BitVec.ofNat 64 i) ((v >>> (8 * i)).setWidth 8)) s).mem =
      (l.foldl (fun q i => patchRAM q (p+BitVec.ofNat 64 i) ((v >>> (8 * i)).setWidth 8)) t).mem := by
    induction l generalizing s t with
    | nil => exact h
    | cons i rest ih => exact ih _ _ (by simp only [patchRAM, h])
  exact fold _ _ _ h

set_option maxHeartbeats 2000000 in
theorem write_header {a : Invocation} {load : Load .linuxRV} {s : RAMMachine} {i : Nat}
    (e : LoadedEntry load a) (head : ScanHead a load s i) (hi : i < (key load.actualEntry a).count)
    (free : let p := key load.actualEntry a
      available (tableBytes (bytes a a.initial) p.table.toNat) p.stride i = true) :
    let p := key load.actualEntry a
    let slot := slotAt p i
    ∃ t, Steps p.entry (headerTrace p slot) s t ∧ At (a := a) load t 56 ∧
      BodyRegs p t slot ∧ HasWord t 12 (BitVec.ofNat 64 p.stride) ∧
      t.mem = (header a a.initial slot).mem := by
  let p := key load.actualEntry a
  let b := load.actualEntry
  let slot := slotAt p i
  let q := scanTest b a s slot
  let f := jumpStep b 20 q (address b 36)
  let z := genValue a a.initial slot
  let g := regStep b 36 f 6 z
  let n := regStep b 40 g 6 (increment z)
  let u := storeStep b 44 n (a.physical slot) 4 ((increment z).setWidth 32)
  let j := regStep b 48 u 6 1
  let t := storeStep b 52 j (a.physical (slot + 4#64)) 4 1
  have tested := test_steps e head hi
  have eqZero : usedValue a s slot = 0#64 := beq_iff_eq.mp ((used_zero e head hi).trans free)
  have dest : address b 20 + sign_extend (m := 64) (16 : BitVec 13) = address b 36 := by
    change b + 20#64 + 16#64 = b + 36#64
    bv_omega
  have r0 : Steps b [event p 20] q f ∧ At (a := a) load f 36 := by
    have step := one_branch e (dest := 36) tested.2 (by decide) (src := 6) (by decide)
      _ (scannedWord a b s slot) 16 true rfl dest (by decide)
    simpa [eqZero] using step
  have fKeep {n : Nat} {v : Address} (h : HasWord s n v)
      (n6 : xreg n ≠ .x6) (pc : xreg n ≠ .PC) (np : xreg n ≠ .nextPC) : HasWord f n v :=
    jump_keeps (scanTest_keeps h n6 pc np) pc np
  have fRegs : BodyRegs p f slot :=
    ⟨fKeep head.base (by decide) (by decide) (by decide),
      fKeep head.slot (by decide) (by decide) (by decide), fKeep head.out (by decide) (by decide) (by decide)⟩
  have fStride : HasWord f 12 (BitVec.ofNat 64 p.stride) :=
    fKeep head.stride (by decide) (by decide) (by decide)
  have memF : f.mem = a.initial.mem := head.mem
  have slotEq : p.table + BitVec.ofNat 64 (i * p.stride + 0) = slot := by rw [Nat.add_zero]; rfl
  have scope : siteRead p slot 4 := Or.inr (Or.inr ⟨i, hi, 0, Or.inl rfl, rfl, slotEq.symm⟩)
  have aligned : slot.toNat % 4 = 0 := by
    rw [← slotEq]
    exact table_aligned4 e.leases i 0 (by decide)
  have r1 : Steps b [event p 36 (some (.read, slot, 4))] f g ∧ At (a := a) load g 40 := by
    have read := one_load4 e r0.2 (by decide) slot slot fRegs.slot 0 rfl
      (show slot + 0#64 = slot by simp) scope aligned
    have observation : observe (address b 36) 36 f = event p 36 (some (.read, slot, 4)) := by
      have eq : f.regs.get? .x5 = some slot := word_seen fRegs.slot (by decide)
      simp only [observe, event, address, reg, eq, Option.getD_some]
      rfl
    rw [observation, mapping_eq a memF] at read
    exact read
  have r2 : Steps b [event p 40] g n ∧ At (a := a) load n 44 := by
    apply one_reg e r1.2 (by decide) (by decide)
    exact addiw _ z (stage_reads _ _ 6 z (by decide) (word_set (by decide) _))
  have nRegs : BodyRegs p n slot := (fRegs.reg_step (by decide) (by decide) (by decide)).reg_step
    (by decide) (by decide) (by decide)
  have strideSupport : supportedStride p.stride := e.leases.stride
  have strideWords := supportedStride_words strideSupport
  have h0 : siteWrite p slot 4 :=
    Or.inr ⟨i, hi, 0, by omega, ⟨0, Or.inl rfl, rfl, slotEq.symm⟩⟩
  have r3 := one_store4 e r2.2 (by decide) (base := 5) (src := 6) (by decide) (by decide)
    slot (increment z) slot nRegs.slot (word_set (by decide) _) 0 rfl
    (show slot + 0#64 = slot by simp) h0 aligned
  have r4 : Steps b [event p 48] u j ∧ At (a := a) load j 52 :=
    one_addi e r3.2 (by decide) (src := 0) (dst := 6) (by decide) (by decide) 0 rfl 1 rfl
  have jRegs : BodyRegs p j slot := nRegs.store_step.reg_step (by decide) (by decide) (by decide)
  have addr : slot + 4#64 = p.table + BitVec.ofNat 64 (i * p.stride + 4) := slotAddress_add p i 4
  have h4 : siteWrite p (slot + 4#64) 4 :=
    Or.inr ⟨i, hi, 0, by omega, ⟨4, Or.inr rfl, rfl, addr⟩⟩
  have al4 : (slot + 4#64).toNat % 4 = 0 := by
    rw [addr]
    exact table_aligned4 e.leases i 4 (by decide)
  have r5 := one_store4 e r4.2 (by decide) (base := 5) (src := 6) (by decide) (by decide)
    slot 1 (slot + 4#64) jRegs.slot (word_set (by decide) _) 4 rfl rfl h4 al4
  have o3 : observe (address b 44) 44 n = event p 44 (some (.write, slot, 4)) := by
    have eq : n.regs.get? .x5 = some slot := word_seen nRegs.slot (by decide)
    simp only [observe, event, address, reg, eq, Option.getD_some]
    rfl
  have o5 : observe (address b 52) 52 j = event p 52 (some (.write, slot + 4, 4)) := by
    have eq : j.regs.get? .x5 = some slot := word_seen jRegs.slot (by decide)
    simp only [observe, event, address, reg, eq, Option.getD_some]
    rfl
  rw [o3] at r3
  rw [o5] at r5
  have r : Steps b (headerTrace p slot) s t :=
    steps_append tested.1 (steps_append r0.1 (steps_append r1.1 (steps_append r2.1
      (steps_append r3.1 (steps_append r4.1 r5.1)))))
  refine ⟨t, r, r5.2, jRegs.store_step, ?_, ?_⟩
  · exact store_keeps (regStep_keeps (store_keeps (regStep_keeps
      (regStep_keeps fStride (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  · change (patch u (a.physical (slot+4#64)) 4 1).mem = _
    exact patch_mem_congr (patch_mem_congr head.mem _ 4 _) _ 4 _

end Quic.AllocSlot.RISCV64
