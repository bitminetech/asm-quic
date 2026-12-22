import Proofs.QuicActionARM64Memory

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def loopTrace (base pointer : Address) : Nat → List InstructionEvent
  | 0 => []
  | n + 1 => [writeAt base 15 pointer, ordinary base 16, ordinary base 17, ordinary base 18] ++
      loopTrace base (address pointer 8) n

structure CanClear (base pointer : Address) (n : Nat) (s : State) : Prop where
  bounds : (Region.mk pointer (8 * n)).Valid
  permits : ∀ j < n, s.mem.canWrite (address pointer (8 * j)) 8 = true
  apart : ∀ i < 8 * n, ∀ j < imageArm.length, address pointer i ≠ address base j

def loopState (base pointer : Address) (n : Nat) (s : State) : State :=
  let m := s.mem.write64 pointer 0
  let p := s.setMem m
  let p := p.writeReg64 (g 14) (address pointer 8)
  let p := p.writeReg64 (g 12) (BitVec.ofNat 64 (8 * n))
  let p := p.setPState (flags (BitVec.ofNat 64 (8 * (n + 1))) 8)
  place base (if n = 0 then 19 else 15) p

inductive WordStores : Memory → Memory → Prop where
  | refl (m) : WordStores m m
  | write (m v w) : WordStores m (m.write64 v w)
  | trans {m n q} : WordStores m n → WordStores n q → WordStores m q

structure LoopFrame (before after : State) : Prop where
  stores : WordStores before.mem after.mem
  context : {after with regs := before.regs, pc := before.pc, pstate := before.pstate, mem := before.mem} = before
  registers : ∀ r : BitVec 5, r ≠ 12 → r ≠ 14 → reg after r = reg before r
  raw : ∀ r : BitVec 5, r ≠ 12 → r ≠ 14 → after.regs.read r = before.regs.read r

theorem LoopFrame.refl (s : State) : LoopFrame s s := ⟨.refl _, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem LoopFrame.trans {a b c : State} (ab : LoopFrame a b) (bc : LoopFrame b c) :
    LoopFrame a c := by
  refine ⟨ab.stores.trans bc.stores, ?_, fun r h12 h14 => (bc.registers r h12 h14).trans (ab.registers r h12 h14),
    fun r h12 h14 => (bc.raw r h12 h14).trans (ab.raw r h12 h14)⟩
  have eq := congrArg (fun s : State => {s with regs := a.regs, pc := a.pc, pstate := a.pstate, mem := a.mem}) bc.context
  exact eq.trans ab.context

theorem loopUpdateFrame (base pointer : Address) (n : Nat) (s : State) :
    LoopFrame s (loopState base pointer n s) := by
  refine ⟨.write s.mem pointer 0, rfl, ?_, ?_⟩
  · intro r not12 not14
    simp only [loopState, regPlace]
    change reg (((s.setMem (s.mem.write64 pointer 0)).writeReg64 (g 14) _).writeReg64 (g 12) _) r = _
    rw [read_writeOther not12, read_writeOther not14]
    rfl
  · intro r not12 not14
    change (((s.setMem (s.mem.write64 pointer 0)).writeReg64 (g 14) _).writeReg64 (g 12) _).regs.read r = _
    rw [readGprOther not12, readGprOther not14]
    rfl

theorem loopDestination {n : Nat} (bound : 8 * (n + 1) ≤ 2^64) :
    (flags (BitVec.ofNat 64 (8*(n+1))) 8).z = decide (n = 0) := by
  change (flags (BitVec.ofNat 64 (8*(n+1))) 8).z = _
  rw [zeroFlag]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  change _ = 8#64 ↔ _
  constructor
  · intro eq
    have e := congrArg BitVec.toNat eq
    by_cases h : 8 * (n + 1) < 2^64
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at e
      omega
    · have full : 8 * (n + 1) = 2^64 := by omega
      rw [full] at e
      contradiction
  · intro eq
    subst n
    decide

theorem loopUpdate {base target pointer : Address} {n : Nat} {s : State}
    (scope : ImageScope base target) (r : Ready base s) (c : CanClear base pointer (n + 1) s)
    (pc : s.pc = site base 15) (ptr : reg s 14 = pointer)
    (count : reg s 12 = BitVec.ofNat 64 (8*(n+1))) :
    Walk base target
      [writeAt base 15 pointer, ordinary base 16, ordinary base 17, ordinary base 18] s
      (loopState base pointer n s) := by
  let s16 := place base 16 (s.setMem (s.mem.write64 pointer 0))
  let s17 := place base 17 (s16.writeReg64 (g 14) (address pointer 8))
  let s18 := place base 18 (s17.writeReg64 (g 12) (BitVec.ofNat 64 (8 * n)) |>.setPState
    (flags (BitVec.ofNat 64 (8*(n+1))) 8))
  have ready16 : Ready base s16 := ⟨r.alive, preserveImage64 r.image
    (fun i hi j hj => c.apart i (by omega) j hj) 0⟩
  have ptr' : reg s 14#5 = pointer := ptr
  have q16 : s.mem.canWrite (reg s 14#5 + 0#64) 8 = true := by
    rw [ptr', BitVec.add_zero]
    simpa [address0] using c.permits 0 (Nat.zero_lt_succ n)
  have p15 := stepStore (i := ⟨15, by decide⟩) (src := .xzr) (off := 0#64) (dst := 14)
    rfl scope r pc q16
  have p15' : Walk base target [writeAt base 15 pointer] s s16 := by
    simp only [BitVec.add_zero, ptr] at p15
    exact p15
  have p16 := stepBump (i := ⟨16, by decide⟩) (d := 14) (a := 14) (b := 8) rfl scope ready16 rfl
  have p16' : Walk base target [ordinary base 16] s16 s17 := by
    have pt : reg s16 14 = pointer := ptr
    rw [pt] at p16
    exact p16
  have ready17 : Ready base s17 := ⟨ready16.alive, ready16.image⟩
  have p17 := stepReduce (i := ⟨17, by decide⟩) (r := 12) (b := 8) rfl scope ready17 rfl
  have r12 : reg s17 12 = reg s 12 := by
    simp (disch := decide) only [s17, s16, regPlace, read_writeOther]
    rfl
  have remains : BitVec.ofNat 64 (8*(n+1)) - 8#64 = BitVec.ofNat 64 (8*n) := by
    have eq : 8*(n+1) = 8*n + 8 := by omega
    rw [eq, BitVec.ofNat_add]
    bv_omega
  have p17' : Walk base target [ordinary base 17] s17 s18 := by
    change Walk base target [ordinary base 17] s17
      (place base 18 ((s17.writeReg64 (g 12) (BitVec.ofNat 64 (8*n))).setPState _))
    change Walk base target [ordinary base 17] s17
      (place base 18 ((s17.writeReg64 (g 12) (reg s17 12 - 8#64)).setPState
        (flags (reg s17 12) 8#64))) at p17
    rwa [r12, count, remains] at p17
  have ready18 : Ready base s18 := ⟨ready16.alive, ready16.image⟩
  have zflag : s18.pstate.z = decide (n = 0) :=
    loopDestination (by have h := c.bounds; change pointer.toNat + 8*(n+1) ≤ 2^64 at h; omega)
  have p18 := stepCond (i := ⟨18, by decide⟩) (cond := .NE) (off := -12) (s := s18)
    (if n = 0 then 19 else 15) rfl scope ready18 rfl (by
      by_cases zero : n = 0
      · simp [ConditionHolds, zflag, zero]
      · have z : s18.pstate.z = false := by simp [zflag, zero]
        simp only [ConditionHolds, z, Bool.not_false, if_true, if_neg zero, pcPlace]
        simp [s18, site, address, BitVec.add_assoc])
  exact p15'.append (p16'.append (p17'.append p18))

theorem loop {base target pointer : Address} {n : Nat} {s : State}
    (scope : ImageScope base target) (r : Ready base s) (c : CanClear base pointer n s)
    (pc : s.pc = site base (if n = 0 then 19 else 15)) (ptr : reg s 14 = pointer)
    (count : reg s 12 = BitVec.ofNat 64 (8*n)) :
    ∃ t, Walk base target (loopTrace base pointer n) s t ∧ t.pc = site base 19 ∧
      Ready base t ∧ LoopFrame s t ∧
      (∀ a w, t.mem.canWrite a w = s.mem.canWrite a w) ∧
      t.mem.read8 = clear s.mem.read8 pointer (8*n) ∧
      (∀ a, (∀ i < 8*n, a ≠ address pointer i) → t.mem.cells a = s.mem.cells a) := by
  induction n generalizing s pointer with
  | zero =>
    exact ⟨s, .done _, pc, r, .refl s, fun _ _ => rfl, by simp [clearZero], fun _ _ => rfl⟩
  | succ n ih =>
    let u := loopState base pointer n s
    have first := loopUpdate scope r c (by simpa using pc) ptr count
    have ap : ∀ i < 8, ∀ j < imageArm.length, address pointer i ≠ address base j :=
      fun i hi j hj => c.apart i (by omega) j hj
    have ur : Ready base u := ⟨r.alive, preserveImage64 r.image ap 0⟩
    have hbound := c.bounds
    change pointer.toNat + 8 * (n+1) ≤ 2^64 at hbound
    have uc : CanClear base (address pointer 8) n u := by
      refine ⟨?_, ?_, ?_⟩
      · change (address pointer 8).toNat + 8*n ≤ 2^64
        by_cases h : 0 < n
        · rw [addressNat (by omega : pointer.toNat + 8 < 2^64)]
          omega
        · have nzero : n = 0 := by omega
          have bound := (address pointer 8).isLt
          omega
      · intro j hj
        change (s.mem.write64 pointer 0).canWrite (address (address pointer 8) (8*j)) 8 = true
        rw [canWrite64, address_assoc, show 8 + 8*j = 8*(j+1) by omega]
        exact c.permits (j+1) (by omega)
      · intro i hi j hj
        rw [address_assoc]
        exact c.apart (8+i) (by omega) j hj
    have up : reg u 14 = address pointer 8 := by
      simp (disch := decide) only [u, loopState, regPlace]
      change reg (((s.setMem _).writeReg64 (g 14) _).writeReg64 (g 12) _) 14 = _
      rw [read_writeOther (by decide : (14 : BitVec 5) ≠ 12), read_writeSame (by decide : (14 : BitVec 5) ≠ 31)]
    have un : reg u 12 = BitVec.ofNat 64 (8*n) := by
      simp only [u, loopState, regPlace]
      change reg (((s.setMem _).writeReg64 (g 14) _).writeReg64 (g 12) _) 12 = _
      exact read_writeSame (by decide : (12 : BitVec 5) ≠ 31)
    obtain ⟨t, tail, pc', ready, frame, permits, read, cells⟩ := ih ur uc rfl up un
    refine ⟨t, first.append tail, pc', ready, (loopUpdateFrame _ _ _ _).trans frame,
      fun a w => (permits a w).trans (canWrite64 _ _ _ _ _), ?_, ?_⟩
    case refine_2 =>
      intro a away
      have rest : ∀ i < 8*n, a ≠ address (address pointer 8) i := by
        intro i hi
        rw [address_assoc]
        exact away _ (by omega)
      exact (cells a rest).trans (cellsOther s.mem pointer 0 a (fun i hi => away i (by omega)))
    rw [read]
    change clear (s.mem.write64 pointer 0).read8 _ _ = _
    have valid : (Region.mk pointer 8).Valid := by
      change pointer.toNat + 8 ≤ 2^64
      omega
    rw [byteWrite64 _ _ _ valid, clearStep _ _ _ (by omega), show 8 + 8*n = 8*(n+1) by omega]

end Quic.Action.ARM64
