import Models.QuicDetectLossLinkedX86_64
import Proofs.QuicDetectLossArithmetic

namespace Quic.DetectLoss.X86_64.Linked

open X86
open Expected (MachineEvent Word)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem fetchAt (base : Word) (s : Cpu) (off : Nat) (i : Instr)
    (small : off < 2^64) (pc : s.rip = base + BitVec.ofNat 64 off)
    (loaded : memoryImage base s.mem = LinkedArtifact.x86Image)
    (decoded : decode (LinkedArtifact.x86Image.drop off) = some i) :
    fetch base s = some i := by
  rw [fetch, loaded, pc]
  have cancel : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem fetchedAppend {base : Word} {s a t : Cpu} {before after : List MachineEvent}
    (first : Fetched base s before a) (rest : Fetched base a after t) :
    Fetched base s (before ++ after) t := by
  induction first with
  | done => exact rest
  | next live decoded next ih =>
    rw [List.append_assoc]
    exact .next live decoded (ih rest)

private theorem comparisonCarry (a b : Word) (flags : Flags) :
    (Flags.sub .q a b flags).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval]

theorem writeN_frame (memory : Mem) (site value address : Word) (n : Nat)
    (outside : ∀ i, i < n → address ≠ site + BitVec.ofNat 64 i) :
    (memory.writeN site value n).read address = memory.read address := by
  induction n generalizing memory site value with
  | zero => rfl
  | succ n ih =>
    have head : address ≠ site := by simpa using outside 0 (by omega)
    simp only [Mem.writeN]
    rw [ih _ _ _]
    · exact Mem.read_write_ne _ _ _ _ head
    · intro i hi
      rw [BitVec.add_assoc]
      change address ≠ site + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
      rw [← BitVec.ofNat_add]
      exact outside _ (by omega)

def ImageApart (base site : Word) (size : Nat) : Prop :=
  ∀ i, i < LinkedArtifact.x86Image.length → ∀ j, j < size →
    base + BitVec.ofNat 64 i ≠ site + BitVec.ofNat 64 j

theorem write64_preserves_image (base : Word) (memory : Mem) (site value : Word)
    (loaded : memoryImage base memory = LinkedArtifact.x86Image)
    (apart : ImageApart base site 8) :
    memoryImage base (memory.writeSize .q site value) = LinkedArtifact.x86Image := by
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [show (memory.writeSize .q site value).read (base + BitVec.ofNat 64 i) =
    memory.read (base + BitVec.ofNat 64 i) from
      writeN_frame memory site value _ 8 (apart i (List.mem_range.mp member))]

/-- The linked count gate loads the occupied-ring index and dispatches at
exhaustion without touching memory. -/
theorem ring_count_gate (base : Word) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 291)
    (loaded : memoryImage base s.mem = LinkedArtifact.x86Image)
    (dispatchCanonical : canonical (base + 636) = true) :
    let index := s.mem.readSize .q (s.regs.rsp + 8)
    let count := s.mem.readSize .q (s.regs.rbx + 2216)
    ∃ t, Fetched base s
      [.fetch (base + 291) 5, .read (s.regs.rsp + 8) 8,
        .fetch (base + 296) 7, .read (s.regs.rbx + 2216) 8, .fetch (base + 303) 6] t ∧
      t.rip = (if count.toNat ≤ index.toNat then base + 636 else base + 309) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = { s.regs with rdi := index } := by
  let index := s.mem.readSize .q (s.regs.rsp + 8)
  let count := s.mem.readSize .q (s.regs.rbx + 2216)
  let a : Cpu := { s with rip := base + 296, regs := { s.regs with rdi := index } }
  let b : Cpu := { a with rip := base + 303, flags := Flags.sub .q index count s.flags }
  let t : Cpu := { b with rip := if count.toNat ≤ index.toNat then base + 636 else base + 309 }
  let load : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 8 }), 5⟩
  let compare : Instr := ⟨.bin .cmp .q (.reg .rdi) (.mem { base := some .rbx, disp := 2216 }), 7⟩
  let jump : Instr := ⟨.jcc .ae 327, 6⟩
  have f0 := fetchAt base s 291 load (by decide) pc loaded (by decide +kernel)
  have f1 := fetchAt base a 296 compare (by decide) rfl loaded (by decide +kernel)
  have f2 := fetchAt base b 303 jump (by decide) rfl loaded (by decide +kernel)
  have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have e0 : step load s = a := by
    simp [load, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
      Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, ones, index, BitVec.add_assoc]
  have e1 : step compare a = b := by
    simp [compare, a, b, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get,
      Value.trunc, Size.mask, ones, count, BitVec.add_assoc]
  have e2 : step jump b = t := by
    have bLive : b.ms = none := live
    have cf : b.flags.cf = decide (index.toNat < count.toNat) := comparisonCarry _ _ _
    have target : b.rip + 6#64 + 327#64 = base + 636#64 := by
      change base + 303 + 6 + 327 = _
      bv_omega
    by_cases done : count.toNat ≤ index.toNat
    · have branch : Cc.eval .ae b.flags = true := by simp [Cc.eval, cf, Nat.not_lt.mpr done]
      simp [jump, step, Cpu.stopped, bLive, Op.lockIllegal, branch, Cpu.setRipChecked, t, done]
      rw [target, show canonical (base + 636#64) = true from dispatchCanonical, if_pos rfl]
    · have branch : Cc.eval .ae b.flags = false := by simp [Cc.eval, cf, Nat.lt_of_not_ge done]
      simp [jump, step, Cpu.stopped, bLive, Op.lockIllegal, branch, Cpu.setRip, t, b, a, live, done, BitVec.add_assoc]
  have run2 : Fetched base b (X86_64.observe b jump ++ []) t := .next live f2 (by rw [e2]; exact .done t)
  have run1 : Fetched base a (X86_64.observe a compare ++ (X86_64.observe b jump ++ [])) t :=
    .next live f1 (by rw [e1]; exact run2)
  have run : Fetched base s (X86_64.observe s load ++
      (X86_64.observe a compare ++ (X86_64.observe b jump ++ []))) t :=
    .next live f0 (by rw [e0]; exact run1)
  exact ⟨t, by simpa [X86_64.observe, pc, load, compare, jump, Ea.addr, Ea.offset, Regs.get, a, b] using run,
    rfl, live, rfl, rfl⟩

/-- The exact x86 pending-deadline guard sends arithmetic overflow back to the scan. -/
theorem pending_guard (base : Word) (s : Cpu)
    (live : s.ms = none)
    (pc : s.rip = base + 417)
    (loaded : memoryImage base s.mem = LinkedArtifact.x86Image)
    (back : canonical (base + 291) = true) :
    ∃ t, Fetched base s [.fetch (base + 417) 3, .fetch (base + 420) 6] t ∧
      t.rip = (if 2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat then base + 291 else base + 426) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = { s.regs with r8 := s.regs.r8 + s.regs.r13 } := by
  let a : Cpu := { s with
    rip := base + 420
    flags := Flags.add .q s.regs.r8 s.regs.r13 s.flags
    regs := { s.regs with r8 := s.regs.r8 + s.regs.r13 } }
  let t : Cpu := { a with rip := if 2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat
                      then base + 291 else base + 426 }
  let iadd : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r13), 3⟩
  let ijb : Instr := ⟨.jcc .b (-135), 6⟩
  have fadd : fetch base s = some iadd :=
    fetchAt base s 417 iadd (by decide) pc loaded (by decide +kernel)
  have fjb : fetch base a = some ijb :=
    fetchAt base a 420 ijb (by decide) rfl loaded (by decide +kernel)
  have executeAdd : step iadd s = a := by
    have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
    simp [iadd, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Flags.addResult, Size.mask,
      ones, BitVec.add_assoc]
  have cf : a.flags.cf = decide (2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat) := by
    simp [a, Flags.add, Flags.addCF, Value.uval, Size.bits]
  have executeJump : step ijb a = t := by
    have aLive : a.ms = none := live
    have target : a.rip + 6 + (-135 : Word) = base + 291 := by
      change base + 420 + 6 + (-135 : Word) = _
      bv_omega
    by_cases h : 2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat
    · have test : Cc.eval .b a.flags = true := by simp [Cc.eval, cf, h]
      simp [ijb, step, Cpu.stopped, aLive, Op.lockIllegal, test, Cpu.setRipChecked, t, h]
      have normalized : a.rip + 6#64 + 18446744073709551481#64 = base + 291#64 := target
      rw [normalized, show canonical (base + 291#64) = true from back, if_pos rfl]
    · have test : Cc.eval .b a.flags = false := by simp [Cc.eval, cf, h]
      simp [ijb, step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip, t, a, h, BitVec.add_assoc]
  have tail : Fetched base a (observe a ijb ++ []) t :=
    Fetched.next live fjb (by rw [executeJump]; exact .done t)
  have fetched : Fetched base s (observe s iadd ++ (observe a ijb ++ [])) t :=
    Fetched.next live fadd (by rw [executeAdd]; exact tail)
  exact ⟨t, by simpa [observe, a, iadd, ijb, pc] using fetched, rfl, live, rfl, rfl⟩


/-- Select the minimal pending timer and return to the real ring scan head. -/
theorem pending_commit (base : Word) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 426)
    (loaded : memoryImage base s.mem = LinkedArtifact.x86Image)
    (scanCanonical : canonical (base + 291) = true)
    (separate : ImageApart base (s.regs.r12 + 56) 8) :
    let address := s.regs.r12 + 56
    let old := s.mem.readSize .q address
    let replace := s.regs.r8.toNat < old.toNat
    ∃ t, Fetched base s
      ([.fetch (base + 426) 5, .read address 8, .fetch (base + 431) 6] ++
        if replace then [.fetch (base + 437) 5, .write address 8, .fetch (base + 442) 5] else []) t ∧
      t.rip = base + 291 ∧ t.ms = none ∧ t.regs = s.regs ∧
      t.mem = (if replace then s.mem.writeSize .q address s.regs.r8 else s.mem) ∧
      memoryImage base t.mem = LinkedArtifact.x86Image := by
  let address := s.regs.r12 + 56
  let old := s.mem.readSize .q address
  let replace := s.regs.r8.toNat < old.toNat
  let a : Cpu := { s with rip := base + 431, flags := Flags.sub .q s.regs.r8 old s.flags }
  let cmp : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .r12, disp := 56 }), 5⟩
  let guard : Instr := ⟨.jcc .ae (-146), 6⟩
  let store : Instr := ⟨.mov .q (.mem { base := some .r12, disp := 56 }) (.reg .r8), 5⟩
  let jump : Instr := ⟨.jmp (.rel (-156)), 5⟩
  have f0 := fetchAt base s 426 cmp (by decide) pc loaded (by decide +kernel)
  have f1 := fetchAt base a 431 guard (by decide) rfl loaded (by decide +kernel)
  have aLive : a.ms = none := live
  have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have e0 : step cmp s = a := by
    simp [cmp, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Value.trunc, Size.mask, ones, old, address, BitVec.add_assoc]
  have cf : a.flags.cf = decide replace := comparisonCarry _ _ _
  by_cases lower : replace
  · let b : Cpu := { a with rip := base + 437 }
    let c : Cpu := { b with rip := base + 442, mem := s.mem.writeSize .q address s.regs.r8 }
    let t : Cpu := { c with rip := base + 291 }
    have branch : Cc.eval .ae a.flags = false := by simp [Cc.eval, cf, lower]
    have e1 : step guard a = b := by
      simp [guard, branch, a, b, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, BitVec.add_assoc]
    have e2 : step store b = c := by
      simp [store, a, b, c, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr,
        Ea.offset, Value.trunc, Size.mask, ones, address, BitVec.add_assoc]
    have newImage := write64_preserves_image base s.mem address s.regs.r8 loaded separate
    have e3 : step jump c = t := by
      have dest : c.rip + 5#64 + (-156 : Word) = base + 291#64 := by
        change base + 442 + 5 + (-156 : Word) = _
        bv_omega
      have cLive : c.ms = none := live
      simp [jump, step, Cpu.stopped, cLive, Op.lockIllegal, Cpu.setRipChecked, t]
      rw [show c.rip + 5#64 + 18446744073709551460#64 = _ from dest,
        show canonical (base + 291#64) = true from scanCanonical, if_pos rfl]
    have f2 := fetchAt base b 437 store (by decide) rfl loaded (by decide +kernel)
    have f3 := fetchAt base c 442 jump (by decide) rfl newImage (by decide +kernel)
    have r3 : Fetched base c (X86_64.observe c jump ++ []) t := .next live f3 (by rw [e3]; exact .done t)
    have r2 : Fetched base b (X86_64.observe b store ++ (X86_64.observe c jump ++ [])) t :=
      .next live f2 (by rw [e2]; exact r3)
    have r1 : Fetched base a (X86_64.observe a guard ++
        (X86_64.observe b store ++ (X86_64.observe c jump ++ []))) t :=
      .next live f1 (by rw [e1]; exact r2)
    have r0 : Fetched base s (X86_64.observe s cmp ++
        (X86_64.observe a guard ++ (X86_64.observe b store ++ (X86_64.observe c jump ++ [])))) t :=
      .next live f0 (by rw [e0]; exact r1)
    refine ⟨t, ?_, rfl, live, rfl, ?_, newImage⟩
    · have selected : s.regs.r8.toNat < (s.mem.readSize .q (s.regs.r12 + 56#64)).toNat := lower
      simpa [X86_64.observe, pc, cmp, guard, store, jump, address, a, b, c, Ea.addr, Ea.offset,
        Regs.get, selected] using r0
    · exact (if_pos lower).symm
  · let t : Cpu := { a with rip := base + 291 }
    have branch : Cc.eval .ae a.flags = true := by simp [Cc.eval, cf, lower]
    have e1 : step guard a = t := by
      have dest : a.rip + 6#64 + (-146 : Word) = base + 291#64 := by
        change base + 431 + 6 + (-146 : Word) = _
        bv_omega
      simp [guard, step, Cpu.stopped, aLive, Op.lockIllegal, branch, Cpu.setRipChecked, t]
      rw [show a.rip + 6#64 + 18446744073709551470#64 = _ from dest,
        show canonical (base + 291#64) = true from scanCanonical, if_pos rfl]
    have r1 : Fetched base a (X86_64.observe a guard ++ []) t := .next live f1 (by rw [e1]; exact .done t)
    have r0 : Fetched base s (X86_64.observe s cmp ++ (X86_64.observe a guard ++ [])) t :=
      .next live f0 (by rw [e0]; exact r1)
    refine ⟨t, ?_, rfl, live, rfl, ?_, loaded⟩
    · have selected : ¬ s.regs.r8.toNat < (s.mem.readSize .q (s.regs.r12 + 56#64)).toNat := lower
      simpa [X86_64.observe, pc, cmp, guard, address, a, Ea.addr, Ea.offset, Regs.get, selected] using r0
    · exact (if_neg lower).symm

end Quic.DetectLoss.X86_64.Linked
