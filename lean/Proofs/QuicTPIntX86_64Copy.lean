import Expected.QuicTPIntX86_64Copy
import X86.Theorems

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def repMove : Instr := ⟨.repstrop .rep .movs .b, 2⟩

private theorem advance (base : Val) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem shift (base : Val) (i : Nat) :
    address (base+1) i = address base (i+1) := by
  rw [Nat.add_comm]
  exact advance base 1 i

private theorem fetchRep (base : Val) (off : Nat) (s : Cpu)
    (h : off ∈ byteCopySites) (pc : s.rip = address base off)
    (image : memoryImage base s.mem = bytes) :
    fetch base s = some (.instruction repMove) := by
  have sites : off = 110 ∨ off = 186 ∨ off = 260 ∨ off = 296 := by
    simpa [byteCopySites] using h
  have bounded : off < 2^64 := by rcases sites with rfl | rfl | rfl | rfl <;> decide
  have delta : address base off - base = BitVec.ofNat 64 off := by unfold address; bv_omega
  unfold fetch
  rw [pc, image, delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
private theorem repeatStep (s : Cpu) (live : s.ms = none) (df : s.flags.df = false)
    (nonzero : s.regs.rcx ≠ 0) :
    step repMove s = { s with
      regs := { s.regs with rcx := s.regs.rcx - 1, rsi := s.regs.rsi + 1, rdi := s.regs.rdi + 1 }
      mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi) } := by
  have applies : repApplies .rep .movs = true := by decide
  have nz : s.regs.rcx ≠ 0#64 := nonzero
  simp [repMove, step, Cpu.stopped, live, df, nz, beq_iff_eq, Op.lockIllegal,
    applies, RepPrefix.terminates, stringIter, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView, Size.bytes,
    Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN]


theorem byte_copy_equal : ByteCopyExpected := by
  intro base off n
  induction n with
  | zero =>
    intro s site pc live _ image _ zero _ _
    let t := {s with rip := address base (off+2)}
    have exec : step repMove s = t := by
      have h : step repMove s = {s with rip := address s.rip 2} := by
        apply step_repstrop_rcx_zero
        · exact live
        · rfl
        · exact zero
      rw [h,pc,advance]
    refine ⟨t, ?_, rfl, live, rfl, ?_, by omega, fun _ _ => rfl⟩
    · rw [List.replicate_succ, ← pc]
      exact .next live (fetchRep base off s site pc image) (exec.symm ▸ .done t)
    · simp only [t, address, BitVec.add_zero]
      exact congrArg (fun k : Val => {s.regs with rcx := k}) zero
  | succ n ih =>
    intro s site pc live df image bounded count apartCode apartInput
    have nz : s.regs.rcx ≠ 0 := by
      intro h
      have k := congrArg BitVec.toNat (count.symm.trans h)
      change (n+1) % 2^64 = 0 at k
      rw [Nat.mod_eq_of_lt bounded] at k
      omega
    let a := {s with
      regs := {s.regs with rcx := BitVec.ofNat 64 n, rsi := s.regs.rsi+1, rdi := s.regs.rdi+1}
      mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi) }
    have astep : step repMove s = a := by
      rw [repeatStep s live df nz]
      have count' : s.regs.rcx - 1#64 = BitVec.ofNat 64 n := by rw [count, BitVec.ofNat_add]; bv_omega
      exact congrArg (fun k : Val => {a with regs := {a.regs with rcx := k}}) count'
    have aimage : memoryImage base a.mem = bytes := by
      rw [← image]
      unfold memoryImage
      apply List.map_congr_left
      intro i hi
      apply congrArg UInt8.ofBitVec
      apply Mem.read_write_ne
      have h := apartCode i (List.mem_range.mp hi) 0 (by omega)
      simpa [address] using h
    have code : apart base 318 a.regs.rdi n := by
      intro i hi j hj
      change address base i ≠ address (s.regs.rdi+1) j
      rw [shift]
      exact apartCode i hi _ (by omega)
    have src : apart a.regs.rsi n a.regs.rdi n := by
      intro i hi j hj
      change address (s.regs.rsi+1) i ≠ address (s.regs.rdi+1) j
      rw [shift,shift]
      exact apartInput _ (by omega) _ (by omega)
    obtain ⟨t, exec, finalPC, running, flags, regs, copied, frame⟩ :=
      ih a site pc live df aimage (by omega) rfl code src
    refine ⟨t, ?_, finalPC, running, flags, ?_, ?_, ?_⟩
    · rw [List.replicate_succ]
      have chain := Fetched.next live (fetchRep base off s site pc image) (astep.symm ▸ exec)
      rwa [pc] at chain
    · rw [regs]
      change {a.regs with rsi := address (s.regs.rsi+1) n, rdi := address (s.regs.rdi+1) n, rcx := 0} = _
      rw [shift,shift]
    · intro i hi
      cases i with
      | zero =>
        have room : ∀ j < n, s.regs.rdi ≠ address a.regs.rdi j := by
          intro j hj eq
          change s.regs.rdi = address (s.regs.rdi+1) j at eq
          rw [shift] at eq
          have offEq : (0 : Val) = BitVec.ofNat 64 (j+1) := by
            unfold address at eq
            exact (BitVec.add_right_inj s.regs.rdi).mp ((BitVec.add_zero s.regs.rdi).trans eq)
          have m := congrArg BitVec.toNat offEq
          change 0 = (j+1) % 2^64 at m
          rw [Nat.mod_eq_of_lt (show j+1 < 2^64 by omega)] at m
          omega
        simp only [address, BitVec.add_zero]
        rw [frame _ room]
        exact Mem.read_write_same _ _ _
      | succ i =>
        have put := copied i (by omega)
        change t.mem.read (address (s.regs.rdi+1) i) = a.mem.read (address (s.regs.rsi+1) i) at put
        rw [shift,shift] at put
        rw [put]
        apply Mem.read_write_ne
        exact fun eq => apartInput (i+1) hi 0 (by omega) (by simpa [address] using eq)
    · intro q away
      rw [frame _ (fun i hi => by
        change q ≠ address (s.regs.rdi+1) i
        rw [shift]
        exact away (i+1) (by omega))]
      apply Mem.read_write_ne
      simpa [address] using away 0 (by omega)

end Quic.TPInt.X86_64
