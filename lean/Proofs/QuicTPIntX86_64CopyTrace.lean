import Expected.QuicTPIntX86_64CopyTrace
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


theorem copy_trace_equal : CopyTraceExpected := by
  intro base off n
  induction n with
  | zero =>
    intro s site pc live _ image _ zero _ t fetched
    rw [List.replicate_succ, ← pc] at fetched
    cases fetched with
    | @next _ _ op _ _ seen tail =>
      have found := fetchRep base off s site pc image
      have same := Decoded.instruction.inj (Option.some.inj (seen.symm.trans found))
      subst op
      cases tail
      have run := AddressFetched.next live found (AddressFetched.done (step repMove s))
      simpa only [observeWrapper,repMove,zero,if_true,copyEvents,List.append_nil] using run
  | succ n ih =>
    intro s site pc live df image bounded count apartCode t path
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
      have count' : s.regs.rcx - 1#64 = BitVec.ofNat 64 n := by rw [count,BitVec.ofNat_add]; bv_omega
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
    have found := fetchRep base off s site pc image
    rw [List.replicate_succ, ← pc] at path
    cases path with
    | @next _ _ op _ _ seen tail =>
      have same := Decoded.instruction.inj (Option.some.inj (seen.symm.trans found))
      subst op
      have tail' : Fetched base a (List.replicate (n+1) (address base off)) t := by
        rw [astep] at tail
        simpa only [pc] using tail
      have rest := ih a site pc live df aimage (by omega) rfl code t tail'
      have run := AddressFetched.next live found (astep.symm ▸ rest)
      simpa only [observeWrapper,repMove,nz,if_neg nz,if_false,copyEvents,
        show step ⟨.repstrop .rep .movs .b, 2⟩ s = a from astep, a] using run

end Quic.TPInt.X86_64
