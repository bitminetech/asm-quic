import Proofs.QuicRecvPNX86Fetch

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option linter.unusedSimpArgs false

private theorem andWordMask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

inductive Fragment {os : OS} (l : Load os.profile) :
    Cpu → List Access → List Call → Cpu → Prop where
  | done (s : Cpu) : Fragment l s [] [] s
  | next {s t : Cpu} {inst : Instr} {es : List Access} {cs : List Call}
      (live : s.ms = none) (notReturned : s.rip ≠ retPC l)
      (fetches : fetch l s = some inst)
      (tail : Fragment l (step inst s) es cs t) :
      Fragment l s (observe inst s :: es) (callsAt l inst s (step inst s) ++ cs) t

theorem Fragment.append {os : OS} {l : Load os.profile} {s t u : Cpu} {a b c d}
    (head : Fragment l s a b t) (tail : Fragment l t c d u) :
    Fragment l s (a ++ c) (b ++ d) u := by
  induction head with
  | done => exact tail
  | next live stayed fetch _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .next live stayed fetch (ih tail)

theorem Fragment.finish {os : OS} {l : Load os.profile} {s t : Cpu} {es cs}
    (frag : Fragment l s es cs t) (ret : t.rip = retPC l) : Executes l s es cs t := by
  induction frag with
  | done => exact .done _ ret
  | next live stayed fetch _ ih => exact .next live stayed fetch (ih ret)

theorem profile_is_x86 (os : OS) : Linked.recvCode os.profile = Linked.recvX86 := by cases os <;> rfl
theorem frameBytes {os : OS} : privateStackSize os.profile = 96 := by cases os <;> rfl

theorem addrValue (base : Address) (off : Nat) (bounds : base.toNat + off < 2^64) :
    (addr base off).toNat = base.toNat + off := by
  unfold addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega), Nat.mod_eq_of_lt bounds]

theorem regionAt {r : Region} (valid : r.Valid) {i : Nat} (inside : i < r.size) :
    r.Contains (addr r.base i) := by
  have lim : r.base.toNat + r.size ≤ 2^64 := valid
  rw [Region.Contains, addrValue _ _ (by omega)]
  omega

theorem receiverContains {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {off : Nat} (inside : off < Linked.recvX86.bytes.length) :
    (⟨l.actualEntry, Linked.recvX86.bytes.length⟩ : Region).Contains (addr l.actualEntry off) := by
  apply regionAt _ inside
  apply loaded.geom.valid _ _
  simp [codeRegions, profile_is_x86]

theorem receiverNotReturned {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {off : Nat} (inside : off < Linked.recvX86.bytes.length) :
    addr l.actualEntry off ≠ retPC l := by
  intro same
  have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp loaded.geom.separate).2).2).2).2
  have disjoint := (List.pairwise_cons.mp apart).1
    (⟨l.actualEntry, Linked.recvX86.bytes.length⟩ : Region) (by simp [codeRegions, profile_is_x86])
  exact disjoint _ loaded.geom.continuation (same ▸ receiverContains loaded inside)

theorem receiverCanonical {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {off : Nat} (inside : off < Linked.recvX86.bytes.length) :
    canonical (addr l.actualEntry off) = true :=
  loaded.canonicalMemory _ (by simp [codeRegions, profile_is_x86]) _ (receiverContains loaded inside)

def row (i : Fin receiverEncodings.length) : Instr := receiverEncodings[i].2.2

theorem one {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q t : Cpu} (i : Fin receiverEncodings.length)
    (image : HasImage q.mem l.actualEntry Linked.recvX86.bytes) (running : q.ms = none)
    (pc : q.rip = addr l.actualEntry receiverEncodings[i].1) (eval : step (row i) q = t) :
    Fragment l q [observe (row i) q] (callsAt l (row i) q t) t := by
  have limit : ∀ j : Fin receiverEncodings.length, receiverEncodings[j].1 < Linked.recvX86.bytes.length := by
    decide +kernel
  have fetches : fetch l q = some (row i) := by
    unfold fetch
    rw [receiverFetchAt image i pc]
    rfl
  have stopped : q.rip ≠ retPC l := by rw [pc]; exact receiverNotReturned loaded (limit i)
  rw [← eval]
  simpa only [List.append_nil] using
    (Fragment.next (l := l) running stopped fetches (.done (step (row i) q)))

theorem writeNOutside (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ addr p i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa [addr] using apart 0 (by omega))]
    intro i hi
    rw [show p+1 = addr p 1 from rfl, address_add]
    exact apart (1+i) (by omega)

theorem imageAfterWord {r : Region} {m : Mem} {bytes : List UInt8} (size : r.size = bytes.length)
    (valid : r.Valid) (code : HasImage m r.base bytes) {p : Address} {v : Word} {region : Region}
    (h : Fits region p 8) (regionValid : region.Valid) (apart : r.Disjoint region) :
    HasImage (m.writeSize .q p v) r.base bytes := by
  intro i hi
  rw [← code i hi]
  apply writeNOutside
  intro j hj eq
  have fits : (⟨p, 8⟩ : Region).Valid := Nat.le_trans h.2 regionValid
  have h1 := regionAt valid (show i < r.size by omega)
  have h2 := regionAt (r := ⟨p, 8⟩) fits hj
  exact apart _ h1 (eq.symm ▸ ⟨Nat.le_trans h.1 h2.1, Nat.lt_of_lt_of_le h2.2 h.2⟩)

def move (s : Cpu) (dst : GPR) (v : Word) (n : Nat) : Cpu :=
  {s with regs := s.regs.set dst v, rip := addr s.rip n}

def storeWord (s : Cpu) (p v : Word) (n : Nat) : Cpu :=
  {s with mem := s.mem.writeSize .q p v, rip := addr s.rip n}

def statusAt (s : Cpu) (f : Flags) (n : Nat) : Cpu :=
  {s with flags := f, rip := addr s.rip n}

theorem pushReg (s : Cpu) (g : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg g), len⟩ s =
      {s with
        regs := {s.regs with rsp := s.regs.rsp - 8}
        mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.regs.get g)
        rip := addr s.rip len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.push, Cpu.readOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Value.trunc, Size.bytes, Size.mask, andWordMask, Value.writeView, Regs.set, Regs.get, addr]

theorem popReg (s : Cpu) (g : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg g), len⟩ s =
      {s with
        regs := ({s.regs with rsp := s.regs.rsp + 8}).set g (s.mem.readSize .q s.regs.rsp)
        rip := addr s.rip len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.popValue, Cpu.readMem, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Value.trunc, Size.bytes, Size.mask, andWordMask, Value.writeView, Regs.set, addr, Regs.get]

theorem subtractStack (s : Cpu) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 40), n⟩ s =
      {s with
        regs := {s.regs with rsp := s.regs.rsp - 40}
        flags := Flags.sub .q s.regs.rsp 40 s.flags
        rip := addr s.rip n} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, andWordMask, Value.writeView,
    Regs.get, Regs.set, addr, Flags.subResult]

theorem moveReg (s : Cpu) (dst src : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), n⟩ s = move s dst (s.regs.get src) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, andWordMask, Value.writeView, move, addr]

theorem loadWord (s : Cpu) (dst src : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := disp}), n⟩ s =
      move s dst (s.mem.readSize .q (s.regs.get src + disp)) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.trunc, Size.mask, andWordMask, Value.writeView, move, addr]

theorem storeReg (s : Cpu) (dest src : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some dest, disp := disp}) (.reg src), n⟩ s =
      storeWord s (s.regs.get dest + disp) (s.regs.get src) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Value.trunc, Size.mask, andWordMask, Value.writeView, storeWord, addr]

theorem storeImm (s : Cpu) (dest : GPR) (disp value : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some dest, disp := disp}) (.imm value), n⟩ s =
      storeWord s (s.regs.get dest + disp) value n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Value.trunc, Size.mask, andWordMask, Value.writeView, storeWord, addr]

theorem leaWord (s : Cpu) (dst src : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst {base := some src, disp := disp}, n⟩ s =
      move s dst (s.regs.get src + disp) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.trunc, Size.mask, andWordMask, Value.writeView, move, addr]

theorem cmpReg (s : Cpu) (lhs rhs : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg lhs) (.reg rhs), n⟩ s =
      statusAt s (Flags.sub .q (s.regs.get lhs) (s.regs.get rhs) s.flags) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, andWordMask, statusAt, addr]

theorem cmpImm (s : Cpu) (lhs : GPR) (rhs : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg lhs) (.imm rhs), n⟩ s =
      statusAt s (Flags.sub .q (s.regs.get lhs) rhs s.flags) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, andWordMask, statusAt, addr]

theorem cmpWord (s : Cpu) (lhs src : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg lhs) (.mem {base := some src, disp := disp}), n⟩ s =
      statusAt s (Flags.sub .q (s.regs.get lhs) (s.mem.readSize .q (s.regs.get src + disp)) s.flags) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, andWordMask,
    statusAt, addr]

theorem jccAt (s : Cpu) (cond : Cc) (disp : Val) (n : Nat) (live : s.ms = none)
    (target : canonical (addr s.rip n + disp) = true) :
    step ⟨.jcc cond disp, n⟩ s =
      {s with rip := if cond.eval s.flags then addr s.rip n + disp else addr s.rip n} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, addr] at target ⊢
  split <;> simp_all

end Quic.RecvPN.X86_64
