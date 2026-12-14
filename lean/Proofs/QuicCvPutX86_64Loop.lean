import Proofs.QuicCvPutX86_64Emit

namespace Quic.CvPut.X86_64
open X86 Quic.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def loadedByte (b : Val) (s : Cpu) : Cpu :=
  let u := (s.mem.read (s.regs.rsi+s.regs.rcx)).setWidth 64
  {s with
    regs := {s.regs with r8 := Value.writeView .b s.regs.r8 u}
    rip := atOffset b 157}

def storedByte (b : Val) (s : Cpu) : Cpu :=
  {loadedByte b s with
    mem := s.mem.write (s.regs.rdx+s.regs.rcx+122) (s.mem.read (s.regs.rsi+s.regs.rcx))
    rip := atOffset b 162}

def bumped (k : Public) (s : Cpu) (i : Nat) : Cpu :=
  let u := storedByte k.entry s
  {u with
    regs := {u.regs with rcx := BitVec.ofNat 64 (i+1)}
    flags := Flags.inc .d (Value.trunc .d s.regs.rcx) s.flags
    rip := atOffset k.entry 164}

def compared (k : Public) (s : Cpu) (i : Nat) : Cpu :=
  let u := bumped k s i
  {u with
    flags := Flags.sub .d (BitVec.ofNat 64 (i+1)) 32 u.flags
    rip := atOffset k.entry 167}

def nextByte (k : Public) (s : Cpu) (i : Nat) : Cpu :=
  {compared k s i with rip := atOffset k.entry (if i+1 = 32 then 169 else 153)}

private theorem loadStep (b : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = atOffset b 153) :
    X86.step (inst ⟨27,by decide⟩) s = loadedByte b s := by
  simp [inst,encodings,X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Scale.toVal,Value.trunc,Value.writeView,Size.mask,Mem.readSize,Mem.readN,
    loadedByte,pc,offsetAdvance,atOffset,BitVec.add_assoc]
  try bv_normalize

private theorem storeStep (b : Val) (s : Cpu) (live : s.ms = none) :
    X86.step (inst ⟨28,by decide⟩) (loadedByte b s) = storedByte b s := by
  simp [inst,encodings,X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setRip,
    Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,Value.trunc,Value.writeView,Size.mask,Mem.writeSize,
    Mem.writeN,loadedByte,storedByte,offsetAdvance,Cpu.getReg,atOffset,BitVec.add_assoc]
  rw [show ∀ a : BitVec 8, a &&& 255#8 &&& 255#8 = a from by decide +kernel]

private theorem incStep (k : Public) (s : Cpu) (i : Nat) (hi : i < 32) (live : s.ms = none)
    (rcx : s.regs.rcx = BitVec.ofNat 64 i) :
    X86.step (inst ⟨29,by decide⟩) (storedByte k.entry s) = bumped k s i := by
  have small (j : Nat) (hj : j ≤ 32) :
      BitVec.ofNat 64 j &&& 4294967295#64 = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
    change j &&& (2^32-1) = j
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  have inc : (BitVec.ofNat 64 i + 1) &&& 4294967295#64 = BitVec.ofNat 64 (i+1) := by
    simpa [BitVec.ofNat_add] using small (i+1) hi
  simp [inst,encodings,X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.getReg,
    Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,Flags.addResult,Flags.inc,
    storedByte,loadedByte,bumped,rcx,small i (by omega),inc,atOffset,BitVec.add_assoc]
  exact (congrArg (fun x : Val => x &&& 4294967295#64) inc).trans (small (i+1) hi)

private theorem cmpStep (k : Public) (s : Cpu) (i : Nat) (hi : i < 32) (live : s.ms = none) :
    X86.step (inst ⟨30,by decide⟩) (bumped k s i) = compared k s i := by
  have small : BitVec.ofNat 64 (i+1) &&& 4294967295#64 = BitVec.ofNat 64 (i+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)]
    change (i+1) &&& (2^32-1) = i+1
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  simp [inst,encodings,X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.setFlags,Cpu.setRip,Cpu.getReg,Regs.get,Value.trunc,Size.mask,compared,
    storedByte,loadedByte,bumped,small,atOffset,BitVec.add_assoc]

private theorem loopTest (f : Flags) (i : Nat) (hi : i < 32) :
    Cc.ne.eval (Flags.sub .d (BitVec.ofNat 64 (i+1)) 32 f) = decide (i+1 ≠ 32) := by
  have all : ∀ j : Fin 32, Cc.ne.eval (Flags.sub .d (BitVec.ofNat 64 (j.val+1)) 32 f) =
      decide (j.val+1 ≠ 32) := by
    intro j
    have check : ∀ j : Fin 32, Value.isZero .d (Flags.subResult .d (BitVec.ofNat 64 (j.val+1)) 32) =
        decide (j.val+1 = 32) := by decide +kernel
    change (!Value.isZero .d (Flags.subResult .d (BitVec.ofNat 64 (j.val+1)) 32)) = _
    rw [check]
    simp
  exact all ⟨i,hi⟩

private theorem jumpStep (k : Public) (s : Cpu) (i : Nat) (hi : i < 32) (live : s.ms = none)
    (canon : canonical (atOffset k.entry 153) = true) :
    X86.step (inst ⟨31,by decide⟩) (compared k s i) = nextByte k s i := by
  let u := compared k s i
  have pc : atOffset u.rip 2 + (-16) = atOffset k.entry 153 := by
    change atOffset (atOffset k.entry 167) 2 + (-16) = _
    simp [atOffset,BitVec.add_assoc]
  have cond : Cc.ne.eval u.flags = decide (i+1 ≠ 32) := loopTest _ i hi
  change X86.step ⟨.jcc .ne (-16),2⟩ u = _
  rw [branch u 2 .ne (-16) live (pc.symm ▸ canon),pc,cond]
  unfold nextByte
  by_cases last : i+1 = 32 <;> simp [last,u,compared,atOffset,BitVec.add_assoc]

theorem oneTurn (k : Public) (s : State) (i : Nat) (hi : i < 32)
    (pc : s.cpu.rip = atOffset k.entry 153) (live : s.cpu.ms = none)
    (img : Image k.entry s) (away : ∀ j < 178, atOffset k.entry j ≠ k.resume)
    (can : canonical (atOffset k.entry 153) = true)
    (dst : s.cpu.regs.rdx = k.output) (src : s.cpu.regs.rsi = k.hash)
    (index : s.cpu.regs.rcx = BitVec.ofNat 64 i)
    (apart : ∀ j < 178, atOffset k.output (122+i) ≠ atOffset k.entry j) :
    let u := nextByte k s.cpu i
    Segment k.entry k.resume s (events k (turn i)) {s with cpu := u} ∧
    Image k.entry {s with cpu := u} ∧ CoreFrame s.cpu u ∧
    Writes (atOffset k.output (122+i)) [UInt8.ofBitVec (s.cpu.mem.read (atOffset k.hash i))]
      s.cpu.mem.read u.mem.read := by
  let v := s.cpu
  let a := loadedByte k.entry v
  let b := storedByte k.entry v
  let c := bumped k v i
  let d := compared k v i
  have output : v.regs.rdx + v.regs.rcx + 122 = atOffset k.output (122+i) := by
    unfold v
    rw [dst,index]
    simp [atOffset,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm 122#64]
  have input : v.regs.rsi + v.regs.rcx = atOffset k.hash i := by
    unfold v
    rw [src,index]
    rfl
  have imgB : Image k.entry {s with cpu := b} :=
    preserveImage img (fun j hj => output.symm ▸ apart j hj) _
  refine ⟨?_,imgB,?_,?_⟩
  · refine advance (s := s) ⟨27,by decide⟩ img pc (away 153 (by decide)) live
      (loadStep k.entry v live pc) ?_ ?_
    · simp [observe,inst,encodings,Regs.get,Scale.toVal,Ea.addr,Ea.offset,pc,src,index,
        turn,events,Site.atKey,atOffset]
    · refine advance (s := {s with cpu := a}) ⟨28,by decide⟩ img rfl (away 157 (by decide)) live
        (storeStep k.entry v live) ?_ ?_
      · simp [observe,inst,encodings,Regs.get,Scale.toVal,Ea.addr,Ea.offset,a,loadedByte,
          turn,events,Site.atKey,atOffset,← BitVec.add_assoc]
        exact output
      · exact advance (s := {s with cpu := b}) ⟨29,by decide⟩ imgB rfl (away 162 (by decide))
          live (incStep k v i hi live index) rfl <|
          advance (s := {s with cpu := c}) ⟨30,by decide⟩ imgB rfl (away 164 (by decide))
          live (cmpStep k v i hi live) rfl <|
          advance (s := {s with cpu := d}) ⟨31,by decide⟩ imgB rfl (away 167 (by decide))
          live (jumpStep k v i hi live can) rfl (.atEnd _)
  · exact ⟨rfl,rfl⟩
  · change Writes _ _ _ (v.mem.write (v.regs.rdx+v.regs.rcx+122) (v.mem.read (v.regs.rsi+v.regs.rcx))).read
    rw [input,output]
    exact Writes.one (Mem.read_write_same _ _ _) (fun _ h => Mem.read_write_ne _ _ _ _ h)

end Quic.CvPut.X86_64
