import Proofs.QuicCrxCompactRISCV64Memory

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

inductive G where
  | t0 | t1 | t2 | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7
  deriving DecidableEq

def G.reg : G → Register
  | .t0 => .x5 | .t1 => .x6 | .t2 => .x7
  | .a0 => .x10 | .a1 => .x11 | .a2 => .x12 | .a3 => .x13 | .a4 => .x14 | .a5 => .x15 | .a6 => .x16 | .a7 => .x17

def G.index : G → BitVec 5
  | .t0 => 5 | .t1 => 6 | .t2 => 7
  | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a3 => 13 | .a4 => 14 | .a5 => 15 | .a6 => 16 | .a7 => 17

theorem G.width (g : G) : RegisterType g.reg = Word := by cases g <;> rfl

def G.get (g : G) (s : RAMMachine) : Word :=
  ((s.regs.get? g.reg).map (cast g.width)).getD 0

def G.set (g : G) (s : RAMMachine) (v : Word) : RAMMachine := put s g.reg (cast g.width.symm v)

def Complete (s : RAMMachine) : Prop := ∀ g : G, (s.regs.get? g.reg).isSome

theorem G.read (g : G) (s : RAMMachine) (present : Complete s) :
    (rX_bits (.Regidx g.index)).run s = .ok (g.get s) s := by
  have h := present g
  have avail : s.regs.get? g.reg = some (cast g.width.symm (g.get s)) := by
    unfold G.get
    cases eq : s.regs.get? g.reg with
    | none => simp [eq] at h
    | some v => simp
  have read := run_read s g.reg _ avail
  cases g <;>
    simp [G.reg, G.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] at read ⊢ <;>
    rw [read] <;> rfl

theorem G.write (g : G) (s : RAMMachine) (v : Word) :
    (wX_bits (.Regidx g.index) v).run s = .ok () (g.set s v) := by cases g <;> rfl

theorem G.getSet (g : G) (s : RAMMachine) (x : Word) : g.get (g.set s x) = x := by
  simp [G.get, G.set, read_put]

theorem G.getOther (g q : G) (s : RAMMachine) (x : Word) (neq : g ≠ q) :
    g.get (q.set s x) = g.get s := by
  unfold G.get G.set
  rw [read_put_other _ _ _ _ (by cases g <;> cases q <;> simp_all [G.reg])]

theorem G.getPC (g : G) (s : RAMMachine) (pc : Word) : g.get (put s .PC pc) = g.get s := by
  unfold G.get
  rw [read_put_other _ _ _ _ (by cases g <;> decide)]

theorem G.getNextPC (g : G) (s : RAMMachine) (pc : Word) : g.get (put s .nextPC pc) = g.get s := by
  unfold G.get
  rw [read_put_other _ _ _ _ (by cases g <;> decide)]

theorem Complete.put (s : RAMMachine) (r : Register) (x : RegisterType r) (h : Complete s) :
    Complete (Quic.RISCV64.LinuxRAM.put s r x) := by
  intro g
  by_cases eq : g.reg = r
  · subst r
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ eq]
    exact h g

theorem completeEntry {l : Load .linuxRV} {s : Guest} (h : Loaded l s) : Complete s.machine := by
  intro g
  apply h.registers
  cases g <;> decide +kernel

private theorem G.setFrame (g : G) (s : RAMMachine) (x : Word) (fp : Nat → Prop) :
    ProtectedFrame fp s (g.set s x) := by
  apply frame_put
  cases g <;> simp [G.reg, ScratchRegister]

def srcIndex : Option G → regidx
  | none => .Regidx 0
  | some g => .Regidx g.index

def srcValue (s : RAMMachine) : Option G → Word
  | none => 0
  | some g => g.get s

theorem readSource (r : Option G) (s : RAMMachine) (h : Complete s) :
    (rX_bits (srcIndex r)).run s = .ok (srcValue s r) s := by
  cases r with
  | none => rfl
  | some g => exact g.read s h


def Shell (m t : RAMMachine) : Prop :=
  {t with regs := m.regs, mem := m.mem} = m

theorem Shell.trans {a b c : RAMMachine} (h : Shell a b) (g : Shell b c) : Shell a c := by
  have e := congrArg (fun m : RAMMachine => {m with regs := a.regs, mem := a.mem}) g
  exact e.trans h

structure Cursor (l : Load .linuxRV) (s : Guest) (i : Nat) where
  cpu : RAMMachine
  pc : At l.actualEntry cpu i
  complete : Complete cpu
  frame : Framed s cpu
  shell : Shell s.machine cpu

def Cursor.entry (entry : Entered machine l s) : Cursor l s 0 :=
  ⟨s.machine, by simpa only [offsetZero] using (show At l.actualEntry s.machine 0 by unfold At; rw [offsetZero]; exact entry.1.pc), completeEntry entry.1,
    frame_refl _ _, rfl⟩

def Cursor.stage (c : Cursor l s i) : RAMMachine := staged l.actualEntry c.cpu i

theorem Cursor.stageComplete (c : Cursor l s i) : Complete c.stage := c.complete.put _ _ _

theorem Cursor.read (c : Cursor l s i) (x : Option G) :
    (rX_bits (srcIndex x)).run c.cpu = .ok (srcValue c.cpu x) c.cpu :=
  readSource x c.cpu c.complete

theorem Cursor.stageRead (c : Cursor l s i) (x : Option G) :
    (rX_bits (srcIndex x)).run c.stage = .ok (srcValue c.cpu x) c.stage := by
  have h := readSource x c.stage c.stageComplete
  cases x
  · exact h
  · simpa only [srcValue, stage, staged, G.getNextPC] using h

def Cursor.write (c : Cursor l s i) (dst : G) (v : Word) : Cursor l s (i+4) where
  cpu := retired (dst.set c.stage v) (offset l.actualEntry (i+4))
  pc := read_put _ _ _
  complete := ((c.stageComplete.put _ _ _).put _ _ _)
  frame := frame_trans (frame_trans (afterStaging c.frame) (dst.setFrame _ _ _))
    (frame_put _ _ .PC _ (by simp [ScratchRegister]))
  shell := c.shell

@[simp] theorem Cursor.writeMem (c : Cursor l s i) (dst : G) (v : Word) :
    (c.write dst v).cpu.mem = c.cpu.mem := rfl

@[simp] theorem Cursor.getWriteSelf (c : Cursor l s i) (dst : G) (v : Word) :
    dst.get (c.write dst v).cpu = v := by simp [Cursor.write, retired, G.getPC, G.getSet]

theorem Cursor.getWriteOther (c : Cursor l s i) (src dst : G) (v : Word) (ne : src ≠ dst) :
    src.get (c.write dst v).cpu = src.get c.cpu := by
  simp [Cursor.write, Cursor.stage, staged, retired, G.getPC, G.getOther _ _ _ _ ne, G.getNextPC]

theorem Cursor.writeStep (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (ins : instruction) (dec : decodedAt i = ins) (pureOp : plainInstruction ins = true)
    (dst : G) (v : Word)
    (effect : (execute ins).run c.stage = .ok (.Retire_Success ()) (dst.set c.stage v)) :
    Executes l s [plain l.actualEntry i] c.cpu (c.write dst v).cpu := by
  refine stepOne entry c.frame i site c.pc ins dec _ _ (observePlain c.pc ins pureOp) effect ?_
  exact (read_put_other _ _ _ _ (by cases dst <;> decide)).trans (read_put _ _ _)

theorem Cursor.addi (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (src : Option G) (dst : G) (imm : BitVec 12)
    (dec : decodedAt i = .ITYPE (imm,srcIndex src,.Regidx dst.index,.ADDI)) :
    Executes l s [plain l.actualEntry i] c.cpu
      (c.write dst (srcValue c.cpu src + sign_extend imm)).cpu := by
  apply c.writeStep entry site _ dec rfl
  simp only [execute, execute_ITYPE, run_bind, c.stageRead, G.write, run_pure]
  rfl

theorem Cursor.bin (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (lhs rhs dst : G) (sub : Bool)
    (dec : decodedAt i = .RTYPE (.Regidx rhs.index,.Regidx lhs.index,.Regidx dst.index,
      if sub then .SUB else .ADD)) :
    Executes l s [plain l.actualEntry i] c.cpu
      (c.write dst (if sub then lhs.get c.cpu - rhs.get c.cpu else lhs.get c.cpu + rhs.get c.cpu)).cpu := by
  have a := c.stageRead (some lhs)
  have b := c.stageRead (some rhs)
  simp only [srcIndex, srcValue] at a b
  cases sub <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true] at dec ⊢ <;>
    (apply c.writeStep entry site _ dec rfl
     simp only [execute, execute_RTYPE, run_bind, a, b, G.write, run_pure]
     rfl)

theorem Cursor.lui (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (dst : G) (dec : decodedAt i = .UTYPE (1,.Regidx dst.index,.LUI)) :
    Executes l s [plain l.actualEntry i] c.cpu (c.write dst 4096).cpu := by
  apply c.writeStep entry site _ dec rfl
  simp only [execute, execute_UTYPE, run_bind, G.write, run_pure]
  rfl

theorem Cursor.srli (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (src dst : G) (dec : decodedAt i = .SHIFTIOP (62,.Regidx src.index,.Regidx dst.index,.SRLI)) :
    Executes l s [plain l.actualEntry i] c.cpu (c.write dst (src.get c.cpu >>> 62)).cpu := by
  have a := c.stageRead (some src)
  simp only [srcIndex, srcValue] at a
  apply c.writeStep entry site _ dec rfl
  simp only [execute, execute_SHIFTIOP, run_bind, a, G.write, run_pure]
  rfl

def Cursor.jump (c : Cursor l s i) (j : Nat) : Cursor l s j := by
  let facts := jumpFrame c.frame (offset l.actualEntry j)
  exact ⟨jumpTo c.cpu (offset l.actualEntry j), facts.pc,
    (c.complete.put _ _ _).put _ _ _, facts.frame, c.shell⟩

@[simp] theorem Cursor.jumpMem (c : Cursor l s i) (j : Nat) :
    (c.jump j).cpu.mem = c.cpu.mem := rfl

@[simp] theorem Cursor.jumpReg (c : Cursor l s i) (j : Nat) (g : G) :
    g.get (c.jump j).cpu = g.get c.cpu := by
  simp [Cursor.jump, jumpTo, retired, G.getPC, G.getNextPC]

theorem Cursor.branch (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (j : Nat) (even : j % 2 = 0) (lhs rhs : Option G) (imm : BitVec 13) (op : bop)
    (which : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (target : offset l.actualEntry i + sign_extend (m := 64) imm = offset l.actualEntry j)
    (dec : decodedAt i = .BTYPE (imm,srcIndex rhs,srcIndex lhs,op)) :
    Executes l s [plain l.actualEntry i] c.cpu
      (c.jump (if branchCond (srcValue c.cpu lhs) (srcValue c.cpu rhs) op then j else i+4)).cpu :=
  branchStep entry c.frame i j site even c.pc imm target op which _ _ _ _ dec
    (c.stageRead lhs) (c.stageRead rhs)

theorem Cursor.direct (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (j : Nat) (even : j % 2 = 0) (imm : BitVec 21)
    (target : offset l.actualEntry i + sign_extend (m := 64) imm = offset l.actualEntry j)
    (dec : decodedAt i = .JAL (imm,r 0)) :
    Executes l s [plain l.actualEntry i] c.cpu (c.jump j).cpu :=
  jumpStep entry c.frame i j site even c.pc imm target dec

theorem Cursor.ret (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (dec : decodedAt i = .JALR (0,r 1,r 0)) :
    Executes l s [plain l.actualEntry i] c.cpu (jumpTo c.cpu (resume l)) :=
  retStep entry c.frame i site c.pc dec

theorem mappedWord (s : Guest) (m : RAMMachine) (p : Word) :
    word (liveByte s m) p = mappedBytes (view s m) p 8 := by
  unfold word
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [offset, view, mappedBytes, List.foldl_cons, List.foldl_nil, Nat.mul_zero,
    BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    (repeat first | rw [BitVec.getLsbD_append] |
      simp (config := {decide := true}) only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.getLsbD_of_ge, Nat.reduceMul,
        Nat.reduceSub, Bool.true_and, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.false_or, Bool.or_false, decide_true, decide_false]) <;> rfl

theorem Cursor.loadWord (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (src dst : G) (imm : BitVec 12) (loc : Word)
    (address : src.get c.cpu + sign_extend (m := 64) imm = loc)
    (which : MetadataWord (key l s) loc)
    (dec : decodedAt i = .LOAD (imm,.Regidx src.index,.Regidx dst.index,false,8)) :
    Executes l s [readAt l.actualEntry i loc 8] c.cpu
      (c.write dst (word (liveByte s c.cpu) loc)).cpu := by
  have ptr := c.read (some src)
  have ptrStage := c.stageRead (some src)
  simp only [srcIndex, srcValue] at ptr ptrStage
  have written := dst.write c.stage (mappedBytes (view s c.cpu) loc 8)
  rw [← mappedWord] at written
  have notNext : Register.nextPC ≠ dst.reg := by cases dst <;> decide
  exact loadWordStep entry c.frame i site c.pc _ _ imm dst.reg notNext loc _ address which
    dec ptr ptrStage _ (by rw [← mappedWord]; exact written)

theorem metadataAt {p image k} (geometry : Geometry p image k) (n : Nat) (small : n < 11) :
    MetadataWord k (offset k.space (400 + 8*n)) := by
  have valid := geometry.spaceValid
  change k.space.toNat + 496 ≤ 2^64 at valid
  have aligned := geometry.spaceAligned
  have eq := offsetNat k.space (400+8*n) (by omega)
  refine ⟨by rw [eq]; omega, ?_⟩
  unfold Quic.Put24.Contract.Fits
  change (offset k.space 400).toNat ≤ (offset k.space (400+8*n)).toNat ∧
      (offset k.space (400+8*n)).toNat + 8 ≤ (offset k.space 400).toNat + 88
  rw [eq, offsetNat _ _ (by omega)]
  omega

end Quic.CrxCompact.RISCV64
