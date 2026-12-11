import Expected.QuicCidPutX86_64
import Proofs.QuicCidPutReference
import X86.Theorems

namespace Quic.CidPut.X86_64

open X86 Contract Quic.Baseline
open Quic.Copy (address Inside)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 3000000

theorem fetchAt (entry : Val) (s : Cpu) (off width : Nat) (i : Instr)
    (loaded : HasImage entry s.mem) (pc : s.rip = address entry off)
    (widthIs : widthAt off = width)
    (bound : off + width ≤ image.length) (decoded : decode ((image.drop off).take width) = some i) :
    fetch entry s = some i := by
  have mapped : (List.range width).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (image.drop off).take width := by
    have length : width ≤ image.length - off := by omega
    apply List.ext_getElem
    · simp [Nat.min_eq_left length]
    · intro j h hj
      have jw : j < width := by simpa using h
      have inside : off+j < image.length := by omega
      simp [pc, addressOf, loaded _ inside, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem inside]
  unfold fetch
  have offset : (s.rip - entry).toNat = off := by
    rw [pc]
    have cancel : address entry off - entry = BitVec.ofNat 64 off := by unfold address; bv_omega
    have limit : off < 2^64 := by simp [image] at bound; omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  rw [offset, widthIs]
  dsimp only
  rw [mapped]
  exact decoded

def writeAt (s : Cpu) (i : Nat) (value : Val) : Mem :=
  s.mem.writeSize .q (address s.regs.rdx i) value

def setupMemory (s : Cpu) (words : Nat) : Mem :=
  match words with
  | 0 => s.mem
  | words + 1 =>
    (setupMemory s words).writeSize .q (address s.regs.rdx (words * 8))
      (if words = 0 then s.mem.readSize .q s.regs.rsi else 0)

def setupInstr (n : Nat) : Instr :=
  [loadCount, storeCount, clearStatus, clearWord 8, clearWord 16, clearWord 24,
    setSource, setDestination][n]!

def setupOffset (n : Nat) : Nat := [0,3,6,11,15,19,23,26,30][n]!

def setupState (s : Cpu) (n : Nat) : Cpu :=
  if n = 0 then s
  else { s with
    rip := address s.rip (setupOffset n)
    regs := { s.regs with
      rcx := s.mem.readSize .q s.regs.rsi
      rax := if 3 ≤ n then 0 else s.regs.rax
      rsi := if 7 ≤ n then s.regs.rdi else s.regs.rsi
      rdi := if 8 ≤ n then address s.regs.rdx 8 else s.regs.rdi }
    mem := setupMemory s ([0,0,1,1,2,3,4,4,4][n]!) }

theorem setupRunning (s : Cpu) (n : Nat) : (setupState s n).ms = s.ms := by
  simp [setupState]; split <;> rfl

private theorem setupPC (s : Cpu) (n : Nat) :
    (setupState s n).rip = address s.rip (setupOffset n) := by
  by_cases zero : n = 0
  · subst n
    simp [setupState, setupOffset, address]
  · simp [setupState, zero]

private theorem full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
private theorem setupStep (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 8) :
    step (setupInstr n) (setupState s n) = setupState s (n + 1) := by
  have eight : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases eight with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [setupInstr, setupState, setupOffset, setupMemory, loadCount, storeCount,
      clearStatus, clearWord, setSource, setDestination, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem,
      Cpu.setReg, Cpu.setRip, Cpu.getReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.writeView, Value.trunc, Size.mask, Scale.toVal, address, BitVec.add_assoc,
      full] <;> rfl

theorem writeFrame (m : Mem) (base p value : Val) (n : Nat)
    (outside : ∀ i, i < n → p ≠ address base i) :
    (m.writeN base value n).read p = m.read p := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa [address] using outside 0 (by omega))]
    intro i hi
    simpa only [show base + 1 = address base 1 from rfl, addressOf, Nat.add_comm 1 i] using
      outside (i+1) (by omega)

theorem setupFrame (s : Cpu) (n : Nat) (bound : n ≤ 4) (p : Val)
    (apart : ∀ i, i < n * 8 → p ≠ address s.regs.rdx i) :
    (setupMemory s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold setupMemory
    change ((setupMemory s n).writeN _ _ 8).read p = _
    rw [writeFrame, ih (by omega)]
    · exact fun i hi => apart i (by omega)
    · intro i hi
      rw [addressOf]
      exact apart _ (by omega)

theorem setupLoaded {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    (n : Nat) (bound : n ≤ 4) : HasImage load.actualEntry (setupMemory s.cpu n) := by
  intro i hi
  rw [setupFrame s.cpu n bound, h.loaded i hi]
  intro j hj eq
  have dstInside : (region (key load s.cpu).dst 32).Contains (address load.actualEntry i) := by
    rw [eq]
    exact insideOf h.geometry.dstValid (show j < 32 by omega)
  have codeInside : (region (key load s.cpu).entry
      (imageSize os.profile + if os.profile = .linuxRV then 2 else 0)).Contains
        (address load.actualEntry i) := by
    apply insideOf h.geometry.codeValid
    cases os <;> simpa [image, imageSize, OS.profile] using hi
  exact h.geometry.separatedImage _ dstInside codeInside

set_option linter.unusedSimpArgs false in
theorem setupExec {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    {es : List Access} {out : Cpu} (tail : Executes load.actualEntry es (setupState s.cpu 8) out) :
    Executes load.actualEntry (setupTrace (key load s.cpu) ++ es) s.cpu out := by
  have loaded (n : Nat) (bound : n ≤ 8) :
      HasImage load.actualEntry (setupState s.cpu n).mem := by
    have indices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.loaded
    · exact h.loaded
    · exact setupLoaded h 1 (by decide)
    · exact setupLoaded h 1 (by decide)
    · exact setupLoaded h 2 (by decide)
    · exact setupLoaded h 3 (by decide)
    · exact setupLoaded h 4 (by decide)
    · exact setupLoaded h 4 (by decide)
    · exact setupLoaded h 4 (by decide)
  have one (n : Nat) (hn : n < 8) {rest : List Access}
      (run : Executes load.actualEntry rest (setupState s.cpu (n+1)) out) :
      Executes load.actualEntry (observation (setupInstr n) (setupState s.cpu n) :: rest)
        (setupState s.cpu n) out := by
    have live : (setupState s.cpu n).ms = none := (setupRunning _ _).trans h.running
    refine Executes.next live ?_ (setupStep _ h.running n hn ▸ run)
    apply fetchAt _ _ (setupOffset n) (setupInstr n).len _ (loaded n (by omega))
    · rw [setupPC, h.rip]
    all_goals
      have indices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have run := one 0 (by decide) (one 1 (by decide) (one 2 (by decide)
    (one 3 (by decide) (one 4 (by decide) (one 5 (by decide)
      (one 6 (by decide) (one 7 (by decide) tail)))))))
  simpa [setupTrace, key, observation, setupState, setupInstr, setupOffset, loadCount, storeCount,
    clearStatus, clearWord, setSource, setDestination, h.rip, Ea.addr, Ea.offset, Regs.get, address] using run

end Quic.CidPut.X86_64
