import Proofs.QuicCvPutARM64Memory

namespace Quic.CvPut.ARM64
open Arm64 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000

def numbered (k : Public) : Nat → List Site → List Row
  | _,[] => []
  | i,s::ss => (i,s.atKey k) :: numbered k (i+1) ss

theorem numbered_events (k : Public) (i : Nat) (xs : List Site) :
    (numbered k i xs).map Prod.snd = events k xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [numbered,ih,events]


theorem runCons (b : Word) (i : Nat) (e : Access) (xs : List Row) (s : CPU) (f : CPU → Prop) :
    (∃ u, walk b ((i,e)::xs) s u ∧ f u) ↔
    s.pc = site b i ∧ grantAt s i ∧
    ((instructions[i]?).map (fun instr => observe instr s)) = some e ∧
    ∃ u, walk b xs (scalar b s i) u ∧ f u := by
  simp only [walk,and_assoc,exists_and_left]

theorem runNil (b : Word) (s : CPU) (f : CPU → Prop) :
    (∃ u, walk b [] s u ∧ f u) ↔ f s := by simp [walk]

theorem checkGate (k : Public) (s : CPU)
    (pc : s.pc = k.entry) (out : reg s 2 = k.output)
    (cap : (s.mem.read64 k.output).toNat = k.capacity) (rd : s.mem.canRead k.output 8 = true) :
    ∃ u, walk k.entry (numbered k 0 gate) s u ∧
      u.pc = site k.entry (if k.capacity < 154 then 56 else 3) ∧
      reg u 0 = reg s 0 ∧ reg u 1 = reg s 1 ∧ reg u 2 = k.output ∧ u.mem = s.mem := by
  change s.regs.regs 2#5 = k.output at out
  simp (config := {decide := true}) [runCons,runNil,numbered,Site.atKey,scalar,observe,instructions,evalAddrMode,
      grantAt,use,atOffset,reg,g,State.setPC,State.setMem,State.setPState,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,site,wordCanWrite,gate,pc,out,rd,
      ConditionHolds,compareCarry,cap]
  try simp [Nat.not_le]

theorem commonWalk (k : Public) (s : CPU)
    (pc : s.pc = site k.entry 3) (out : reg s 2 = k.output)
    (role : reg s 0 = k.role)
    (server : ((firstMem s.mem k.output).read64 k.role != 0) = k.server)
    (rd : s.mem.canRead k.role 8 = true)
    (wr : ∀ i ∈ wordOffsets, s.mem.canWrite (atOffset k.output i) 8 = true) :
    ∃ u, walk k.entry (numbered k 3 common) s u ∧
      u.pc = site k.entry (if k.server then 26 else 31) ∧
      reg u 1 = reg s 1 ∧ reg u 2 = k.output ∧ u.mem = firstMem s.mem k.output := by
  change s.regs.regs 2#5 = k.output at out
  change s.regs.regs 0#5 = k.role at role
  have roll : (firstMem s.mem k.output).canRead k.role 8 = true := putRead _ _ _ _ _ _ rd
  simp [site,atOffset] at pc
  have w1 : s.mem.canWrite (k.output + 8#64) 8 = true := wr 8 (by decide)
  have w2 : s.mem.canWrite (k.output + 16#64) 8 = true := wr 16 (by decide)
  have w3 : s.mem.canWrite (k.output + 24#64) 8 = true := wr 24 (by decide)
  have w4 : s.mem.canWrite (k.output + 32#64) 8 = true := wr 32 (by decide)
  have w5 : s.mem.canWrite (k.output + 40#64) 8 = true := wr 40 (by decide)
  have w6 : s.mem.canWrite (k.output + 48#64) 8 = true := wr 48 (by decide)
  have w7 : s.mem.canWrite (k.output + 56#64) 8 = true := wr 56 (by decide)
  have w8 : s.mem.canWrite (k.output + 64#64) 8 = true := wr 64 (by decide)
  have w9 : s.mem.canWrite (k.output + 72#64) 8 = true := wr 72 (by decide)
  have w10 : s.mem.canWrite (k.output + 80#64) 8 = true := wr 80 (by decide)
  have w11 : s.mem.canWrite (k.output + 88#64) 8 = true := wr 88 (by decide)
  simp (config := {decide := true, maxSteps := 1000000}) [runCons,runNil,numbered,Site.atKey,scalar,observe,instructions,evalAddrMode,
      grantAt,use,atOffset,reg,g,State.setPC,State.setMem,State.setPState,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,site,wordCanWrite,common,pc,out,role,
      w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11]
  refine ⟨roll, ?_, rfl⟩
  change BitVec.ofNat 64 (4 * (if ((firstMem s.mem k.output).read64 k.role = 0) then 31 else 26)) = _
  rw [← server]
  simp

def choiceRows (k : Public) :=
  if k.server then numbered k 26 serverPart else numbered k 31 clientPart

theorem choiceWalk (k : Public) (s : CPU)
    (pc : s.pc = site k.entry (if k.server then 26 else 31)) :
    ∃ u, walk k.entry (choiceRows k) s u ∧ u.pc = site k.entry 35 ∧
      reg u 1 = reg s 1 ∧ reg u 2 = reg s 2 ∧ u.mem = s.mem ∧
      reg u 3 = if k.server then 0x2072657672657320 else 0x20746e65696c6320 := by
  unfold site at pc
  cases hs : k.server <;> simp [hs,atOffset] at pc <;>
    simp (config := {decide := true}) [runCons,runNil,numbered,Site.atKey,scalar,observe,instructions,evalAddrMode,
      grantAt,use,atOffset,reg,g,State.setPC,State.setMem,State.setPState,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,site,wordCanWrite,hs,choiceRows,serverPart,clientPart,pc]

theorem restWalk (k : Public) (s : CPU)
    (pc : s.pc = site k.entry 35) (out : reg s 2 = k.output)
    (word : reg s 3 = if k.server then 0x2072657672657320 else 0x20746e65696c6320)
    (wr : ∀ i ∈ wordOffsets, s.mem.canWrite (atOffset k.output i) 8 = true)
    (sep : s.mem.canWrite (atOffset k.output 120) 2 = true) :
    ∃ u, walk k.entry (numbered k 35 rest) s u ∧ u.pc = site k.entry 50 ∧
      reg u 1 = reg s 1 ∧ reg u 2 = atOffset k.output 122 ∧ reg u 4 = 32 ∧
      u.mem = lastMem s.mem k.output k.server := by
  change s.regs.regs 2#5 = k.output at out
  change s.regs.regs 3#5 = _ at word
  change s.mem.canWrite (k.output + 120#64) 2 = true at sep
  simp [site,atOffset] at pc
  have w12 : s.mem.canWrite (k.output + 96#64) 8 = true := wr 96 (by decide)
  have w13 : s.mem.canWrite (k.output + 104#64) 8 = true := wr 104 (by decide)
  have w14 : s.mem.canWrite (k.output + 112#64) 8 = true := wr 112 (by decide)
  simp (config := {decide := true, maxSteps := 1000000}) [runCons,runNil,numbered,Site.atKey,scalar,observe,instructions,evalAddrMode,
      grantAt,use,atOffset,reg,g,State.setPC,State.setMem,State.setPState,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,site,wordCanWrite,rest,pc,out,word,sep,
      w12,w13,w14]
  cases hs : k.server <;> rfl

end Quic.CvPut.ARM64
