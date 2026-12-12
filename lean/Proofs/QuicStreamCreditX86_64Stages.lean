import Proofs.QuicStreamCreditX86_64Commit

namespace Quic.StreamCredit.X86_64
open X86 Baseline

def Raises (w : Word) (c : Credit) : Prop := threshold w c ∧ c.advertised < candidate w c

instance (w : Word) (c : Credit) : Decidable (Raises w c) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure StageReady (side : Side) (base : Address) (b : Buffers) : Prop where
  maxCode : CodeApart base (side.maxAddress b) 8
  flagCode : CodeApart base (side.flagsAddress b) 8
  separate : ApartWords (side.flagsAddress b) (side.maxAddress b)

def readCredit (side : Side) (mem : Mem) (b : Buffers) : Credit :=
  ⟨mem.readSize .q (address (side.slot b) side.doneOffset),
    mem.readSize .q (side.maxAddress b), mem.readSize .q (side.flagsAddress b)⟩

def Side.stageTrace (side : Side) (base : Address) (b : Buffers) (w : Word) (c : Credit) :
    List Access :=
  side.loadTrace base b ++ side.mathTrace base w c ++
    if Raises w c then side.commitTrace base b else []

def Side.stageMemory (side : Side) (mem : Mem) (b : Buffers) (w : Word) (c : Credit) : Mem :=
  if Raises w c then side.commitMemory mem b (candidate w c) c.flags else mem

theorem stage (side : Side) (base stop : Address) (s : Cpu)
    (ready : Ready base stop s) (start : s.rip = address base side.firstLoad)
    (data : StageReady side base (buffers s)) (capReg : s.regs.r11 = maxWord)
    (flagReg : side = .stream → s.regs.rax = (readCredit side s.mem (buffers s)).flags) :
    let w := s.mem.readSize .q (address (buffers s).config side.windowOffset)
    let c := readCredit side s.mem (buffers s)
    ∃ t, Walk base stop (side.stageTrace base (buffers s) w c) s t ∧
      t.rip = address base side.skip ∧ Ready base stop t ∧
      t.mem = side.stageMemory s.mem (buffers s) w c ∧ buffers t = buffers s ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.r11 = maxWord ∧ preserved s t := by
  intro w c
  obtain ⟨u, walked, pcU, liveU, memU, wU, doneU, limitU, argsU, spU, flagsU, capU, preserveU⟩ :=
    loadBlock side base stop s ready start
  have readyU : Ready base stop u := ⟨memU ▸ ready.loaded, liveU, ready.apart, ready.canonical⟩
  obtain ⟨v, mathWalk, pcV, liveV, memV, argsV, spV, flagsV, capV, newV, preserveV⟩ :=
    mathBlock side base stop u readyU pcU w c wU doneU limitU (capU.trans capReg)
  have readyV : Ready base stop v := ⟨memV ▸ readyU.loaded, liveV, ready.apart, ready.canonical⟩
  have memVS : v.mem = s.mem := memV.trans memU
  have argsVS : buffers v = buffers s := argsV.trans argsU
  have paths := walked.append mathWalk
  have effects := preserved_trans preserveU preserveV
  by_cases raise : Raises w c
  · have yes : threshold w c ∧ c.advertised < candidate w c := raise
    have startCommit : v.rip = address base (side.math + 30) := by
      simpa only [Side.mathDest, if_pos yes] using pcV
    have fReg (h : side = .stream) : v.regs.rax = c.flags :=
      flagsV.trans (flagsU.trans (flagReg h))
    have fMem : v.mem.readSize .q (side.flagsAddress (buffers v)) = c.flags := by
      rw [memVS, argsVS]
      rfl
    have codeMax : CodeApart base (side.maxAddress (buffers v)) 8 := argsVS ▸ data.maxCode
    have wordSep : ApartWords (side.flagsAddress (buffers v)) (side.maxAddress (buffers v)) :=
      argsVS ▸ data.separate
    obtain ⟨t, stores, pcT, liveT, memT, argsT, spT, capT, preserveT⟩ :=
      commitBlock side base stop v readyV startCommit (candidate w c) c.flags newV
        fReg (fun _ => fMem) codeMax wordSep
    have memChanged : t.mem = side.commitMemory s.mem (buffers s) (candidate w c) c.flags := by
      rw [memT, memVS, argsVS]
    have imageT : HasImage base t.mem := by
      rw [memChanged]
      exact keepImage (keepImage ready.loaded data.maxCode) data.flagCode
    have committed : Walk base stop (side.commitTrace base (buffers s)) v t := argsVS ▸ stores
    refine ⟨t, ?_, pcT, ⟨imageT, liveT, ready.apart, ready.canonical⟩, ?_, argsT.trans argsVS,
      spT.trans (spV.trans spU), capT.trans capV, preserved_trans effects preserveT⟩
    · simpa only [Side.stageTrace, if_pos raise] using paths.append committed
    · simpa only [Side.stageMemory, if_pos raise] using memChanged
  · refine ⟨v, ?_, ?_, readyV, ?_, argsVS, spV.trans spU, capV, effects⟩
    · simpa only [Side.stageTrace, if_neg raise, List.append_nil] using paths
    · simpa only [Side.mathDest, if_neg (show ¬ (threshold w c ∧ c.advertised < candidate w c) from raise)] using pcV
    · simpa only [Side.stageMemory, if_neg raise] using memVS

end Quic.StreamCredit.X86_64
