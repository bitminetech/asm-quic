import Proofs.QuicStreamCreditARM64Commit

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def Raises (w : Word) (c : Credit) : Prop := threshold w c ∧ c.advertised < candidate w c

instance (w : Word) (c : Credit) : Decidable (Raises w c) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure StageReady (side : Side) (base : Address) (b : Buffers) (mem : Memory) : Prop where
  winRead : mem.canRead (address b.config side.windowOffset) 8 = true
  doneRead : mem.canRead (address (side.slot b) side.doneOffset) 8 = true
  maxRead : mem.canRead (side.maxAddress b) 8 = true
  flagRead : mem.canRead (side.flagsAddress b) 8 = true
  maxWrite : mem.canWrite (side.maxAddress b) 8 = true
  flagsWrite : mem.canWrite (side.flagsAddress b) 8 = true
  maxCode : CodeApart base (side.maxAddress b) 8
  flagCode : CodeApart base (side.flagsAddress b) 8
  separate : ApartWords (side.flagsAddress b) (side.maxAddress b)

def readCredit (side : Side) (mem : Memory) (b : Buffers) : Credit :=
  ⟨mem.read64 (address (side.slot b) side.doneOffset),
    mem.read64 (side.maxAddress b), mem.read64 (side.flagsAddress b)⟩

def Side.stageTrace (side : Side) (base : Address) (b : Buffers) (w : Word) (c : Credit) :
    List Access :=
  side.loadTrace base b ++ side.mathTrace base w c ++
    if Raises w c then side.commitTrace base b else []

def Side.stageMemory (side : Side) (mem : Memory) (b : Buffers) (w : Word) (c : Credit) :
    Memory :=
  if Raises w c then side.commitMemory mem b (candidate w c) c.flags else mem

theorem stage (side : Side) (base stop : Address) (s : Machine)
    (ready : Ready base stop s) (start : s.pc = site base side.firstLoad)
    (data : StageReady side base (buffers s) s.mem)
    (capReg : reg s 15 = maxWord)
    (flagReg : side = .stream → reg s 9 = (readCredit side s.mem (buffers s)).flags) :
    let w := s.mem.read64 (address (buffers s).config side.windowOffset)
    let c := readCredit side s.mem (buffers s)
    ∃ t, Walk base stop (side.stageTrace base (buffers s) w c) s t ∧
      t.pc = site base side.skip ∧ Ready base stop t ∧
      t.mem = side.stageMemory s.mem (buffers s) w c ∧
      buffers t = buffers s ∧ reg t 15 = maxWord ∧ preserved s t := by
  intro w c
  obtain ⟨u, walked, pcU, liveU, memU, wU, doneU, limitU, argsU, flagsU, capU, preserveU⟩ :=
    loadBlock side base stop s ready start data.winRead data.doneRead data.maxRead
  have readyU : Ready base stop u := ⟨memU ▸ ready.loaded, liveU, ready.apart⟩
  obtain ⟨v, mathWalk, pcV, liveV, memV, argsV, flagsV, capV, newV, preserveV⟩ :=
    mathBlock side base stop u readyU pcU w c wU doneU limitU (capU.trans capReg)
  have readyV : Ready base stop v := ⟨memV ▸ readyU.loaded, liveV, ready.apart⟩
  have memVS : v.mem = s.mem := memV.trans memU
  have argsVS : buffers v = buffers s := argsV.trans argsU
  have paths := walked.append mathWalk
  have effects := preserved_trans preserveU preserveV
  by_cases raise : Raises w c
  · have yes : threshold w c ∧ c.advertised < candidate w c := raise
    have startCommit : v.pc = site base (side.math + 8) := by
      simpa only [Side.mathDest, if_pos yes] using pcV
    have fReg (h : side = .stream) : reg v 9 = c.flags :=
      flagsV.trans (flagsU.trans (flagReg h))
    have fMem : v.mem.read64 (side.flagsAddress (buffers v)) = c.flags := by
      rw [memVS, argsVS]
      rfl
    have fRead : v.mem.canRead (side.flagsAddress (buffers v)) 8 = true := by
      rw [memVS, argsVS]; exact data.flagRead
    have mWrite : v.mem.canWrite (side.maxAddress (buffers v)) 8 = true := by
      rw [memVS, argsVS]; exact data.maxWrite
    have fWrite : v.mem.canWrite (side.flagsAddress (buffers v)) 8 = true := by
      rw [memVS, argsVS]; exact data.flagsWrite
    have codeMax : CodeApart base (side.maxAddress (buffers v)) 8 := argsVS ▸ data.maxCode
    have wordSep : ApartWords (side.flagsAddress (buffers v)) (side.maxAddress (buffers v)) :=
      argsVS ▸ data.separate
    obtain ⟨t, stores, pcT, liveT, memT, argsT, capT, preserveT⟩ :=
      commitBlock side base stop v readyV startCommit (candidate w c) c.flags (newV yes.1)
        fReg (fun _ => fMem) (fun _ => fRead) mWrite fWrite codeMax wordSep
    have memChanged : t.mem = side.commitMemory s.mem (buffers s) (candidate w c) c.flags := by
      rw [memT, memVS, argsVS]
    have imageT : HasImage base t.mem := by
      rw [memChanged]
      exact image_write64 (image_write64 ready.loaded data.maxCode _) data.flagCode _
    have committed : Walk base stop (side.commitTrace base (buffers s)) v t := argsVS ▸ stores
    refine ⟨t, ?_, pcT, ⟨imageT, liveT, ready.apart⟩, ?_, argsT.trans argsVS,
      capT.trans capV, preserved_trans effects preserveT⟩
    · simpa only [Side.stageTrace, if_pos raise] using paths.append committed
    · simpa only [Side.stageMemory, if_pos raise] using memChanged
  · refine ⟨v, ?_, ?_, readyV, ?_, argsVS, capV, effects⟩
    · simpa only [Side.stageTrace, if_neg raise, List.append_nil] using paths
    · simpa only [Side.mathDest, if_neg (show ¬ (threshold w c ∧ c.advertised < candidate w c) from raise)] using pcV
    · simpa only [Side.stageMemory, if_neg raise] using memVS

end Quic.StreamCredit.ARM64
