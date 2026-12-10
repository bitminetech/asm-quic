import Expected.QuicHpMaskX86_64Call

namespace Quic.HpMask.X86_64
open X86

def runSequence (instructions : List Instr) (s : Cpu) : Cpu :=
  instructions.foldl (fun c inst => step inst c) s

/-- At every modeled prefix state, the bounded decoder reads the linked bytes
  from the modeled memory at RIP. This premise exposes the code-loading
  invariant needed when earlier instructions have modified writable memory. -/
def SequenceLoaded (profile : Profile) (base : Val) (instructions : List Instr) (s : Cpu) : Prop :=
  ∀ i : Fin instructions.length,
    fetch profile base (runSequence (instructions.take i.val) s) = some instructions[i.val]

def staging : List Instr := ((sites .linuxX86).take 22).map Site.instr

def finishing (s : Cpu) : List Instr :=
  let first := (((sites .linuxX86).drop 23).take 2).map Site.instr
  let copy := (((sites .linuxX86).drop 25).take 4).map Site.instr
  let epilogue := ((sites .linuxX86).drop 29).map Site.instr
  first ++ (if s.regs.rax = 0#64 then copy else []) ++ epilogue

def finish (s : Cpu) : Cpu := restore (commitMask s)

def FetchedSetupExpected : Prop :=
  ∀ profile base s, s.ms = none → SequenceLoaded profile base staging s →
    Replay profile base s staging.length (setup s)

def FetchedFinishExpected : Prop :=
  ∀ profile base s, s.ms = none → canonical (s.rip + 23#64) = true →
    canonical ((commitMask s).mem.readSize .q ((commitMask s).regs.rsp + 184#64)) = true →
    SequenceLoaded profile base (finishing s) s →
    Replay profile base s (finishing s).length (finish s)

end Quic.HpMask.X86_64
