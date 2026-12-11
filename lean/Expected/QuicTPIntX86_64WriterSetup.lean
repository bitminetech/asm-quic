import Expected.QuicTPIntX86_64Prefix

namespace Quic.TPInt.X86_64

open X86

def writerBase (base : Val) : Val := base - 0x4070

def writerSetupOffset (stage : Fin 3) : Nat := if stage.val = 2 then 197 else 47 + 76 * stage.val

def writerSetupPCs (base : Val) (stage : Fin 3) : List Val :=
  [0, 5, 14, 19, 24, 29, 34].map (fun n => address base (writerSetupOffset stage + n))

def writerSetupMem (m : Mem) (sp value dest resume : Val) : Mem :=
  writeWords m [(sp+64,value), (sp+72,8), (sp+96,dest), (sp - 8,resume)]

def WriterSetupExpected : Prop :=
  ∀ (base : Val) (stage : Fin 3) (s : Cpu),
    s.rip = address base (writerSetupOffset stage) →
    s.ms = none →
    memoryImage base s.mem = bytes →
    apart base 318 (s.regs.rsp - 8) 112 →
    canonical (writerBase base) = true →
    ∃ t, Fetched base s (writerSetupPCs base stage) t ∧
      t = { s with
        regs := {s.regs with rdi := s.regs.rsp + 64, rsi := s.regs.rsp + 72, rdx := s.regs.rsp + 80, rsp := s.regs.rsp - 8}
        rip := writerBase base
        mem := writerSetupMem s.mem s.regs.rsp s.regs.rsi s.regs.rdi
          (address base (writerSetupOffset stage + 39)) }

end Quic.TPInt.X86_64
