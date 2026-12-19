import Proofs.QuicTPReadX86CIDCertify

namespace Quic.TPRead.X86_64
open X86 Quic.Baseline Quic.CidIs.X86_64
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem compareDF {s : Cpu} {base : Address} {op : Instr}
    (live : s.ms = none) (loaded : Quic.CidIs.X86_64.fetch base s = some op) :
    (step op s).flags.df = s.flags.df := by
  unfold Quic.CidIs.X86_64.fetch at loaded
  generalize eq : rows.find? (fun row => row.1 == (s.rip - base).toNat) = answer at loaded
  cases answer with
  | none => simp at loaded
  | some row =>
    have member := List.mem_of_find?_eq_some eq
    simp at loaded
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp at loaded
    all_goals rw [← loaded.2]
    all_goals simp [step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Operand.isImm,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Cpu.popValue,
      Cpu.writeOperand,Cpu.setReg,Cpu.writeMem,Cpu.undefBit,Cpu.halt]
    all_goals repeat' first | rfl | split

private theorem equalDF {s : Cpu} {base : Address} {op : Instr}
    (live : s.ms = none) (loaded : Quic.Equal.X86_64.fetch base s = some op) :
    (step op s).flags.df = s.flags.df := by
  simp only [Quic.Equal.X86_64.fetch,Quic.Equal.X86_64.decode] at loaded
  obtain ⟨row,found,rfl⟩ := Option.map_eq_some_iff.mp loaded
  have member := List.mem_of_find?_eq_some found
  have code := List.mem_map_of_mem (f := Prod.snd) member
  open Quic.Equal.X86_64 in
    change row.2 ∈ [opAt 0,opAt 3,opAt 9,opAt 12,opAt 14,opAt 17,opAt 21,opAt 24,opAt 27,opAt 30,opAt 33,opAt 36,opAt 38,opAt 43,opAt 47,opAt 50,opAt 59,opAt 65,opAt 67] at code
  simp only [List.mem_cons,List.not_mem_nil,or_false] at code
  rcases code with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  all_goals rw [eq]
  all_goals simp [Quic.Equal.X86_64.opAt,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Operand.isImm,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Cpu.popValue,
    Cpu.writeOperand,Cpu.setReg,Cpu.writeMem,Cpu.undefBit,Cpu.halt]
  all_goals repeat' first | rfl | split

theorem cidDirection {s t : Cpu} {base tail : Address} {es}
    (h : Quic.CidIs.X86_64.Invocation base tail es s t) : t.flags.df = s.flags.df := by
  have prefixDF {u v : Cpu} {xs} (run : Executes base xs u v) : v.flags.df = u.flags.df := by
    induction run with
    | stop => rfl
    | next live loaded _ ih => exact ih.trans (compareDF live loaded)
  have tailDF {u v : Cpu} {xs} (run : Quic.Equal.X86_64.Executes tail xs u v) : v.flags.df = u.flags.df := by
    induction run with
    | stop => rfl
    | next live loaded _ ih => exact ih.trans (equalDF live loaded)
  cases h with
  | direct run => exact prefixDF run
  | tail run _ rest => exact (tailDF rest).trans (prefixDF run)

end Quic.TPRead.X86_64
