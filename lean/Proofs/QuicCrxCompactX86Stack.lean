import Proofs.QuicCrxCompactX86Rewrite

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private def keepsRsp : Instr → Bool
  | ⟨.mov _ (.reg r _) _, _⟩ => r != .rsp
  | ⟨.mov _ (.mem _) _, _⟩ => true
  | ⟨.movx _ _ _ r _, _⟩ => r != .rsp
  | ⟨.lea _ r _, _⟩ => r != .rsp
  | ⟨.bin _ _ (.reg r _) _, _⟩ => r != .rsp
  | ⟨.bin _ _ (.mem _) _, _⟩ => true
  | ⟨.un _ _ (.reg r _), _⟩ => r != .rsp
  | ⟨.shift _ _ (.reg r _) _, _⟩ => r != .rsp
  | ⟨.jcc _ _, _⟩ => true
  | ⟨.jmp (.rel _), _⟩ => true
  | _ => false

private theorem rowKeeps (j : Fin rows.length) : 1 < rows[j].2.2.len → keepsRsp rows[j].2.2 = true := by
  have all : ∀ j : Fin rows.length, 1 < rows[j].2.2.len → keepsRsp rows[j].2.2 = true := by decide +kernel
  exact all j

private theorem decodedRow {b : List UInt8} {d : Instr} (matchRow : decode b = some d) :
    ∃ j : Fin rows.length, rows[j].2.2 = d := by
  unfold decode at matchRow
  cases found : rows.find? (fun row => row.2.1 == b) with
  | none => simp [found] at matchRow
  | some row =>
    have inRows := List.mem_of_find?_eq_some found
    obtain ⟨j, bound, h⟩ := List.getElem_of_mem inRows
    exact ⟨⟨j, bound⟩, congrArg (·.2.2) h |>.trans (by simpa [found] using matchRow)⟩

private theorem regKeeps (r : GPR) (nr : r ≠ .rsp) (s : Regs) (v : Val) :
    (s.set r v).rsp = s.rsp := by
  cases r <;> simp_all [Regs.set]

private theorem haltKeeps (s : Cpu) (e : MsErr) : (s.halt e).regs.rsp = s.regs.rsp := by
  unfold Cpu.halt
  split <;> rfl

private theorem semanticsKeeps (d : Instr) (safe : keepsRsp d = true) (s : Cpu) (live : s.ms = none) :
    (X86.step d s).regs.rsp = s.regs.rsp := by
  rcases d with ⟨op, n⟩
  cases op <;> simp only [keepsRsp, Bool.false_eq_true, bne_iff_ne] at safe
  case' mov sz dst src =>
    cases dst <;> simp only [keepsRsp, Bool.false_eq_true, bne_iff_ne] at safe
  case' bin kind sz dst src =>
    cases dst <;> simp only [keepsRsp, Bool.false_eq_true, bne_iff_ne] at safe
    all_goals cases kind
  case' un kind sz dst =>
    cases dst <;> simp only [keepsRsp, Bool.false_eq_true, bne_iff_ne] at safe
    all_goals cases kind
  case' shift kind sz dst amt =>
    cases dst <;> simp only [keepsRsp, Bool.false_eq_true, bne_iff_ne] at safe
    all_goals cases kind
  case' jmp dst =>
    cases dst <;> simp only [keepsRsp, Bool.false_eq_true] at safe
  all_goals
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked,
      Cpu.writeMem, Cpu.undefBit, haltKeeps, regKeeps, safe]
    all_goals repeat' (first | rfl | split <;> simp_all [haltKeeps, regKeeps, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.writeMem, Cpu.undefBit])
    all_goals first
      | apply regKeeps; intro eq; subst_vars; contradiction
      | split <;> try simp only [haltKeeps]
    all_goals first | rfl | (apply regKeeps; intro eq; subst_vars; contradiction) | (split <;> simp [haltKeeps])
    all_goals apply regKeeps; intro eq; subst_vars; contradiction

theorem nonReturnStack {base stop : Word} {s t : State} {o : Observation}
    (step : step base stop s o t) (width : 1 < o.fetch.width) :
    t.cpu.regs.rsp = s.cpu.regs.rsp := by
  obtain ⟨_, live, i, fetch, _, obs, rfl⟩ := step
  unfold X86_64.fetch at fetch
  obtain ⟨j, hj⟩ := decodedRow fetch
  have len : 1 < i.len := by
    subst o
    exact width
  have keep : keepsRsp i = true := by
    rw [← hj] at len ⊢
    exact rowKeeps j len
  exact semanticsKeeps i keep s.cpu live

theorem chainStack {base stop : Word} {s t : State} {trace : List Observation}
    (run : Chain (step base stop) s trace t) (noReturn : ∀ o ∈ trace, 1 < o.fetch.width) :
    t.cpu.regs.rsp = s.cpu.regs.rsp := by
  induction run with
  | nil => rfl
  | next h tail ih =>
    exact (ih (fun o mem => noReturn o (.tail _ mem))).trans (nonReturnStack h (noReturn _ (.head _)))

end Quic.CrxCompact.X86_64
