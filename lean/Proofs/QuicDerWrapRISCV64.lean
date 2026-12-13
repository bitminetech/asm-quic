import Proofs.QuicDerWrapRISCV64Trace

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerWrap.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

structure Execution (l : Load .linuxRV) (s : Guest) where
  terminal : Guest
  run : machine.run l s (trace (key l s)) terminal
  status : machine.status terminal = 0
  abi : machine.abi l s terminal
  result : OutputAgrees machine (key l s) s terminal
  frame : Frame machine (key l s) s terminal

theorem execute {l s} (h : Loaded l s) : Nonempty (Execution l s) := by
  let b := l.actualEntry
  let r := continuation l
  let k := key l s
  let n := k.count
  let result := copyMem k s (initialMemory k s) n
  obtain ⟨a, ea, ha⟩ := readPrefix h
  obtain ⟨p, ep, hp⟩ := prepareHeader h ha
  obtain ⟨q, eq, hq, mq⟩ := publishHeader h hp
  obtain ⟨v, ev, hv, mv⟩ := copyLoop h (initialMemory k s) hq mq n (Nat.le_refl _)
  have pc : v.regs.get? .PC = some (address b 102) := by simpa [n,k] using hv.pc
  let u := advance v .x10 0 (address b 104)
  have eu : Executes [event b 102] v u :=
    stepAdd h AddAt.result rfl hv.frame.1 pc 0 (runZero _ _)
  have fu := hv.frame.advance .x10 0 (address b 104) (by simp [ScratchRegister])
  let t := setPCs u r
  have et := stepReturn h fu.1 (atAdvance _ _ _ _)
  have ft := fu.pcs r
  let guest : Guest := {s with machine := t}
  have mem : t.mem = result.mem := mv
  have byte (a : Address) : liveByte guest t a = liveByte s result a := by
    simp [liveByte,guest,mem]
  have runs : Executes (trace k) s.machine t := by
    simpa only [trace, events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using
      ((((ea.append ep).append eq).append ev).append eu).append et
  have w : machine.word guest k.written = BitVec.ofNat 64 (size k) := by
    change mappedBytes (view guest t) k.written 8 = _
    have vEq : view guest t = view s result := by
      simp only [view, guest]
      congr 1
      funext addr
      exact byte addr
    rw [vEq]
    exact writtenOther h n (Nat.le_refl _)
  have headerEq : snapshot (machine.byte guest) (output k) (headerSize n) = headerBytes k s := by
    apply List.ext_getElem
    · simp [snapshot_length,headerBytes,n]
    · intro i hi hi'
      have il : i < headerSize n := by simpa only [snapshot_length] using hi
      rw [snapshot_item]
      change UInt8.ofBitVec (liveByte guest t (address (output k) i)) = _
      rw [byte, encodedByte h n (Nat.le_refl _) i il]
  have payload : ∀ i < n, machine.byte guest (address (output k) (headerSize n + i)) =
      machine.byte s (address (input k) i) := by
    intro i hi
    change liveByte guest t _ = _
    rw [byte]
    exact copiedByte h n (Nat.le_refl _) i hi
  have frameFacts : frame s guest := ⟨ft.1,ft.2,rfl⟩
  have outside : ∀ a, ¬(writtenRegion k).Contains a → ¬(outputRegion k).Contains a →
      machine.byte guest a = machine.byte s a := by
    intro a ow od
    change liveByte guest t a = _
    rw [byte]
    exact otherByte h a od ow
  have resultCorrect : OutputAgrees machine k s guest :=
    output_of_bytes (m := machine) k s guest w headerEq payload
  refine ⟨⟨guest, ⟨runs,atSetPCs _ _,beforeReturn h.geometry,rfl⟩, ?_,
    ⟨atSetPCs _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), frameFacts⟩,
    resultCorrect, ⟨frameFacts,outside⟩⟩⟩
  change reg t .x10 = 0
  unfold reg
  simp [t,u,setPCs,advance,read_put,read_put_other]

private theorem outcome (h : Loaded l s) (run : machine.run l s es t) :
    ∃ ex : Execution l s, es = trace (key l s) ∧ t = ex.terminal := by
  obtain ⟨ex⟩ := execute h
  obtain ⟨ev, cpu⟩ := run.1.unique ex.run.1 run.2.1 ex.run.2.1 run.2.2.1 ex.run.2.2.1
  have eq : t = ex.terminal := by
    have related := run.2.2.2.trans ex.run.2.2.2.symm
    have eq := congrArg (fun g : Guest => {g with machine := t.machine}) related
    have left : {t with machine := t.machine} = t := by cases t; rfl
    have right : {ex.terminal with machine := ex.terminal.machine} = ex.terminal := by
      cases ex.terminal
      rfl
    change {t with machine := t.machine} = {ex.terminal with machine := t.machine} at eq
    rw [left, cpu, right] at eq
    exact eq
  exact ⟨ex,ev,eq⟩

private theorem allRuns : Across machine (Facts machine) := by
  intro l s es t h run
  obtain ⟨ex,rfl,rfl⟩ := outcome h run
  have scope := traceScope h.geometry
  exact ⟨ex.status,ex.result,ex.frame,ex.abi,h.borrowed,
    fun e he => (scope e he).1,traceBound _,fun e he => (scope e he).2⟩

theorem linux_equal : LinuxExpected := by
  apply completed machine
  · intro load
    rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
    ac_rfl
  · intro l s h
    obtain ⟨ex⟩ := execute h
    exact ⟨_,ex.terminal,ex.run⟩
  · exact allRuns
  · intro l l' s s' es es' t t' entry entry' run run' publicEq
    obtain ⟨_, eq, _⟩ := outcome entry run
    obtain ⟨_, eq', _⟩ := outcome entry' run'
    rw [eq,eq']
    exact congrArg trace publicEq

end Quic.DerWrap.RISCV64
