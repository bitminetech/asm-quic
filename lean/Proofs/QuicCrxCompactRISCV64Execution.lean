import Proofs.QuicCrxCompactRISCV64Output

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


open Quic.Reference.CrxCompact

def updatedTrace (l : Load .linuxRV) (s : Guest) (last : Word) (n : Nat) :=
  validationTrace l s ++ ((decision l s last).1.map (plain l.actualEntry) ++
    (transferTrace l s ++ (rewriteTrace l.actualEntry (key l s).space (takenWord l s) n
      (copiedBlock l s) ++ exitTrace l 308)))

theorem updatedExecution (entry : Entered machine l s) (ctx : Changes l s last)
    (size : (countWord l s).toNat = n+1) : Terminal l s (updatedTrace l s last n) := by
  have checked := validate entry ctx.small ctx.pos
  rw [ctx.hit] at checked
  obtain ⟨c,run,init⟩ := checked
  have pc := ((decisionOutcome ctx.small ctx.pos ctx.hit).resolve_right (fun x => x.1 ctx.update)).2
  have guard : ∃ d : Cursor l s (decision l s last).2,
      Executes l s ((decision l s last).1.map (plain l.actualEntry)) c.cpu d.cpu ∧ AtEnd d last :=
    checkBounds entry c init
  rw [pc] at guard
  obtain ⟨d,guarded,post⟩ := guard
  obtain ⟨e,body,stable,mid⟩ := transfer entry ctx d post
  have rewrite := rewriteRanges entry e stable size (by have := ctx.small; omega)
  rw [mid] at rewrite
  obtain ⟨f,table,bytes⟩ := rewrite
  obtain ⟨t,finish,done,abi,statusEq,mem⟩ := runExit entry 308 f (.inr (.inr rfl))
  have start : withMachine s s.machine = s := by cases s; rfl
  have full := chainAppend run (chainAppend guarded (chainAppend body (chainAppend table finish)))
  rw [start] at full
  refine ⟨withMachine s t,full,done,Prod.ext ?_ ?_,abi⟩
  · rw [statusEq]
    change exitCode 308 = (expected (liveByte s s.machine) (key l s).space (key l s).block).1
    rw [Format.expectedStatus]
    change exitCode 308 = BitVec.ofNat 64 (status (inputState l s))
    rw [ctx.update.1]
    rfl
  · refine Eq.trans ?_ (bytes.trans (outputExpected entry ctx n size).2)
    funext a
    simp [machine,withMachine,liveByte,mem]

theorem updatedBound (ctx : Changes l s last) (size : (countWord l s).toNat = n+1) :
    (updatedTrace l s last n).length ≤ 128 + 7 * moved (machine.byte s) (key l s) := by
  have before := validationLength l s ctx.small
  have guard : (decision l s last).1.length ≤ 9 :=
    (boundsSites (baseWord l s) last (takenWord l s)).1
  have after := rewriteBound l.actualEntry (key l s).space (takenWord l s) n
    (copiedBlock l s) (by have := ctx.small; omega)
  have len : moved (machine.byte s) (key l s) = bodyLength l s := if_pos ctx.update
  simp only [updatedTrace,List.length_append,List.length_map,transferTrace,publishTrace,
    copyLength,exitTrace,List.length_cons,List.length_nil,len]
  omega

theorem updatedSafe (entry : Entered machine l s) (ctx : Changes l s last)
    (size : (countWord l s).toNat = n+1) :
    ∀ o ∈ updatedTrace l s last n, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o mem
  simp only [updatedTrace,List.mem_append] at mem
  rcases mem with h | h | h | h | h
  · exact validationSafe entry ctx.small ctx.pos o h
  · exact boundsSafe entry (baseWord l s) last (takenWord l s) o h
  · exact transferSafe entry ctx o h
  · exact rewriteSafe entry ctx size _ o h
  · exact exitSafe entry 308 (.inr (.inr rfl)) o h

end Quic.CrxCompact.RISCV64
