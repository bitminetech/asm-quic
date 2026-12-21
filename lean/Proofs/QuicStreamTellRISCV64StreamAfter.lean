import Proofs.QuicStreamTellRISCV64InnerGrant

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {out : Address}
    {q : Request} {i : Fin 5} {inner : Load .linuxRV}

open Quic.StreamHandle.RISCV64 (site beforeEffect finishStage beforeFinishEffect snapshot)
open Quic.StreamFree.Registered (wordAt written wordPreserved wordWritten)
open Quic.HeapAlloc (Bytes)
open Quic.TPRead.Registered (readsImage)

open Quic.StreamHandle.RISCV64 (afterMemory outputWord savedMachine)

theorem AtStream.afterPatch (k : AtStream a i s out) (e : Loaded l a)
    (data : HandleData a.b (bytes a s) q) :
    afterMemory (streamCall a i out s) (mapping a s) =
      (patchWord (StreamHandle.RISCV64.stage (streamCall a i out s) 11) (a.physical out) q.stream).mem := by
  let c := streamCall a i out s
  have value : outputWord c (mapping a s) = q.stream := by
    rw [outputWord,streamInput e.geometry data]
    exact data.streamValue
  change afterMemory c (mapping a s) = _
  unfold afterMemory
  rw [value]
  have same (u v : RAMMachine) (mem : u.mem = v.mem) :
      (patchWord u (a.physical out) q.stream).mem = (patchWord v (a.physical out) q.stream).mem := by
    unfold patchWord
    generalize List.range 8 = is
    induction is generalizing u v with
    | nil => exact mem
    | cons j js ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [patchRAM,mem]
  exact same _ _ handleSaved.symm

theorem AtStream.afterBytes (k : AtStream a i s out) (e : Loaded l a)
    (data : HandleData a.b (bytes a s) q) (mem : t.mem = afterMemory (streamCall a i out s) (mapping a s)) :
    bytes a t = written (stackImage a i (bytes a s)) out q.stream := by
  have at11 : bytes a (StreamHandle.RISCV64.stage (streamCall a i out s) 11) = stackImage a i (bytes a s) :=
    (bytes_mem_congr handleSaved).trans (savedBytes e s i out)
  exact (bytes_mem_congr (mem.trans (k.afterPatch e data))).trans
    ((handleStore e _ q.stream k.writable).trans (congrArg (fun m => written m out q.stream) at11))

theorem AtStream.linkValue (k : AtStream a i s out) (e : Loaded l a)
    (data : HandleData a.b (bytes a s) q) (mem : t.mem = afterMemory (streamCall a i out s) (mapping a s)) :
    mappedBytes (mapping a t) (handleStack a.b+24) 8 = continuation (a.calls (streamSite .linuxRV i)) := by
  have g := e.geometry
  have hit := (g.handleWord (d := 24) (by decide)).1
  have fit : (handleStack a.b+24).toNat+8 ≤ 2^64 := subvalid g.scratch hit
  rw [mappedWord fit (k.afterBytes e data mem)]
  refine (sameWord g.scratch hit ?_).trans (savedWords g i (bytes a s)).2.2
  intro v hv
  apply writeListOutside k.dst
  intro inside
  exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
    v inside (submem (Geometry.scratchStack _ _) hv)

theorem AtStream.afterFrame (k : AtStream a i s out) (e : Loaded l a)
    (data : HandleData a.b (bytes a s) q) (mem : t.mem = afterMemory (streamCall a i out s) (mapping a s))
    (regs : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x5 → r ≠ .x6 →
      r ≠ .x7 → r ≠ .x15 → t.regs.get? r =
        (StreamHandle.RISCV64.stage (streamCall a i out s) 11).regs.get? r) :
    PlatformFrame a t := by
  have old := k.stageFrame e 11
  have frame := old.patch e out q.stream k.writable
  have eq := mem.trans (k.afterPatch e data)
  refine ⟨?_,?_,?_⟩
  · intro r away
    refine (old.regs r away).trans (Eq.symm (regs r ?_ ?_ ?_ ?_ ?_ ?_ ?_))
    all_goals intro eq;subst r;apply away;simp [platformReg,volatileReg,ScratchRegister]
  · intro j hj
    rw [eq];exact frame.ram j hj
  · intro j hj
    rw [eq];exact frame.retains j hj

theorem finishFrame (f : PlatformFrame a t) (j : Nat) :
    PlatformFrame a (finishStage (streamCall a i out s) t j) := by
  induction j with
  | zero => exact f
  | succ j ih =>
    let c := streamCall a i out s
    have atPC : PlatformFrame a (beforeFinishEffect c t j) :=
      ih.update .nextPC _ (by simp [platformReg,volatileReg,ScratchRegister])
    rw [finishStage]
    apply PlatformFrame.update _ _ _ (by simp [platformReg,volatileReg,ScratchRegister])
    change PlatformFrame a (StreamHandle.RISCV64.finishEffect c j (beforeFinishEffect c t j))
    cases j
    · exact atPC.update .x1 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i j
    cases j
    · exact atPC.update .x2 _ (by simp [platformReg,volatileReg,ScratchRegister])
    · exact atPC.update .nextPC _ (by simp [platformReg,volatileReg,ScratchRegister])

end Quic.StreamTell.RISCV64
