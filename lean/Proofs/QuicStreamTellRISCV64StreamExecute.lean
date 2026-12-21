import Proofs.QuicStreamTellRISCV64StreamAdmit

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l inner : Load .linuxRV} {s t u : RAMMachine}
  {i : Fin 5} {out : Quic.Baseline.Address} {es : StreamLog}

open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)
variable {m : Bytes} {slots : List (Nat × Quic.Baseline.Address)} {q : Request}

structure StreamReturn (a : Invocation) (s t : RAMMachine) (i : Fin 5) : Prop where
  status : t.regs.get? .x10 = some 0
  frame : PlatformFrame a t
  pc : t.regs.get? .PC = some (continuation (a.calls (streamSite .linuxRV i)))
  sp : t.regs.get? .x2 = some (childSP .linuxRV a.b)
  keep : ∀ j : Register, j ≠ .PC → j ≠ .nextPC → j ≠ .x5 → j ≠ .x6 → j ≠ .x7 → j ≠ .x10 → j ≠ .x11 → j ≠ .x12 → j ≠ .x13 → j ≠ .x14 → j ≠ .x15 →
    t.regs.get? j = s.regs.get? j

theorem AtStream.execute (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    (data : HandleData a.b (bytes a s) q) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (rest : Children RAMMachine) :
    ∃ es t, Route engine .linuxRV a.b (streamChildren a inner rest) [.nested .streamHandle (.inl es)] s t ∧
      StreamReturn a s t i ∧ Installed .linuxRV a.b (written m out q.stream) (bytes a t) slots ∧
      es.length ≤ 31 ∧ StreamRun a inner i out s t es := by
  obtain ⟨entry,map⟩ := k.establishEntry e z data
  obtain ⟨call,⟨t,path⟩,complete⟩ := StreamHandle.RISCV64.complete _ _ _ entry
  have run : StreamRun a inner i out s t (StreamHandle.RISCV64.CallTrace inner (streamCall a i out s)) :=
    ⟨entry,call,path⟩
  have len := StreamHandle.RISCV64.linux_equal.terminationAndBounds.2 _ _ _ entry call _ _ path
  obtain ⟨_,status,pc,_,sp,mem,_,keep,_⟩ := complete _ _ path
  rw [map] at mem
  have after := (savedBank e.geometry i bank).writeList e.geometry k.dst (k.afterBytes e data mem)
  have resident := (k.stageFrame e 11).patch e out q.stream k.writable
  have eq := mem.trans (k.afterPatch e data)
  refine ⟨_,t,run.nested e rest k.pc,⟨status,?_,pc,sp,keep⟩,after,Nat.le_of_eq len,run⟩
  refine ⟨?_,?_,?_⟩
  · intro r hr
    refine (k.frame.regs r hr).trans (Eq.symm (keep r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
    all_goals intro eq;subst r;apply hr;simp [platformReg,volatileReg,ScratchRegister]
  · intro j hj
    rw [eq];exact resident.ram j hj
  · intro j hj
    rw [eq];exact resident.retains j hj
end Quic.StreamTell.RISCV64
