import Proofs.QuicShellClockRISCV64Calc
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}



theorem step76 (e : Loaded c l p s) (f : At c p s t 13 76)
    (arg : t.regs.get? .x9 = some p.arg) (v : Word) (value : t.regs.get? .x5 = some v) :
    ∃ z, Segment (engine c p) p.ret t [cpu .clock .linuxRV p 76 4 (.buffer .write 0 8)] z ∧
      At c p s z 13 80 ∧ z.regs.get? .x9 = some p.arg ∧
      z.mem = (patchWord t (c.physical (plus p.arg 0)) v).mem := by
  let u := stage p t 76 4
  let out := patchWord u (c.physical (plus p.arg 0)) v
  let z := put out .PC (plus p.entry 80)
  have fu := f.toSaved.nextPC 76 4
  have fit : AlignedWord 0 := by unfold AlignedWord;decide
  have saved : Saved c p s out 13 := fu.output e 0 fit v
  have hu : u.regs.get? .x9 = some p.arg :=
    (read_put_other _ .nextPC .x9 _ (by decide)).trans arg
  have hv : u.regs.get? .x5 = some v :=
    (read_put_other _ .nextPC .x5 _ (by decide)).trans value
  have grant := e.contextWrite u fu.stable 0 fit
  have effect : (executeSite (.STORE (0, r 5, r 9, 8))).run u = .ok (.Retire_Success ()) out :=
    run_store_word (r 5) 0 grant (alignedOffset _ 0 e.geometry.aligned (by decide))
      _ (read9 _ _ hu) rfl (read5 _ _ hv)
  have npc : out.regs.get? .nextPC = some (plus p.entry 80) := by
    unfold out;rw [wordRegs];exact read_put _ _ _
  have event : observe .clock p t = some ⟨plus p.entry 76,4,[(.write,plus p.arg 0,8)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 76 (by decide)]
    unfold observeAt
    simp only [arg];rfl
  have step := retireAt e f.stable f.pc (by decide) (decoded76 e f) effect npc
  refine ⟨z,cpuStep e (by decide) f.pc (by decide) event step (.nil _),
    ⟨saved.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_,?_⟩
  · unfold z out
    rw [read_put_other _ .PC .x2 _ (by decide),wordRegs]
    unfold u stage; rw [read_put_other _ .nextPC .x2 _ (by decide)]
    exact f.sp
  · unfold z out
    rw [read_put_other _ .PC .x9 _ (by decide),wordRegs]
    exact hu
  · rfl

theorem step102 (e : Loaded c l p s) (f : At c p s t 13 102)
    (arg : t.regs.get? .x9 = some p.arg) (v : Word) (value : t.regs.get? .x5 = some v) :
    ∃ z, Segment (engine c p) p.ret t [cpu .clock .linuxRV p 102 4 (.buffer .write 8 8)] z ∧
      At c p s z 13 106 ∧ z.regs.get? .x9 = some p.arg ∧
      z.mem = (patchWord t (c.physical (plus p.arg 8)) v).mem := by
  let u := stage p t 102 4
  let out := patchWord u (c.physical (plus p.arg 8)) v
  let z := put out .PC (plus p.entry 106)
  have fu := f.toSaved.nextPC 102 4
  have fit : AlignedWord 8 := by unfold AlignedWord;decide
  have saved : Saved c p s out 13 := fu.output e 8 fit v
  have hu : u.regs.get? .x9 = some p.arg :=
    (read_put_other _ .nextPC .x9 _ (by decide)).trans arg
  have hv : u.regs.get? .x5 = some v :=
    (read_put_other _ .nextPC .x5 _ (by decide)).trans value
  have grant := e.contextWrite u fu.stable 8 fit
  have effect : (executeSite (.STORE (8, r 5, r 9, 8))).run u = .ok (.Retire_Success ()) out :=
    run_store_word (r 5) 8 grant (alignedOffset _ 8 e.geometry.aligned (by decide))
      _ (read9 _ _ hu) rfl (read5 _ _ hv)
  have npc : out.regs.get? .nextPC = some (plus p.entry 106) := by
    unfold out;rw [wordRegs];exact read_put _ _ _
  have event : observe .clock p t = some ⟨plus p.entry 102,4,[(.write,plus p.arg 8,8)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 102 (by decide)]
    unfold observeAt
    simp only [arg];rfl
  have step := retireAt e f.stable f.pc (by decide) (decoded102 e f) effect npc
  refine ⟨z,cpuStep e (by decide) f.pc (by decide) event step (.nil _),
    ⟨saved.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_,?_⟩
  · unfold z out
    rw [read_put_other _ .PC .x2 _ (by decide),wordRegs]
    unfold u stage; rw [read_put_other _ .nextPC .x2 _ (by decide)]
    exact f.sp
  · unfold z out
    rw [read_put_other _ .PC .x9 _ (by decide),wordRegs]
    exact hu
  · rfl

end Quic.ShellTime.RISCV64.ClockProof
