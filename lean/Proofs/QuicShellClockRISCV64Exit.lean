import Proofs.QuicShellClockRISCV64Branches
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



open Quic.ShellClock (Bytes)

structure Filling (c : Layout) (p : Key) (s : RAMMachine) (now unix : Word) (xs : Bytes)
    (t : RAMMachine) : Prop extends At c p s t 13 108 where
  arg : t.regs.get? .x9 = some p.arg
  index : t.regs.get? .x18 = some (BitVec.ofNat 64 xs.length)
  nowWord : word t (c.physical p.arg) = now
  unixWord : word t (c.physical (p.arg+8)) = unix
  data : ∀ i (hi : i < xs.length), t.mem[(c.physical (plus p.arg (16 + i))).toNat]? = some xs[i]

theorem fail_linux (e : Loaded c l p s) (h : At c p s t 13 152) :
    Executes (engine c p) p.ret t [] (Clock.failPath .linuxRV p)
      (Clock.Exit (model c) p s none) := by
  obtain ⟨step,f⟩ := step152 e h
  have code := updateHit p t 152 2 .x10 9 (by decide)
  obtain ⟨u,tail,out,back,abi,status,_⟩ := epilogue e f code
  apply (step.append tail).thenRun (ys := [])
  exact .done back ⟨abi,⟨out.stable.resident,out.frame⟩,status,by intro tick eq; cases eq⟩

theorem ok_linux (e : Loaded c l p s) (now unix : Word) (xs : Bytes)
    (h : Filling c p s now unix xs t) (size : xs.length = 32) :
    Executes (engine c p) p.ret t [] (Clock.okPath .linuxRV p)
      (Clock.Exit (model c) p s (some ⟨now,unix,xs⟩)) := by
  obtain ⟨s0,h0⟩ := step108 e h.toAt
  let a := update p t 108 4 .x5 32
  have idx : a.regs.get? .x18 = some 32 := by
    rw [show a.regs.get? .x18 = t.regs.get? .x18 from
      updateOther p t 108 4 .x5 .x18 32 (by decide) (by decide) (by decide),h.index,size]
    rfl
  obtain ⟨s1,h1⟩ := take112 e h0 32 idx 32 (updateHit p t 108 4 .x5 32 (by decide)) (by decide)
  let b := branch p a 112 4 148 true
  obtain ⟨s2,h2⟩ := step148 e h1
  let d := update p b 148 2 .x10 0
  obtain ⟨s3,h3⟩ := take150 e h2
  have code := (branchOther p d 150 2 154 true .x10 (by decide) (by decide)).trans
    (updateHit p b 148 2 .x10 0 (by decide))
  obtain ⟨u,tail,out,back,abi,status,mem⟩ := epilogue e h3 code
  apply (s0.append (s1.append (s2.append (s3.append tail)))).thenRun (ys := [])
  refine .done back ⟨abi,⟨out.stable.resident,out.frame⟩,status,?_⟩
  intro tick eq
  cases eq
  have same : u.mem = t.mem := mem
  refine ⟨congrArg some ((wordCongr (s := t) (t := u) (a := c.physical p.arg)
    (fun i _ => by rw [same])).trans h.nowWord),congrArg some
    ((wordCongr (s := t) (t := u) (a := c.physical (p.arg+8))
      (fun i _ => by rw [same])).trans h.unixWord),size,?_⟩
  intro i hi
  change u.mem[(c.physical (plus p.arg (16 + i))).toNat]? = _
  rw [same]
  exact h.data i hi

end Quic.ShellTime.RISCV64.ClockProof
