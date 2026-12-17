import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Emit
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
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




open Quic.ShellWait (delay)




open Quic.ShellWait (Resources)




open Quic.ShellSockaddr.RISCV64 (read patch patchLookup patchOutside)






theorem slot (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    (us i : Nat) (u : RAMMachine) (h : Loop c p s w us i 120 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine c p) p.ret u (Wait.testPlan p .linuxRV ++ Wait.slotPlan p i .linuxRV) t ∧
      Loop c p s w us (i+1) 120 t := by
  obtain ⟨a,test,ha⟩ := loop_linux e input h lt
  obtain ⟨b,fetch,hb,x⟩ := load e input ha lt
  obtain ⟨d,addr,hd,y,ptr⟩ := address e input hb lt x
  obtain ⟨v,stores,hv,arg,time,cnt,idx,rows⟩ := emit e input hd lt y ptr
  let j := BitVec.ofNat 64 i
  obtain ⟨inc,hi⟩ := step158 e hv j idx
  let z := update p v 158 2 .x20 (j+1)
  obtain ⟨back,hz⟩ := take160 e hi
  let out := branch p z 160 2 120 true
  have keep (q : Register) (hp : q ≠ .PC) (hn : q ≠ .nextPC) (ne : q ≠ .x20) :
      out.regs.get? q = v.regs.get? q :=
    (branchOther p z 160 2 120 true q hp hn).trans
      (updateOther p v 158 2 .x20 q (j+1) hp ne hn)
  refine ⟨out,test.append (fetch.append (addr.append (stores.append (inc.append back)))),
    ⟨hz,(keep .x9 (by decide) (by decide) (by decide)).trans arg,
      ⟨time.1,time.2⟩,(keep .x19 (by decide) (by decide) (by decide)).trans cnt,?_,?_⟩⟩
  · rw [BitVec.ofNat_add]
    exact (branchOther p z 160 2 120 true .x20 (by decide) (by decide)).trans
      (updateHit p v 158 2 .x20 (j+1) (by decide))
  · intro k hk hk';exact rows k hk hk'

theorem exit (e : Loaded c l p s) (h : At c p s u 13 180) :
    Executes (engine c p) p.ret u [] (Wait.finishPath .linuxRV p) (Wait.Exit (model c) p s) := by
  obtain ⟨step,h'⟩ := step180 e h
  obtain ⟨t,tail,out,back,abi,status,_⟩ := epilogue e h' (updateHit p u 180 2 .x10 0 (by decide))
  apply (step.append tail).thenRun (ys := [])
  exact .done back ⟨abi,⟨out.stable.resident,out.frame⟩,status⟩

end Quic.ShellTime.RISCV64.WaitProof
