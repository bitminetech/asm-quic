import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Grant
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








theorem poll (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    (us : Nat) (u : RAMMachine) (h : Loop c p s w us w.sockets.length 162 u)
    (_ok : us ≤ 60000000) (reply : Word) :
    let cs := pollScript .linux w.sockets us reply
    Executes (engine c p) p.ret u cs (Wait.requests .linuxRV p cs) (Wait.Exit (model c) p s) := by
  obtain ⟨t,setup,f,ready,count⟩ := pollQuery e h
  have gate := syscall e f.stable f.pc (by decide)
  have early := localPC e (by decide) f.pc
  refine setup.thenRun (cs := [⟨request w us,.word reply⟩])
    (ys := .native (some ⟨plus p.entry 176,4,[]⟩) .kernel (request w us) :: Wait.finishPath .linuxRV p) ?_
  refine .invoke early gate ready (pollPossible f.pc reply) ?_
  intro v r
  change Reply c p t (.word reply) v at r
  have bound : (args t).a1.toNat ≤ 4 := by
    have len := input.permitted.1
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact len
  exact exit e (replyState e f r (fun _ => bound)).1

def points (c : Layout) (p : Key) (s : RAMMachine) (w : Resources) :
    Wait.Points .linux RAMMachine where
  time := FirstLinux c p s w
  loop := fun us i => Loop c p s w us i 120
  ready := fun us => Loop c p s w us w.sockets.length 162
  done := fun t => At c p s t 13 180

theorem linuxFlow (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w) :
    Wait.Flow (model c) p s w (points c p s w) := by
  refine ⟨monoLinux e input,?_,slot e input,?_,poll e input,fun _ => exit e⟩
  · intro sample now u h val
    exact duration e input sample now h val
  · intro us u h
    obtain ⟨t,run,last⟩ := stop_linux e input h rfl
    exact ⟨t,run,last⟩

theorem linuxTotal (c : Layout) : (model c).Total := by
  apply Wait.Flow.total rfl
  intro l p s e
  refine ⟨(show Loaded c l p s from e).geometry,?_⟩
  intro w input
  exact ⟨points c p s w,linuxFlow e input⟩

theorem linux_equal : LinuxExpected := fun c => (linuxTotal c).equal

#print axioms linux_equal

end Quic.ShellTime.RISCV64.WaitProof
