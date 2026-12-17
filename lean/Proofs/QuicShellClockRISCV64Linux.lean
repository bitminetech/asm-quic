import Proofs.QuicShellClockRISCV64Convert
import Proofs.QuicShellTimeTotal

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



def linuxPoints (c : Layout) (p : Key) (s : RAMMachine) :
    Clock.Points RAMMachine where
  failed := fun t => At c p s t 13 152
  first := FirstLinux c p s
  second := SecondLinux c p s
  filling := Filling c p s

theorem linuxFlow (e : Loaded c l p s) :
    Clock.Flow (model c) p s (linuxPoints c p s) := by
  refine ⟨monoLinux e,?_,?_,?_,?_,?_,?_⟩
  · intro now u h w cs ys post resume
    obtain ⟨t,convert,atTime,ptr,kept⟩ := nowOutput e now h
    exact convert.thenRun (wallLinux e now ⟨atTime,ptr⟩ kept w cs ys post resume)
  · intro now unix u h
    exact unixOutput e now unix h
  · intro now unix xs n u h len pos _ code bad
    exact failedReadLinux e now unix xs n u h len pos code bad
  · intro now unix xs n u h len pos _ bs progress fits _
    exact readLinux e now unix xs n u h len pos bs progress fits
  · intro now unix xs u h len
    exact ok_linux e now unix xs h len
  · intro u h
    exact fail_linux e h

theorem linuxTotal (c : Layout) : (model c).Total := by
  apply Clock.Flow.total rfl
  intro l p s e
  exact ⟨(show Loaded c l p s from e).geometry,linuxPoints c p s,linuxFlow e⟩

theorem linux_equal : LinuxExpected := fun c => (linuxTotal c).equal

#print axioms linux_equal

end Quic.ShellTime.RISCV64.ClockProof
