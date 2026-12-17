import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Duration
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




theorem loop_linux (e : Loaded c l p s) {w : Resources}
    (input : Wait.Inputs (model c) p s w) {us i : Nat}
    (h : Loop c p s w us i 120 u) (caseOf : i < w.sockets.length) :
    ∃ t, Segment (engine c p) p.ret u (Wait.testPlan p .linuxRV) t ∧
      Loop c p s w us i 124 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have test : zopz0zKzJ_u (BitVec.ofNat 64 i) (BitVec.ofNat 64 w.sockets.length) = false := by
    simp only [zopz0zKzJ_u,Sail.BitVec.toNatInt,hi,hn];simp;omega
  obtain ⟨run,atZ⟩ := skip120 e h.toAt _ h.idx _ h.count test
  let z := branch p u 120 4 124 false
  refine ⟨z,run,⟨atZ,?_,⟨h.timed.1,h.timed.2⟩,?_,?_,?_⟩⟩
  · exact (branchOther _ _ _ _ _ _ .x9 (by decide) (by decide)).trans h.arg
  · exact (branchOther _ _ _ _ _ _ .x19 (by decide) (by decide)).trans h.count
  · exact (branchOther _ _ _ _ _ _ .x20 (by decide) (by decide)).trans h.idx
  · intro j lt hj
    exact h.rows j lt hj

theorem stop_linux (e : Loaded c l p s) {w : Resources}
    (input : Wait.Inputs (model c) p s w) {us i : Nat}
    (h : Loop c p s w us i 120 u) (caseOf : i = w.sockets.length) :
    ∃ t, Segment (engine c p) p.ret u (Wait.testPlan p .linuxRV) t ∧
      Loop c p s w us i 162 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have test : zopz0zKzJ_u (BitVec.ofNat 64 i) (BitVec.ofNat 64 w.sockets.length) = true := by
    simp only [zopz0zKzJ_u,Sail.BitVec.toNatInt,hi,hn];simp;omega
  obtain ⟨run,atZ⟩ := take120 e h.toAt _ h.idx _ h.count test
  let z := branch p u 120 4 162 true
  refine ⟨z,run,⟨atZ,?_,⟨h.timed.1,h.timed.2⟩,?_,?_,?_⟩⟩
  · exact (branchOther _ _ _ _ _ _ .x9 (by decide) (by decide)).trans h.arg
  · exact (branchOther _ _ _ _ _ _ .x19 (by decide) (by decide)).trans h.count
  · exact (branchOther _ _ _ _ _ _ .x20 (by decide) (by decide)).trans h.idx
  · intro j lt hj
    exact h.rows j lt hj

end Quic.ShellTime.RISCV64.WaitProof
