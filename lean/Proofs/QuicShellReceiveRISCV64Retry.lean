import Proofs.QuicShellReceiveRISCV64Exit
import Proofs.QuicShellReceiveJournal

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
open Quic.ShellSockaddr (OS)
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

structure Decoded (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (t : RAMMachine) : Prop
    extends LoopState c p s w (extended past i off fd (.received d)) i (off+d.size)
      (adapterRet  .linuxRV) t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.get? .x20 = some fd

theorem step174 (e : Loaded c l p s) (f : At c p s t 13 174)
    (x : Word) (src : t.regs.get? .x19 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 174 2 .none]
      (update p t 174 2 .x19 (x+1)) ∧
    At c p s (update p t 174 2 .x19 (x+1)) 13 176 := by
  refine regStep e f (by decide) (by decide) (decoded174 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 174 2
    have rx := read19 u x ((read_put_other _ .nextPC .x19 _ (by decide)).trans src)
    exact add_immediate 1 (r 19) (r 19) x rx (write19 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 174 (by decide)]
    rfl

theorem back_linux (e : Loaded c l p s) {d : Datagram}
    (h : Decoded c p s w past i off fd d u) :
    ∃ t, Segment (engine c p env) p.ret u (backPlan p .linuxRV) t ∧
      Cursor c p s w (extended past i off fd (.received d)) i (off+d.size) false t := by
  have uniq : ∀ v, w.sockets[i]? = some v → fd = v :=
    fun v hit => Option.some.inj (h.hit.symm.trans hit)
  obtain ⟨jump,ready⟩ := take172 (env := env) e h.toAt
  have keep := branchOther p u 172 2 56 true
  refine ⟨_,jump,⟨⟨ready,
    (keep .x9 (by decide) (by decide)).trans h.ctx,
    (keep .x18 (by decide) (by decide)).trans h.list,
    (keep .x19 (by decide) (by decide)).trans h.index,h.log⟩,?_⟩⟩
  exact fun _ x hx => ((keep .x20 (by decide) (by decide)).trans h.handle).trans (congrArg some (uniq x hx))

theorem next_linux (e : Loaded c l p s) (fd : Word)
    (h : LoopState c p s w past i off 174 u) :
    ∃ t, Segment (engine c p env) p.ret u (failedPlan p .linuxRV) t ∧
      Cursor c p s w (extended past i off fd .error) (i+1) off true t := by
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  let v := update p u 174 2 .x19 (BitVec.ofNat 64 i+1)
  obtain ⟨run,f⟩ := step174 (env := env) e h.toAt _ h.index
  have other := updateOther p u 174 2 .x19
  obtain ⟨jump,ready⟩ := take176 (env := env) e f
  have keep := branchOther p v 176 2 34 true
  refine ⟨_,run.append jump,⟨⟨ready,
    (keep .x9 (by decide) (by decide)).trans ((other .x9 (BitVec.ofNat 64 i+1) (by decide) (by decide) (by decide)).trans h.ctx),
    (keep .x18 (by decide) (by decide)).trans ((other .x18 (BitVec.ofNat 64 i+1) (by decide) (by decide) (by decide)).trans h.list),
    (keep .x19 (by decide) (by decide)).trans ((updateHit p u 174 2 .x19 (BitVec.ofNat 64 i+1) (by decide)).trans (congrArg some inc)),h.log.failed⟩,?_⟩⟩
  simp


end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
