import Proofs.QuicShellReceiveRISCV64Retry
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

theorem step118 (e : Loaded c l p s) (f : At c p s t 13 118)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 118 2 .none]
      (update p t 118 2 .x31 (-4096)) ∧
    At c p s (update p t 118 2 .x31 (-4096)) 13 120 := by
  refine regStep e f (by decide) (by decide) (decoded118 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 118 2
    change (execute_UTYPE 1048575 (r 31) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write31]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 118 (by decide)]
    rfl

theorem step120 (e : Loaded c l p s) (f : At c p s t 13 120)
    (src : t.regs.get? .x31 = some (-4096)) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 120 2 .none]
      (update p t 120 2 .x31 (-4095)) ∧
    At c p s (update p t 120 2 .x31 (-4095)) 13 122 := by
  refine regStep e f (by decide) (by decide) (decoded120 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 120 2
    have rx := read31 u (-4096) ((read_put_other _ .nextPC .x31 _ (by decide)).trans src)
    exact add_immediate 1 (r 31) (r 31) (-4096) rx (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 120 (by decide)]
    rfl

def outcome (c : Layout) (p : Key) (off : Nat) (fd : Word) (r : ShellReceive.Reply)
    (t : RAMMachine) :=
  ∃ v, t.regs.get? .x10 = some v ∧
  Returned  .linuxRV p (fun _ => r) v
    (fun x => read t (c.physical x)) (fun x => (mappedBytes (c.snapshot t) x 2).zeroExtend 64)
    (.recvfrom 0 off (ShellReceive.request  .linux fd))

structure Responded (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (r : ShellReceive.Reply) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off (resume  .linuxRV) t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.get? .x20 = some fd
  ptr : t.regs.get? .x21 = some (plus p.list off)
  room : off+2112 ≤ p.extent
  result : outcome c p off fd r t


end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
