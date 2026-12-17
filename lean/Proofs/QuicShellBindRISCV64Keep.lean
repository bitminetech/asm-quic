import Proofs.QuicShellBindRISCV64Options
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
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

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query} {j : Nat}

theorem optAfter (plain : Plain q) (answer : Reply c p env q t u) :
    intAt c u (optPtr .linuxRV p) = intAt c t (optPtr .linuxRV p) := by
  have same (j : Nat) : u.mem[j]? = t.mem[j]? := by
    apply answer.outside
    rintro x ⟨a,hit,_⟩
    exact False.elim (plain.noWrites _ _ _ hit)
  have eq : c.snapshot u = c.snapshot t := by
    have bytes : (fun v => Quic.ShellSockaddr.RISCV64.read u (c.physical v)) =
        (fun v => Quic.ShellSockaddr.RISCV64.read t (c.physical v)) := by
      funext v
      unfold Quic.ShellSockaddr.RISCV64.read
      rw [same]
    unfold Layout.snapshot
    rw [bytes]
  unfold intAt;rw [eq]

theorem kernelKeep (e : Loaded c l p s) (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s t loc r d) (site : loc ∈ offsets) (trap : loc ∈ traps .bind)
    (plain : Plain q) (ready : Ready c p t .kernel q) :
    Block (model c) p t env q [.native (some ⟨plus p.entry loc,4,[]⟩) .kernel q]
      (fun u => Resumed c p s u (loc+4) r d env q ∧
        intAt c u (optPtr .linuxRV p) = intAt c t (optPtr .linuxRV p)) := by
  intro cs ys post tail
  refine Executes.invoke (eng := engine c p env) (ev := some ⟨plus p.entry loc,4,[]⟩)
    (port := .kernel) (xs := ys) (localPC e site h.pc)
    (syscall e h.stable h.pc trap) ready (possible plain grants t _ h.pc) ?_
  exact fun u rep => tail u ⟨Reply.plain e h plain rep,optAfter plain rep⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
