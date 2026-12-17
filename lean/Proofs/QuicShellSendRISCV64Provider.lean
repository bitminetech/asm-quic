import Proofs.QuicShellSendRISCV64Payload
import Proofs.QuicShellSendCursor

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}
set_option linter.unusedSimpArgs false


theorem provider_linux (e : Loaded c l p s) {q : Query} {next : Nat}
    (h : Prepared c p s w next q u) :
    Send.Block (model c) p u q (Send.providerPlan p q .linuxRV) (LoopState c p s w next 132) := by
  intro cs ys post tail
  refine Executes.invoke (eng := engine c p) (ev := some ⟨plus p.entry 128,4,[]⟩)
    (port := .kernel) (xs := ys) (localPC e (by decide) h.pc)
    (syscall e h.stable h.pc (by decide)) h.ready ?_ ?_
  · exact ⟨_,0,_,h.pc,rfl⟩
  · intro t reply
    change Reply u t at reply
    obtain ⟨v,pc,hpc,rfl⟩ := reply
    have eq := Option.some.inj (hpc.symm.trans h.pc)
    subst pc
    have f := ((h.toSaved.putReg .x10 v (by decide)).putReg
      .nextPC (plus p.entry 128 + 4) (by decide)).putReg .PC (plus p.entry 128 + 4) (by decide)
    apply tail
    refine ⟨⟨f,?_,?_⟩,?_,?_,?_,h.aligned⟩
    · rw [read_put];simp [plus,BitVec.add_assoc]
    · exact (read_put_other _ .PC .x2 _ (by decide)).trans
        ((read_put_other _ .nextPC .x2 _ (by decide)).trans
          ((read_put_other _ .x10 .x2 _ (by decide)).trans h.sp))
    · exact (read_put_other _ .PC .x9 _ (by decide)).trans
        ((read_put_other _ .nextPC .x9 _ (by decide)).trans
          ((read_put_other _ .x10 .x9 _ (by decide)).trans h.ctx))
    · exact (read_put_other _ .PC .x18 _ (by decide)).trans
        ((read_put_other _ .nextPC .x18 _ (by decide)).trans
          ((read_put_other _ .x10 .x18 _ (by decide)).trans h.here))
    · exact (read_put_other _ .PC .x19 _ (by decide)).trans
        ((read_put_other _ .nextPC .x19 _ (by decide)).trans
          ((read_put_other _ .x10 .x19 _ (by decide)).trans h.limit))

end Quic.ShellUDP.RISCV64.SendProof
