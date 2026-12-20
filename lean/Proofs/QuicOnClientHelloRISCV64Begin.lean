import Proofs.QuicOnClientHelloRISCV64Frame
import Proofs.QuicOnClientHelloRISCV64Start
import Proofs.QuicOnClientHelloRoute

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem beginFrame {l : Load .linuxRV} {a : Invocation}
    (e : Loaded l a) (c : Children RAMMachine) :
    let s := a.initial
    let t := put (pushed a.b s) .PC (a.b.entry+2)
    Route engine .linuxRV a.b c [.step (observe a.b.entry 0 s)] s t ∧
    CallFrame a t ∧ t.regs.get? .x2 = some (a.b.fp .linuxRV) ∧
    t.regs.get? .PC = some (a.b.entry+2) ∧ t.mem = s.mem := by
  have f := CallFrame.start a
  have al : a.b.entry.toNat % 2 = 0 := by have := e.aligned; omega
  have grant := e.wrapperFetch _ f.platform 0 (by decide)
  have zca := (e.live _ f.platform).2.2.2.2.1
  obtain ⟨path,ok,sp⟩ := first (mapping := mapping a a.initial) e.geometry al e.pc
    e.stack zca (by simpa using grant)
  have updated : CallFrame a (pushed a.b a.initial) :=
    (f.next _).update .x2 (a.b.fp .linuxRV) (.inl (by simp [duringCall]))
  exact ⟨.block path (Scoped.cons ok Scoped.empty),updated.pc _,sp,read_put _ _ _,rfl⟩

end Quic.OnClientHello.RISCV64
