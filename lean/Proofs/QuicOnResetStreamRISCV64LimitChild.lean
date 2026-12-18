import Proofs.QuicOnResetStreamRISCV64LimitGrant
import Proofs.QuicRxLimitsRISCV64


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def creditTrace (a : Invocation) := Quic.RxLimits.RISCV64.trace a.calls.limits (limitKey a.input .linuxRV)

theorem creditBound (a : Invocation) : (creditTrace a).length ≤ 40 := by
  let p := limitKey a.input .linuxRV
  simpa only [creditTrace,Quic.RxLimits.RISCV64.trace,List.length_map] using
    (Quic.RxLimits.RISCV64.route_valid p.state p.request).2

structure Limited (a : Invocation) (s t : RAMMachine) : Prop where
  keep : Quic.RxLimits.RISCV64.preserved (limitGuest a s) {limitGuest a s with machine := t}
  pc : t.regs.get? .PC = some (a.b.limitsResume .linuxRV)
  status : t.regs.get? .x10 = some 0
  memory : t.mem = (Quic.RxLimits.RISCV64.modifiedMachine (limitKey a.input .linuxRV) (limitGuest a s)).mem
  protectedRam : ProtectedFrame a.footprint s t

theorem limitChild {m : Bytes} (e : Loaded load a) (lease : LimitLease a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena) :
    ∃ t, Route engine .linuxRV a.b (children a) [.limits (creditTrace a)] s t ∧ Limited a s t := by
  have h := limitLoaded e lease k nz same
  have pub := limitPublic e k nz same
  obtain ⟨t,run,keep,pc,status,mem,frame⟩ := Quic.RxLimits.RISCV64.callExecution _ _ h
  have back := limitReturn e.located e.link e.incoming.1
  rw [pub] at run mem
  rw [back] at pc
  have execution : Quic.RxLimits.RISCV64.Executes (creditTrace a) s t ∧
      ∀ x ∈ creditTrace a, x.pc ≠ a.b.limitsResume .linuxRV := by
    obtain ⟨⟨v,eq,path,_⟩,before⟩ := run
    have he : t = v := congrArg Quic.RxLimits.RISCV64.Guest.machine eq
    subst v
    rw [back] at before
    exact ⟨path,before⟩
  refine ⟨t,?_,keep,pc,status,mem,frame⟩
  apply Route.call .limits k.pc
    (show limitsRun a s t from ⟨_,execution.1,pc,execution.2⟩)
  · exact ⟨limitGuest a s,creditTrace a,rfl,rfl,rfl,h,run,Quic.RxLimits.RISCV64.linux_equal⟩
  · rintro u ⟨es,path,ret,early⟩
    exact (Quic.RxLimits.RISCV64.Executes.unique execution.1 path pc ret execution.2 early).2

end Quic.OnResetStream.RISCV64
