import Proofs.QuicFramesOutRISCV64GateExit
import Proofs.QuicFramesOutRISCV64GateSetup
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutRISCV64GateImage
import Proofs.QuicFramesOutRISCV64GateStores

noncomputable section
namespace Quic.FramesOut.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : RAMMachine}

open Quic.StreamFree.Registered (wordAt)

variable {ring : Load .linuxRV}

theorem throughGate (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine)
    (ctx : GateContext) (h : Active l a s (gateStart ctx.c) ctx.n)
    (bank : Installed .linuxRV a.b ctx.before (bytes a s) (dataSlots a))
    (values : GateValues a.b ctx.before ctx.gate)
    (outside : ∀ v : Address, untouched .linuxRV a.b v → ctx.before v.toNat = bytes a a.initial v.toNat) :
    let obs := MayElicit.Contract.planned .linuxRV (gateKey .linuxRV a.b ring ctx.c)
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest)
      ((gateSetupLog a.b ctx.c).map Observation.step ++
        ([callEvent a.b (gateCall ctx.c)].map Observation.step ++
          [.nested .admission (.inl obs)])) s t ∧
      AfterGate l a t ctx ∧ obs.length = MayElicit.Resources.steps .linuxRV := by
  obtain ⟨u,setup,ready,scope⟩ := gateSetup e ctx.c h bank
  have dest : (a.b.child (gateCall ctx.c).kind).toNat % 4 = 0 := by
    rw [gateKind,(gateFixed e z).1];decide
  obtain ⟨call,arr⟩ := launch (gateCall ctx.c) e ready.active ready.bank dest
  have live : LiveGate a (callStep l.actualEntry (callOffset (gateCall ctx.c)) (a.b.child (gateCall ctx.c).kind) u) ctx :=
    ⟨arr.pc.trans (congrArg some (congrArg a.b.child (gateKind ctx.c))),arr.frame,arr.link,arr.bank,
      values,outside,arr.sp,ready.arg0.callKeep (by decide),ready.arg1.callKeep (by decide),ready.arg2.callKeep (by decide),ready.arg3.callKeep (by decide),ready.arg4.callKeep (by decide)⟩
  obtain ⟨t,run,done,len⟩ := runGate e live (grantedGate e z live) rest
  exact ⟨t,.append (.block setup scope)
    (.append (.block call (callScope e (gateCall ctx.c))) run),gateExit e ready.active live done,len⟩

end Quic.FramesOut.RISCV64
