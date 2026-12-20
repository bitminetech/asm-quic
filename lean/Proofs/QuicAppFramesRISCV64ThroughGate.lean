import Proofs.QuicAppFramesRISCV64GateExit
import Proofs.QuicAppFramesRISCV64GateSetup
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64GateStores

noncomputable section
namespace Quic.AppFrames.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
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

theorem enterGate (e : Loaded l a) (z : GateImage a ring)
    (before : BeforeGate l a s ctx.c ctx.n ctx.before)
    (values : GateValues a.b ctx.before ctx.gate)
    (outside : ∀ v : Address, untouched .linuxRV a.b v → ctx.before v.toNat = bytes a a.initial v.toNat) :
    ∃ t, Path engine .linuxRV a.b [callEvent a.b (gateCall ctx.c)] s t ∧ LiveGate a t ctx := by
  have h := before.active
  have dest : (a.b.child (gateCall ctx.c).kind).toNat % 4 = 0 := by
    rw [gateKind,(gateFixed e z).1];decide
  obtain ⟨path,pc,f,ret⟩ := invokePath (gateCall ctx.c) e h.atSite dest
  refine ⟨_,path,pc.trans (congrArg some (congrArg a.b.child (gateKind ctx.c))),f,ret,before.bank,values,outside,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have sp : HasWord s 2 (childSP .linuxRV a.b) := by
      rw [childSP,show (Quic.Put24.Contract.Profile.linuxRV).stack = 0 from rfl]
      simpa using h.sp
    exact sp.callKeep (by decide)
  · exact h.arena.callKeep (by decide)
  · exact h.packet.callKeep (by decide)
  · exact h.connection.callKeep (by decide)
  · exact h.cursor.callKeep (by decide)
  · exact h.limit.callKeep (by decide)
  · exact h.report.callKeep (by decide)
  · exact h.space.callKeep (by decide)
  · exact h.start.callKeep (by decide)
  · exact before.arg0.callKeep (by decide)
  · exact before.arg1.callKeep (by decide)
  · exact before.arg2.callKeep (by decide)
  · exact before.arg3.callKeep (by decide)
  · exact before.arg4.callKeep (by decide)
  · exact fun eq => (before.sequence eq).callKeep (by decide)

theorem throughGate (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine)
    (ctx : GateContext) (h : Active l a s (gateStart ctx.c) ctx.n)
    (seqAt : ctx.c = .retire → HasWord s 22 a.b.q.sequence.toBitVec)
    (bank : Installed .linuxRV a.b ctx.before (bytes a s) (controlSlots a))
    (values : GateValues a.b ctx.before ctx.gate)
    (outside : ∀ v : Address, untouched .linuxRV a.b v → ctx.before v.toNat = bytes a a.initial v.toNat) :
    let obs := MayElicit.Contract.planned .linuxRV (gateKey .linuxRV a.b ring ctx.c)
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest)
      ((gateSetupLog a.b ctx.c).map Observation.step ++
        ([callEvent a.b (gateCall ctx.c)].map Observation.step ++
          [.nested .admission (.inl obs)])) s t ∧
      AfterGate l a t ctx ∧ obs.length = MayElicit.Resources.steps .linuxRV := by
  obtain ⟨u,setup,ready,scope⟩ := gateSetup e ctx.c h seqAt bank
  obtain ⟨v,call,live⟩ := enterGate (ctx := ctx) e z ready values outside
  obtain ⟨t,run,done,len⟩ := runGate e live (grantedGate e z live) rest
  exact ⟨t,.append (.block setup scope)
    (.append (.block call (callScope e (gateCall ctx.c))) run),gateExit e live done,len⟩

end Quic.AppFrames.RISCV64
