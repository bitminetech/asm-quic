import Proofs.QuicFramesOutARM64GateExit
import Proofs.QuicFramesOutARM64GateSetup
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutARM64GateImage
import Proofs.QuicFramesOutARM64GateStores

namespace Quic.FramesOut.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : Arm64.State}

open Quic.StreamFree.Registered (wordAt)

variable {ring : Load os.profile}

theorem throughGate (e : Loaded l a) (z : GateImage a ring) (rest : Children Arm64.State)
    (ctx : GateContext) (h : Active a s (gateStart ctx.c) ctx.n)
    (bank : Installed os.profile a.b ctx.before (bytes s.mem) (dataSlots a))
    (values : GateValues a.b ctx.before ctx.gate) :
    let obs := MayElicit.Contract.planned os.profile (gateKey os.profile a.b ring ctx.c)
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest)
      ((gateSetupLog os.profile a.b ctx.c).map Observation.step ++
        ([callEvent a.b (gateCall ctx.c)].map Observation.step ++
          [.nested .admission (.inl obs)])) s t ∧
      AfterGate a t ctx ∧ obs.length = MayElicit.Resources.steps os.profile := by
  obtain ⟨u,setup,ready,scope⟩ := gateSetup e ctx.c h bank
  obtain ⟨call,arr⟩ := launch (gateCall ctx.c) e ready.active ready.bank
  have live : LiveGate a (invoke a.b (gateCall ctx.c) u) ctx :=
    ⟨arr.frame,arr.pc.trans (congrArg a.b.child (gateKind ctx.c)),arr.link,arr.bank,
      values,arr.sp,ready.arg0,ready.arg1,ready.arg2,ready.arg3,ready.arg4,arr.live⟩
  obtain ⟨t,run,done,len⟩ := runGate e live (grantedGate e z live) rest
  exact ⟨t,.append (.block setup scope)
    (.append (.block call (callScope e (gateCall ctx.c))) run),gateExit e ready.active live done,len⟩

end Quic.FramesOut.ARM64
