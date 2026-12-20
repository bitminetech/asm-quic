import Proofs.QuicAppFramesARM64GateExit
import Proofs.QuicAppFramesARM64GateSetup
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64GateStores

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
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

theorem enterGate (e : Loaded l a) (z : GateImage a ring)
    (before : BeforeGate a s ctx.c ctx.n ctx.before)
    (values : GateValues a.b ctx.before ctx.gate) :
    ∃ t, Path engine os.profile a.b [callEvent a.b (gateCall ctx.c)] s t ∧ LiveGate a t ctx := by
  have h := before.active
  have path := invokePath (gateCall ctx.c) e h.frame h.pc h.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  exact ⟨_,path,h.frame,congrArg a.b.child (gateKind ctx.c),rfl,before.bank,values,h.sp.trans top.symm,h.arena,h.packet,h.connection,
    h.cursor,h.limit,h.start,h.report,h.space,before.arg0,before.arg1,before.arg2,before.arg3,before.arg4,h.live,h.vectors,h.platform,before.sequence⟩

theorem throughGate (e : Loaded l a) (z : GateImage a ring) (rest : Children Arm64.State)
    (ctx : GateContext) (h : Active a s (gateStart ctx.c) ctx.n)
    (seqAt : ctx.c = .retire → reg s 24 = a.b.q.sequence.toBitVec)
    (bank : Installed os.profile a.b ctx.before (bytes s.mem) (controlSlots a))
    (values : GateValues a.b ctx.before ctx.gate) :
    let obs := MayElicit.Contract.planned os.profile (gateKey os.profile a.b ring ctx.c)
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest)
      ((gateSetupLog os.profile a.b ctx.c).map Observation.step ++
        ([callEvent a.b (gateCall ctx.c)].map Observation.step ++
          [.nested .admission (.inl obs)])) s t ∧
      AfterGate a t ctx ∧ obs.length = MayElicit.Resources.steps os.profile := by
  obtain ⟨u,setup,ready,scope⟩ := gateSetup e ctx.c h seqAt bank
  obtain ⟨v,call,live⟩ := enterGate (ctx := ctx) e z ready values
  obtain ⟨t,run,done,len⟩ := runGate e live (grantedGate e z live) rest
  exact ⟨t,.append (.block setup scope)
    (.append (.block call (callScope e (gateCall ctx.c))) run),gateExit e live done,len⟩

end Quic.AppFrames.ARM64
