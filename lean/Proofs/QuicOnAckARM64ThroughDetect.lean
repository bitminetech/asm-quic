import Proofs.QuicOnAckARM64ThroughSample
import Proofs.QuicOnAckARM64DetectShown
import Proofs.QuicOnAckARM64PrepareDetect

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.DetectLoss.Registered (Ring)

abbrev DetectTrace (α : Type) := SampleTrace (Sum DetectLog α)

def detectRoute (α : Type) (a : Invocation os) (log : DetectLog) : DetectTrace α :=
  [Observation.step (callEvent a.b .detect),.nested .detect (.inr (.inr (.inr (.inr (.inl log)))))]

theorem throughDetect (e : Loaded l a) (code : DetectImage a) (y : GoneEnv a)
    (env : DetectEnv a) (rest : Children Arm64.State)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence}
    {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input}
    (node : NodeTable a.b u) (space : x.space = q.space.toNat) (valid : x.space ≤ 2)
    (data : DetectInput os.profile a.b x ring u) (view : RingView a.b u ring count)
    (act : Active a q s (callOffset .detect))
    (bank : Installed os.profile a.b u (bytes s.mem)
      (detectSlots os.profile a.b q.space (localSlots a q k m z)))
    (stateArg : reg s 0 = a.b.arena) (arg : reg s 1 = detectArg os.profile a.b)
    (batch : reg s 25 = z.flags) (selected : reg s 26 = k.ptr a.b) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      (detectRoute rest.Log a log) s t ∧
      Sweep a q k m (overlay a.b u (bytes t.mem)) z t 640 ∧
      Detected a.b x u (overlay a.b u (bytes t.mem)) ∧
      RingView a.b (overlay a.b u (bytes t.mem)) ring count ∧
      DetectShown os a.b x ring u log ∧
      DetectLoss.Machine.ARM64.count log ≤ DetectLoss.Registered.budget (detectBuffers os.profile a.b) x := by
  let start := invoke a.b .detect s
  obtain ⟨edge,child⟩ := enterDetect e act bank stateArg arg
  obtain ⟨b,log,t,done⟩ := child.execute e code env node space data
  have back := child.back e done
  have call : Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      [.nested .detect (.inr (.inr (.inr (.inr (.inl log)))))] start t :=
    .call .detect (Call.detect.present os.profile) (congrArg some child.pc) done.raw done.run (fun _ h => done.run.unique h)
  have after := child.bank.afterDetector e.geometry node space valid data view done.effect
  refine ⟨log,t,.append (.block edge (callScope e .detect)) call,?_,after.1,after.2,
    ⟨a,env,start,b,t,rfl,child.bank.relative e.geometry,done⟩,done.bound⟩
  exact ⟨⟨back.frame,back.pc,back.sp,
    (back.regs 27 (by decide)).trans act.arena,
    (back.regs 21 (by decide)).trans act.ranges,
    (back.regs 20 (by decide)).trans act.space,
    (back.regs 22 (by decide)).trans act.count,
    (back.regs 23 (by decide)).trans act.delay,
    (back.regs 19 (by decide)).trans act.connection,
    back.live,back.saved.trans act.vectors,(back.regs 18 (by decide)).trans act.platform⟩,
    back.bank,
    (back.regs 25 (by decide)).trans batch,
    (back.regs 26 (by decide)).trans selected⟩

end Quic.OnAck.ARM64
