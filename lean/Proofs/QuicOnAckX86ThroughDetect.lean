import Proofs.QuicOnAckX86ThroughSample
import Proofs.QuicOnAckX86DetectShown
import Proofs.QuicOnAckX86PrepareDetect

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.DetectLoss.Registered (Ring)

abbrev DetectTrace (α : Type) := SampleTrace (Sum DetectLog α)

def detectRoute (α : Type) (a : Invocation os) (log : DetectLog) : DetectTrace α :=
  [Observation.step (callEvent os.profile a.b .detect),.nested .detect (.inr (.inr (.inr (.inr (.inl log)))))]

theorem throughDetect (e : Loaded l a) (code : DetectImage a) (y : GoneEnv a)
    (env : DetectEnv a) (rest : Children Cpu)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence}
    {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input}
    (node : NodeTable a.b u) (space : x.space = q.space.toNat) (valid : x.space ≤ 2)
    (data : DetectInput os.profile a.b x ring u) (view : RingView a.b u ring count)
    (act : Active a q s (callOffset .detect))
    (bank : Installed os.profile a.b u (bytes s.mem)
      (detectSlots os.profile a.b q.space (localSlots a q k m z)))
    (stateArg : s.regs.rdi = a.b.arena) (arg : s.regs.rsi = detectArg os.profile a.b) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      (detectRoute rest.Log a log) s t ∧
      Sweep a q k m (overlay a.b u (bytes t.mem)) z t 695 ∧
      Detected a.b x u (overlay a.b u (bytes t.mem)) ∧
      RingView a.b (overlay a.b u (bytes t.mem)) ring count ∧
      DetectShown os a.b x ring u log ∧
      DetectLoss.Machine.X86_64.count log ≤ DetectLoss.Registered.budget (detectBuffers os.profile a.b) x := by
  let start := invoke a.b .detect s
  obtain ⟨edge,child⟩ := enterDetect e code act bank stateArg arg
  obtain ⟨b,log,t,done⟩ := child.execute e code env node space data
  have back := child.back e done
  have call : Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      [.nested .detect (.inr (.inr (.inr (.inr (.inl log)))))] start t :=
    .call .detect (Call.detect.present os.profile) (congrArg some child.pc) done.raw done.run (fun _ h => done.run.unique h)
  have after := child.bank.afterDetector e.geometry node space valid data view done.effect
  refine ⟨log,t,.append (.block edge (callScope e .detect)) call,?_,after.1,after.2,
    ⟨a,env,start,b,t,rfl,child.bank.relative e.geometry,done⟩,done.bound⟩
  exact ⟨⟨back.frame,back.pc,back.sp,
    (back.regs .r15 (by unfold HeapFree.X86_64.preserved;decide)).trans act.arena,
    (back.regs .r12 (by unfold HeapFree.X86_64.preserved;decide)).trans act.ranges,
    (back.regs .rbp (by unfold HeapFree.X86_64.preserved;decide)).trans act.space,
    (back.regs .r13 (by unfold HeapFree.X86_64.preserved;decide)).trans act.count,
    (back.regs .rbx (by unfold HeapFree.X86_64.preserved;decide)).trans act.connection,
    back.live,back.direction,back.saved.trans act.ambient⟩,
    back.bank⟩

end Quic.OnAck.X86_64
