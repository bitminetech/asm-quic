import Proofs.QuicOnAckRISCV64ThroughTimer
import Proofs.QuicOnAckRecoveryState

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


def children (a : Invocation) (y : GoneEnv a) (env : DetectEnv a) := (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))))

def RecoveryShown (a : Invocation) (x : DetectLoss.Expected.Input) (r : Ring) (n : Nat)
    (f : Address) (u w : Bytes) (es : Trace) : Prop :=
  ∃ log events, DetectShown a.b x r u log ∧
    Grown (Sum TidyLog TimerEvents) a (growthKey a.b r f w) r 0 n events ∧
    es = ((detectionTrace (Sum GrowthLog (Sum TidyLog TimerEvents)) a log ++ events) ++
      cleanupLog TimerEvents a (tidyTrace a.b r n (growthPrefix a.b f r w n) .linuxRV)) ++
      validationLog (Sum RecordLog (Sum RecordGone.RISCV64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))))) a (peerCheck a.b (cleaned a.b r n f w))

theorem costPair {xs ys : Trace} {i j : Nat}
    (left : cost charge xs ≤ i) (right : cost charge ys ≤ j) :
    cost charge (xs ++ ys) ≤ i+j := by
  rw [costAppend]
  exact Nat.add_le_add left right

theorem recover (e : Loaded l a) (spaceCode : SpaceImage a) (img : RecordImage a)
    (det : DetectImage a) (growth : GrowthImage a) (tidy : TidyEnv a) (y : GoneEnv a) (env : DetectEnv a)
    (node : NodeTable a.b u) (key : q.space = k.value) (space : x.space = q.space.toNat)
    (data : DetectInput .linuxRV a.b x ring u) (view : RingView a.b u ring count)
    (headValid : ring.head < ring.capacity)
    (h : Sweep l a q k m u z s 518) (yes : z.flags &&& 1 ≠ 0) :
    ∃ es w origin t, Route engine .linuxRV a.b (children a y env) es s t ∧
      Late a q (validated a.b ring count (snapshot a.b m) w) t 710 l origin ∧
      Detected a.b x u w ∧ RecoveryShown a x ring count (snapshot a.b m) u w es ∧
      cost charge es ≤ recoveryLimit .linuxRV a.b x count := by
  obtain ⟨log,w,_,s₁,detect,step,effect,kept,shown,bound⟩ :=
    detectionPath e det y env (growthChildren a (tidyChildren a (timerChildren a))) node key space data view h yes
  obtain ⟨events,_,s₂,loop,seen,done⟩ :=
    growthLoop e img growth y env (tidyChildren a (timerChildren a)) kept count (Nat.zero_add _) step
  let f := snapshot a.b m
  let tr := tidyTrace a.b ring count (growthPrefix a.b f ring w count) .linuxRV
  obtain ⟨s₃,trim,clean,limit⟩ :=
    throughTidy e tidy y env (timerChildren a) (kept.prefix e.geometry (Nat.le_refl _) f) headValid done
  obtain ⟨t,last,back⟩ := validationPath e spaceCode (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))) clean
  refine ⟨_,w,s₃,t,((detect.append loop).append trim).append last,back,effect,⟨log,events,shown,seen,rfl⟩,?_⟩
  have d := detectionBound ((show (Sum GrowthLog (Sum TidyLog TimerEvents)) → Nat from (Sum.elim List.length (Sum.elim List.length (List.length (α := TimerEvent)))))) a log
  have g := Grown.bound ((show (Sum TidyLog TimerEvents) → Nat from (Sum.elim List.length (List.length (α := TimerEvent))))) seen
  have c := cleanupCost ((show TimerEvents → Nat from (List.length (α := TimerEvent)))) a tr
  have v := validationBound ((show (Sum RecordLog (Sum RecordGone.RISCV64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))))) → Nat from (recordCharge (Sum.elim RecordGone.RISCV64.History.count (Sum.elim List.length (Sum.elim DetectLoss.Machine.RISCV64.count (Sum.elim List.length (Sum.elim List.length (List.length (α := TimerEvent)))))))))) a (peerCheck a.b (cleaned a.b ring count f w))
  refine Nat.le_trans (costPair (costPair (costPair d g) c) v) ?_
  unfold recoveryLimit
  change tr.length ≤ 13*count+15 at limit
  omega

end Quic.OnAck.RISCV64
