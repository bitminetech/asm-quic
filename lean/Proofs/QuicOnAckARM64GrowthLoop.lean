import Proofs.QuicOnAckARM64GrowthTrace
import Proofs.QuicOnAckGrowthRound

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {v : Address}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count i : Nat}

theorem growthLoop (e : Loaded l a) (img : RecordImage a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children Arm64.State)
    (view : RingView a.b u ring count) (todo : Nat) (size : i + todo = count)
    (h : Indexed a q k m (growthPrefix a.b (snapshot a.b m) ring u i) z (BitVec.ofNat 64 i) s 644) :
    ∃ es t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest)))))) es s t ∧
      Grown rest.Log a (fun j => growthChoice a.b (snapshot a.b m) ring j
        (growthPrefix a.b (snapshot a.b m) ring u j)) ring i todo es ∧
      Sweep a q k m (growthPrefix a.b (snapshot a.b m) ring u count) z t 748 := by
  induction todo generalizing i s with
  | zero =>
    rw [Nat.add_zero] at size
    subst i
    obtain ⟨t,path,done⟩ := growthStop e h (view.prefix e.geometry (Nat.le_refl _) _)
    exact ⟨_,t,.block path (growthGuardScope e),.stop,done⟩
  | succ n ih =>
    have ok : i < count := by omega
    obtain ⟨log,t,path,next,seen⟩ :=
      visitGrowth e img code y env rest h (view.prefix e.geometry (Nat.le_of_lt ok) _) ok
    obtain ⟨es,out,run,trace,done⟩ := ih (i := i+1) (by omega) next
    exact ⟨_,out,path.append run,.step seen trace,done⟩

end Quic.OnAck.ARM64
