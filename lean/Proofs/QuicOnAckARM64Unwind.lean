import Proofs.QuicOnAckARM64HasEvidence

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


theorem unwind (e : Loaded l a) (h : Sweep a q k m u z s 836) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((endLog os a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Framed a t ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        (bytes t.mem) v.toNat = u v.toNat := by
  have words : Saved os.profile a.b (bytes s.mem) (saved a.initial) := by
    refine ⟨fun d w mem => h.bank.value _ _ ?_⟩
    unfold localSlots
    split <;> simp [stageSlots,frozen,mem]
  obtain ⟨t,last,abi,status,frame,same⟩ := finish e (ending h.active words) c
  exact ⟨t,last,abi,status,frame,by rw [same];exact h.bank.outside⟩

def duplicateLog (a : Invocation os) := anyEvidenceLog a.b ++ endLog os a.b

theorem duplicate (e : Loaded l a) (h : Sweep a q k m u z s 536) (zero : z.flags = 0)
    (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((duplicateLog a).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Framed a t ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        (bytes t.mem) v.toNat = u v.toNat := by
  obtain ⟨v,gate,ready⟩ := anyEvidence e h
  rw [if_pos zero] at ready
  obtain ⟨t,last,result⟩ := unwind e ready c
  rw [duplicateLog,List.map_append]
  exact ⟨t,.append (.block gate (anyEvidenceScope e)) last,result⟩

end Quic.OnAck.ARM64
