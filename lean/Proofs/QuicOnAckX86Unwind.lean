import Proofs.QuicOnAckX86HasEvidence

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


theorem unwind (e : Loaded l a) (h : Sweep a q k m u z s 927) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((endLog os a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        (bytes t.mem) v.toNat = u v.toNat := by
  have words : Saved os.profile a.b (bytes s.mem) (saved a.initial) := by
    refine ⟨fun d w mem => h.bank.value _ _ ?_⟩
    unfold localSlots
    split <;> simp [stageSlots,mem]
  obtain ⟨t,last,abi,status,same⟩ := finish e (ending h.active words) c
  exact ⟨t,last,abi,status,by rw [same];exact h.bank.outside⟩

def duplicateLog (a : Invocation os) := anyEvidenceLog os.profile a.b ++ endLog os a.b

theorem duplicate (e : Loaded l a) (h : Sweep a q k m u z s 559) (zero : z.flags = 0)
    (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((duplicateLog a).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        (bytes t.mem) v.toNat = u v.toNat := by
  obtain ⟨v,gate,ready⟩ := anyEvidence e h
  rw [if_pos zero] at ready
  obtain ⟨t,last,result⟩ := unwind e ready c
  rw [duplicateLog,List.map_append]
  exact ⟨t,.append (.block gate (anyEvidenceScope e)) last,result⟩

end Quic.OnAck.X86_64
