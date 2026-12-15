import Proofs.QuicStreamResetLocalBits
import Proofs.QuicStreamResetLocalARM64Record
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}


theorem testReset (e : Loaded l a) (ctl : Control a s)
    (pc : s.pc = (buffers a).entry + 28) (pointer : reg s 3 = streamPtr a) (f : Address)
    (word : reg s 9 = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨p.entry + 28,4,[]⟩,⟨p.entry + 32,4,[]⟩] s t ∧
      t.pc = p.entry + (if f.getLsbD 11 then 72 else 36) ∧
      Control a t ∧ reg t 3 = streamPtr a ∧ reg t 9 = f ∧ current a t = current a s := by
  let p := buffers a
  let z := scalar s 7
  let t := scalar z 8
  have zero : z.pstate.z = decide (f.getLsbD 11 = false) := by
    change ((reg s 9 &&& 2048) == 0) = _
    rw [word,Bool.eq_iff_iff]
    simp only [beq_iff_eq,decide_eq_true_eq,bitEleven]
  have pc' : z.pc = p.entry + 32 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have ran := scalarStep (s := s) ⟨7,by decide⟩ (ctl.image e) ctl.live pc trivial
    (scalarStep (s := z) ⟨8,by decide⟩ (ctl.image e) ctl.live pc' trivial (.stop t))
  have target : t = z.setPC (p.entry + (if f.getLsbD 11 then 72 else 36)) := by
    change (program 0).evalInst (.bCond .NE 40) z = _
    simp only [Program.evalInst,execInstWithSvc,ConditionHolds,zero,pc']
    cases f.getLsbD 11 <;> simp [State.advancePC,State.setPC,pc',BitVec.add_assoc]
  refine ⟨t,ran,?_⟩
  rw [target]
  exact ⟨rfl,ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl
    (StreamDrop.ARM64.MemoryFrame.refl _ _),pointer,word,rfl⟩

theorem testReceiver (e : Loaded l a) (ctl : Control a s)
    (pc : s.pc = (buffers a).entry + 44) (pointer : reg s 3 = streamPtr a) (f : Address)
    (word : reg s 9 = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨p.entry + 44,4,[]⟩,⟨p.entry + 48,4,[]⟩] s t ∧
      t.pc = p.entry + (if f.getLsbD 8 then 60 else 52) ∧
      Control a t ∧ reg t 3 = streamPtr a ∧ reg t 9 = f ∧ current a t = current a s := by
  let p := buffers a
  let z := scalar s 11
  let t := scalar z 12
  have zero : z.pstate.z = decide (f.getLsbD 8 = false) := by
    change ((reg s 9 &&& 256) == 0) = _
    rw [word,Bool.eq_iff_iff]
    simp only [beq_iff_eq,decide_eq_true_eq,StreamDrop.bitEight]
  have pc' : z.pc = p.entry + 48 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have ran := scalarStep (s := s) ⟨11,by decide⟩ (ctl.image e) ctl.live pc trivial
    (scalarStep (s := z) ⟨12,by decide⟩ (ctl.image e) ctl.live pc' trivial (.stop t))
  have target : t = z.setPC (p.entry + (if f.getLsbD 8 then 60 else 52)) := by
    change (program 0).evalInst (.bCond .NE 12) z = _
    simp only [Program.evalInst,execInstWithSvc,ConditionHolds,zero,pc']
    cases f.getLsbD 8 <;> simp [State.advancePC,State.setPC,pc',BitVec.add_assoc]
  refine ⟨t,ran,?_⟩
  rw [target]
  exact ⟨rfl,ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl
    (StreamDrop.ARM64.MemoryFrame.refl _ _),pointer,word,rfl⟩

end Quic.StreamResetLocal.ARM64
