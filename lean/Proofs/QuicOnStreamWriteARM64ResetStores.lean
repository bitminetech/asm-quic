import Proofs.QuicOnStreamWriteARM64ResetExit

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


namespace Cleanup

open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (subinside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

def Stores (a : Invocation os) (event : Event) :=
  ∀ v n, (.write,v,n) ∈ event.data →
    ∀ j < n, Writable os.profile a.b (v + BitVec.ofNat 64 j)

theorem stores (e : Loaded load a) {event : Event}
    (h : StreamResetLocal.Registered.inScope os.profile (a.b.resetBuffers os.profile) event) :
    Stores a event := by
  intro v n atOp j hj
  have granted (hit : inside a.b.arena v n ∨ inside (a.b.scratch os.profile) v n) :
      Writable os.profile a.b (v + BitVec.ofNat 64 j) :=
    hit.imp (fun yes => offset_in e.geometry.state yes hj)
      (fun yes => offset_in e.geometry.scratch yes hj)
  rcases h with h|h|h
  · exact granted (Or.imp id (subinside (reset_writes e)) (h.2 _ atOp))
  · exact granted (Or.imp id (subinside (drop_writes e)) (h.2 _ atOp))
  · exact granted (Or.imp id (subinside (receive_writes e)) (h.2 _ atOp))

theorem half {allow : Address → Prop} (m : Memory) (p : Address) (v : BitVec 32)
    (fit : ∀ j < 4, allow (p + BitVec.ofNat 64 j)) :
    MemoryFrame allow m (m.write32 p v) := by
  have h := StreamDrop.ARM64.MemoryFrame.word32 m p v fit
  exact ⟨h.outside,h.perm,h.readable⟩

theorem pair {allow : Address → Prop} (m : Memory) (p x y : Address)
    (fit : ∀ j < 16, allow (p + BitVec.ofNat 64 j)) :
    MemoryFrame allow m ((m.write64 p x).write64 (p+8) y) := by
  apply (MemoryFrame.word m p x (fun j hj => fit j (by omega))).trans
  apply MemoryFrame.word
  intro j hj
  rw [BitVec.add_assoc,show (8 : Address) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8+j) by bv_omega]
  exact fit _ (by omega)

def passive : Instr → Bool
  | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _
  | .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .ret _
  | .bl _ | .ldp _ _ _ _ _ | .logicalImm _ _ _ _ _ => true
  | _ => false

def Preserved (a : Invocation os) (s u : State) : Prop :=
  MemoryFrame (Writable os.profile a.b) s.mem u.mem ∧
    (u.tpidrEl0,u.fpsr) = (s.tpidrEl0,s.fpsr)

theorem passive_kept (a : Invocation os) (s : State) (ins : Instr) (known : passive ins = true) :
    Preserved a s ((Quic.HeapFree.ARM64.program 0).evalInst ins s) := by
  cases ins <;> simp only [passive, Bool.false_eq_true] at known
  all_goals simp only [Preserved,Program.evalInst,execInstWithSvc,
    execLdr,execLdp,execLogicalImm,execAddSubImm,execAddSubShift,execMoveWide,execDataProc1,execDataProc2,
    execLogicalShift,execCondSelect,execInst,evalAddSub,State.setMem,State.setStatus,State.writeReg,
    State.writeReg64,State.setPState,State.advancePC,State.setPC]
  all_goals try exact ⟨MemoryFrame.refl _ _,rfl⟩
  all_goals (repeat' split <;> try exact ⟨MemoryFrame.refl _ _,rfl⟩)

  all_goals exact ⟨MemoryFrame.refl _ _,trivial⟩

theorem single (width : MemWidth) (r : Reg) (m : AddrMode)
    (valid : width = .X64 ∨ width = .W32)
    (fit : ∀ j < width.bytes, Writable os.profile a.b ((evalAddrMode s m).1 + BitVec.ofNat 64 j)) :
    Preserved a s (execStr width r m s) := by
  obtain ⟨v,w,h⟩ : ∃ v w, evalAddrMode s m = (v,w) := ⟨_,_,rfl⟩
  rw [h] at fit
  simp only [execStr,h]
  split
  · exact ⟨MemoryFrame.refl _ _,rfl⟩
  split
  · exact ⟨MemoryFrame.refl _ _,rfl⟩
  rcases w with _|⟨b,z⟩ <;> rcases valid with rfl|rfl
  all_goals first
    | exact ⟨MemoryFrame.word _ _ _ fit,rfl⟩
    | exact ⟨half _ _ _ fit,rfl⟩
    | cases b <;> first | exact ⟨MemoryFrame.word _ _ _ fit,rfl⟩ | exact ⟨half _ _ _ fit,rfl⟩

theorem double (x y : Reg) (m : AddrMode)
    (fit : ∀ j < 16, Writable os.profile a.b ((evalAddrMode s m).1 + BitVec.ofNat 64 j)) :
    Preserved a s (execStp .W64 x y m s) := by
  obtain ⟨v,w,h⟩ : ∃ v w, evalAddrMode s m = (v,w) := ⟨_,_,rfl⟩
  rw [h] at fit
  simp only [execStp,h]
  split
  · exact ⟨MemoryFrame.refl _ _,rfl⟩
  split
  · exact ⟨MemoryFrame.refl _ _,rfl⟩
  rcases w with _|⟨b,z⟩
  · exact ⟨pair _ _ _ _ fit,rfl⟩
  · cases b <;> exact ⟨pair _ _ _ _ fit,rfl⟩

end Cleanup

end Quic.OnStreamWrite.ARM64
