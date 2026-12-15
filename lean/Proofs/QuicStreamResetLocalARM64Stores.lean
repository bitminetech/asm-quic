import Proofs.QuicStreamResetLocalARM64Prefix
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


theorem saveCode (e : Loaded l a) (ctl : Control a s) (pc : s.pc = (buffers a).entry + 20)
    (pointer : reg s 3 = streamPtr a) (value : Address)
    (src : reg s 4 = value) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (codeField (origin a))
    ∃ t, Steps p.entry [⟨p.entry + 20,4,[(.write,v,8)]⟩] s t ∧
      t.pc = (buffers a).entry + 24 ∧ Control a t ∧ reg t 3 = streamPtr a ∧
      current a t = (Write.mk (codeField (origin a)) 8 value.toNat).apply (current a s) := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (codeField (origin a))
  have g : Geometry os.profile p := e.geometry
  have fit : codeField (origin a) + 8 ≤ p.extent := a.input.codeFit
  have plus : reg s 3 + 64 = v := by
    rw [pointer]
    simp only [v,streamPtr,codeField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  let t := scalar s 5
  have mem : t.mem = s.mem.write64 v value := by
    change s.mem.write64 (reg s 3 + 64) (reg s 4) = _
    rw [plus,src]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact StreamDrop.ARM64.MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (g.stateInside fit) hi)
  have ct : Control a t := ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl frameW
  have grant : Grant s 5 := by
    change s.mem.canWrite (reg s 3 + 64) 8 = true
    rw [plus,ctl.memory.writeable]
    exact e.writable _ _ (Or.inl (g.stateInside fit))
  have run := scalarStep (s := s) ⟨5,by decide⟩ (ctl.image e) ctl.live pc grant (.stop t)
  have obs : observe p.entry 5 s = ⟨p.entry + 20,4,[(.write,v,8)]⟩ := by
    change Event.mk _ _ [(.write,reg s 3 + 64,8)] = _
    rw [plus]; rfl
  rw [obs] at run
  refine ⟨t,run,?_,ct,pointer,?_⟩
  · change s.pc + 4 = _
    rw [pc]; bv_omega
  · unfold current
    rw [mem]; exact arenaStore _ g fit _

theorem saveFlags (e : Loaded l a) (ctl : Control a s) (pc : s.pc = (buffers a).entry + 64)
    (pointer : reg s 3 = streamPtr a) (value : Address)
    (src : reg s 9 = value) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
    ∃ t, Steps p.entry [⟨p.entry + 64,4,[(.write,v,8)]⟩] s t ∧
      t.pc = (buffers a).entry + 68 ∧ Control a t ∧ reg t 3 = streamPtr a ∧
      current a t = (Write.mk (StreamDrop.flagsField (origin a)) 8 value.toNat).apply (current a s) := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
  have g : Geometry os.profile p := e.geometry
  have fit : StreamDrop.flagsField (origin a) + 8 ≤ p.extent := a.input.flagsFit
  have plus : reg s 3 + 48 = v := by
    rw [pointer]
    simp only [v,streamPtr,StreamDrop.flagsField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  let t := scalar s 16
  have mem : t.mem = s.mem.write64 v value := by
    change s.mem.write64 (reg s 3 + 48) (reg s 9) = _
    rw [plus,src]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact StreamDrop.ARM64.MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (g.stateInside fit) hi)
  have ct : Control a t := ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl frameW
  have grant : Grant s 16 := by
    change s.mem.canWrite (reg s 3 + 48) 8 = true
    rw [plus,ctl.memory.writeable]
    exact e.writable _ _ (Or.inl (g.stateInside fit))
  have run := scalarStep (s := s) ⟨16,by decide⟩ (ctl.image e) ctl.live pc grant (.stop t)
  have obs : observe p.entry 16 s = ⟨p.entry + 64,4,[(.write,v,8)]⟩ := by
    change Event.mk _ _ [(.write,reg s 3 + 48,8)] = _
    rw [plus]; rfl
  rw [obs] at run
  refine ⟨t,run,?_,ct,pointer,?_⟩
  · change s.pc + 4 = _
    rw [pc]; bv_omega
  · unfold current
    rw [mem]; exact arenaStore _ g fit _

end Quic.StreamResetLocal.ARM64
