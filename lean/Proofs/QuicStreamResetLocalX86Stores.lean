import Proofs.QuicStreamResetLocalX86Prefix
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


theorem saveCode (e : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 13)
    (pointer : s.regs.rcx = streamPtr a) (value : Address)
    (src : s.regs.rax = value) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (codeField (origin a))
    ∃ t, Steps p.entry [⟨addr p.entry 13,4,[(.write,v,8)]⟩] s t ∧
      t.rip = addr (buffers a).entry 17 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      current a t = (Write.mk (codeField (origin a)) 8 value.toNat).apply (current a s) := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (codeField (origin a))
  have g : Geometry os.profile p := e.geometry
  have fit : codeField (origin a) + 8 ≤ p.extent := a.input.codeFit
  have plus : s.regs.rcx + 64 = v := by
    rw [pointer]
    simp only [v,streamPtr,codeField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  let t := scalar p.entry s 13
  have mem : t.mem = s.mem.writeSize .q v value := by
    change s.mem.writeSize .q (s.regs.rcx + 64) (s.regs.rax) = _
    rw [plus,src]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact StreamDrop.X86_64.MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (g.stateInside fit) hi)
  have ct : Control a t := ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl frameW
  have run := scalarStep (s := s) 13 (by decide) (ctl.image e) pc ctl.live
    (codePC e) (by intro h; contradiction) (by intro h; contradiction) (.stop t)
  have obs : observe p.entry 13 s = ⟨addr p.entry 13,4,[(.write,v,8)]⟩ := by
    change Event.mk _ _ [(.write,s.regs.rcx + 64,8)] = _
    rw [plus]; rfl
  rw [obs] at run
  refine ⟨t,run,rfl,ct,pointer,?_⟩
  · unfold current
    rw [mem]; exact arenaStore _ g fit _

theorem saveFlags (e : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 53)
    (pointer : s.regs.rcx = streamPtr a) (value : Address)
    (src : s.regs.rax = value) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
    ∃ t, Steps p.entry [⟨addr p.entry 53,4,[(.write,v,8)]⟩] s t ∧
      t.rip = addr (buffers a).entry 57 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      current a t = (Write.mk (StreamDrop.flagsField (origin a)) 8 value.toNat).apply (current a s) := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
  have g : Geometry os.profile p := e.geometry
  have fit : StreamDrop.flagsField (origin a) + 8 ≤ p.extent := a.input.flagsFit
  have plus : s.regs.rcx + 48 = v := by
    rw [pointer]
    simp only [v,streamPtr,StreamDrop.flagsField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  let t := scalar p.entry s 53
  have mem : t.mem = s.mem.writeSize .q v value := by
    change s.mem.writeSize .q (s.regs.rcx + 48) (s.regs.rax) = _
    rw [plus,src]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact StreamDrop.X86_64.MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (g.stateInside fit) hi)
  have ct : Control a t := ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl frameW
  have run := scalarStep (s := s) 53 (by decide) (ctl.image e) pc ctl.live
    (codePC e) (by intro h; contradiction) (by intro h; contradiction) (.stop t)
  have obs : observe p.entry 53 s = ⟨addr p.entry 53,4,[(.write,v,8)]⟩ := by
    change Event.mk _ _ [(.write,s.regs.rcx + 48,8)] = _
    rw [plus]; rfl
  rw [obs] at run
  refine ⟨t,run,rfl,ct,pointer,?_⟩
  · unfold current
    rw [mem]; exact arenaStore _ g fit _

end Quic.StreamResetLocal.X86_64
