import Proofs.QuicStreamResetLocalBits
import Proofs.QuicStreamResetLocalX86Record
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


theorem testReset (e : Loaded l a) (ctl : Control a s)
    (pc : s.rip = addr (buffers a).entry 21) (pointer : s.regs.rcx = streamPtr a) (f : Address)
    (word : s.regs.rax = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨addr p.entry 21,6,[]⟩,⟨addr p.entry 27,2,[]⟩] s t ∧
      t.rip = addr p.entry (if f.getLsbD 11 then 62 else 29) ∧
      Control a t ∧ t.regs.rcx = streamPtr a ∧ t.regs.rax = f ∧ current a t = current a s := by
  let p := buffers a
  let z := scalar p.entry s 21
  let t := scalar p.entry z 27
  have zero : z.flags.zf = decide (f.getLsbD 11 = false) := by
    change (Quic.HeapFree.X86_64.logic s .q (s.regs.rax &&& 2048)).flags.zf = _
    rw [word,Quic.HeapFree.X86_64.flag_zero]
    simp only [bitEleven]
  have ran := scalarStep (s := s) 21 (by decide) (ctl.image e) pc ctl.live (codePC e)
    (by intro h; contradiction) (by intro h; contradiction)
    (scalarStep (s := z) 27 (by decide) (ctl.image e) rfl ctl.live (codePC e)
      (by intro h; contradiction) (by intro h; contradiction) (.stop t))
  refine ⟨t,ran,?_,ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl
    (StreamDrop.X86_64.MemoryFrame.refl _ _),pointer,word,rfl⟩
  change addr p.entry (if z.flags.zf then 29 else 62) = _
  rw [zero]; cases f.getLsbD 11 <;> rfl

theorem testReceiver (e : Loaded l a) (ctl : Control a s)
    (pc : s.rip = addr (buffers a).entry 35) (pointer : s.regs.rcx = streamPtr a) (f : Address)
    (word : s.regs.rax = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨addr p.entry 35,6,[]⟩,⟨addr p.entry 41,2,[]⟩] s t ∧
      t.rip = addr p.entry (if f.getLsbD 8 then 49 else 43) ∧
      Control a t ∧ t.regs.rcx = streamPtr a ∧ t.regs.rax = f ∧ current a t = current a s := by
  let p := buffers a
  let z := scalar p.entry s 35
  let t := scalar p.entry z 41
  have zero : z.flags.zf = decide (f.getLsbD 8 = false) := by
    change (Quic.HeapFree.X86_64.logic s .q (s.regs.rax &&& 256)).flags.zf = _
    rw [word,Quic.HeapFree.X86_64.flag_zero]
    simp only [StreamDrop.bitEight]
  have ran := scalarStep (s := s) 35 (by decide) (ctl.image e) pc ctl.live (codePC e)
    (by intro h; contradiction) (by intro h; contradiction)
    (scalarStep (s := z) 41 (by decide) (ctl.image e) rfl ctl.live (codePC e)
      (by intro h; contradiction) (by intro h; contradiction) (.stop t))
  refine ⟨t,ran,?_,ctl.keep e rfl rfl rfl (by intros; rfl) rfl rfl
    (StreamDrop.X86_64.MemoryFrame.refl _ _),pointer,word,rfl⟩
  change addr p.entry (if z.flags.zf then 43 else 49) = _
  rw [zero]; cases f.getLsbD 8 <;> rfl

end Quic.StreamResetLocal.X86_64
