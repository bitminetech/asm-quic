import Proofs.QuicStreamResetLocalX86Branch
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


theorem markReset (e : Loaded l a) (ctl : Control a s)
    (pc : s.rip = addr (buffers a).entry 29) (pointer : s.regs.rcx = streamPtr a) (f : Address)
    (word : s.regs.rax = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨addr p.entry 29,6,[]⟩] s t ∧
      t.rip = addr (buffers a).entry 35 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      t.regs.rax = f ||| 18944 ∧ current a t = current a s := by
  let p := buffers a
  let t := scalar p.entry s 29
  have ran := scalarStep (s := s) 29 (by decide) (ctl.image e) pc ctl.live (codePC e)
    (by intro h; contradiction) (by intro h; contradiction) (.stop t)
  refine ⟨t,ran,rfl,ctl.keep e rfl rfl rfl ?_ rfl rfl
    (StreamDrop.X86_64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · intro j high
    rcases high with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [← word]
    rfl

theorem markStop (e : Loaded l a) (ctl : Control a s)
    (pc : s.rip = addr (buffers a).entry 43) (pointer : s.regs.rcx = streamPtr a) (f : Address)
    (word : s.regs.rax = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨addr p.entry 43,6,[]⟩] s t ∧
      t.rip = addr (buffers a).entry 49 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      t.regs.rax = f ||| 1280 ∧ current a t = current a s := by
  let p := buffers a
  let t := scalar p.entry s 43
  have ran := scalarStep (s := s) 43 (by decide) (ctl.image e) pc ctl.live (codePC e)
    (by intro h; contradiction) (by intro h; contradiction) (.stop t)
  refine ⟨t,ran,rfl,ctl.keep e rfl rfl rfl ?_ rfl rfl
    (StreamDrop.X86_64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · intro j high
    rcases high with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [← word]
    rfl

theorem clearPending (e : Loaded l a) (ctl : Control a s)
    (pc : s.rip = addr (buffers a).entry 49) (pointer : s.regs.rcx = streamPtr a) (f : Address)
    (word : s.regs.rax = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨addr p.entry 49,4,[]⟩] s t ∧
      t.rip = addr (buffers a).entry 53 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      t.regs.rax = f &&& (-13) ∧ current a t = current a s := by
  let p := buffers a
  let t := scalar p.entry s 49
  have ran := scalarStep (s := s) 49 (by decide) (ctl.image e) pc ctl.live (codePC e)
    (by intro h; contradiction) (by intro h; contradiction) (.stop t)
  refine ⟨t,ran,rfl,ctl.keep e rfl rfl rfl ?_ rfl rfl
    (StreamDrop.X86_64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · intro j high
    rcases high with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [← word]
    rfl

end Quic.StreamResetLocal.X86_64
