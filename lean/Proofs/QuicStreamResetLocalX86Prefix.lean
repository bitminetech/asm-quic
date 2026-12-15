import Proofs.QuicStreamResetLocalX86State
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

def prefixTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 0,4,[]⟩,⟨addr p.entry 4,3,[(.read,p.offset,8)]⟩,
   ⟨addr p.entry 7,3,[]⟩,⟨addr p.entry 10,3,[(.read,p.error,8)]⟩]

theorem start (e : Loaded l a) :
    let p := buffers a
    ∃ t, Steps p.entry (prefixTrace p) a.initial t ∧
      t.rip = addr p.entry 13 ∧ Control a t ∧
      t.regs.rcx = streamPtr a ∧ t.regs.rax = BitVec.ofNat 64 (errorCode a) ∧
      ∀ i < p.extent, current a t i = original a i := by
  let p := buffers a
  let s := a.initial
  have g : Geometry os.profile p := e.geometry
  have entryPC : s.rip = p.entry := e.pc.trans e.link.parent.symm
  have img := e.wrapperImage
  rw [← e.link.parent] at img
  let s0 := scalar p.entry s 0
  let s4 := scalar p.entry s0 4
  let s7 := scalar p.entry s4 7
  let s10 := scalar p.entry s7 10
  have f : MemoryFrame (allowed p) s.mem s0.mem := StreamDrop.X86_64.MemoryFrame.refl _ _
  have pc : s.rip = addr p.entry 0 := by simpa [addr,Quic.HeapFree.X86_64.addr] using entryPC
  have off : s0.mem.readSize .q p.offset = BitVec.ofNat 64 (origin a) := by
    rw [keepInput e f p.offset (Or.inl rfl)]
    have h : origin a = (s.mem.readSize .q p.offset).toNat := Quic.HeapFree.X86_64.le64 _ _ g.offsetValid
    rw [h,BitVec.ofNat_toNat]; rfl
  have err : s0.mem.readSize .q p.error = BitVec.ofNat 64 (errorCode a) := by
    rw [keepInput e f p.error (Or.inr rfl)]
    have h : errorCode a = (s.mem.readSize .q p.error).toNat := Quic.HeapFree.X86_64.le64 _ _ g.errorValid
    rw [h,BitVec.ofNat_toNat]; rfl
  have path : Steps p.entry (prefixTrace p) s s10 := by
    have run := scalarStep (s := s) 0 (by decide) img pc e.live
      (codePC e) (by intro h; contradiction) (by intro h; contradiction)
      (scalarStep (s := s0) 4 (by decide) img rfl e.live
      (codePC e) (by intro h; contradiction) (by intro h; contradiction)
      (scalarStep (s := s4) 7 (by decide) img rfl e.live
      (codePC e) (by intro h; contradiction) (by intro h; contradiction)
      (scalarStep (s := s7) 10 (by decide) img rfl e.live
      (codePC e) (by intro h; contradiction) (by intro h; contradiction) (.stop s10))))
    have h1 : observe p.entry 4 s0 = ⟨addr p.entry 4,3,[(.read,p.offset,8)]⟩ := by
      change Event.mk _ _ [(.read,a.initial.regs.rsi,8)] = _
      rw [e.arg1]; rfl
    have h2 : observe p.entry 10 s7 = ⟨addr p.entry 10,3,[(.read,p.error,8)]⟩ := by
      change Event.mk _ _ [(.read,a.initial.regs.rdx,8)] = _
      rw [e.arg2]; rfl
    rw [h1,h2] at run
    exact run
  refine ⟨s10,path,rfl,?_,?_,?_,?_⟩
  · refine ⟨?_,e.live,rfl,?_,e.arg0,e.arg1,e.ret,f⟩
    · exact congrArg (· - 8) e.sp
    · intro j hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change s0.mem.readSize .q a.initial.regs.rsi + a.initial.regs.rdi = _
    rw [e.arg0,e.arg1,off,BitVec.add_comm]
  · change s0.mem.readSize .q a.initial.regs.rdx = _
    rw [e.arg2]; exact err
  · exact fun _ _ => rfl

end Quic.StreamResetLocal.X86_64
