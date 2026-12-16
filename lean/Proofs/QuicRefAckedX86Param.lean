import Proofs.QuicRefAckedX86Offset
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


structure Params (a : Invocation os) (s : Cpu) : Prop extends Selected a s where
  pc : AtSite a s 75
  startValue : s.regs.rsi = (packet a).start
  lengthValue : s.regs.rdx = (packet a).length
  finValue : s.regs.rcx = (packet a).fin

def paramTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨addr p.entry 64,4,[(.read,ref+14,2)]⟩,⟨addr p.entry 68,4,[(.read,ref+1,1)]⟩,⟨addr p.entry 72,3,[]⟩]

theorem param_run (e : Loaded l a) (targets : Targets (buffers a)) (h : OffsetReady a s) :
    ∃ t, Steps (buffers a).entry (paramTrace (buffers a) (frameRef a)) s t ∧ Params a t := by
  let p := buffers a
  let u := scalar p.entry s 64
  let v := scalar p.entry u 68
  let t := scalar p.entry v 72
  have image := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 64 (by decide) image h.pc h.running code
    targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (64 : Nat) ≠ 123) bad))
    (scalarStep (s := u) 68 (by decide) image rfl h.running code
      targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (68 : Nat) ≠ 123) bad))
      (scalarStep (s := v) 72 (by decide) image rfl h.running code
        targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (72 : Nat) ≠ 123) bad)) (.stop t)))
  have ptr : u.regs.rbp = frameRef a := h.refPtr
  refine ⟨t,by simpa only [paramTrace,observe,ptr,h.refPtr] using path,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,h.result,h.first⟩,
    rfl,h.startValue,?_,?_⟩
  · change s.mem.readSize .w (s.regs.rbp + 14) &&& 65535 = _
    rw [h.refPtr,h.toSelected.length e]
  · change (s.mem.readSize .b (s.regs.rbp + 1) &&& 255) &&& 1 = _
    have byte : s.mem.readSize .b (s.regs.rbp + 1) =
        (s.mem.read (s.regs.rbp + 1)).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,Size.bytes]
    rw [byte,h.refPtr,h.toSelected.fin e,BitVec.and_assoc]
    exact packed_fin a

end Quic.RefAcked.X86_64
