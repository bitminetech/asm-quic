import Proofs.QuicRefAckedX86Miss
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


private theorem isReset (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64) 7 f).zf = decide (v = 7) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

def liveTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨addr p.entry 46,4,[(.read,ref,1)]⟩,⟨addr p.entry 50,2,[]⟩]

theorem live_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Selected a s)
    (pc : AtSite a s 46) :
    ∃ t, Steps (buffers a).entry (liveTrace (buffers a) (frameRef a)) s t ∧ Selected a t ∧
      AtSite a t (if tag a = 7 then 103 else 52) := by
  let p := buffers a
  let u := scalar p.entry s 46
  let t := scalar p.entry u 50
  have image := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 46 (by decide) image pc h.running code
    targets.lookup targets.stream targets.reset (by intro bad;contradiction)
    (scalarStep (s := u) 50 (by decide) image rfl h.running code
      targets.lookup targets.stream targets.reset (by intro bad;contradiction) (.stop t))
  have flag : u.flags.zf = decide (tag a = 7) := by
    change (Flags.sub .b (s.mem.readSize .b s.regs.rbp) 7 s.flags).zf = _
    have byte : s.mem.readSize .b s.regs.rbp = (s.mem.read s.regs.rbp).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,Size.bytes]
    rw [byte,h.refPtr,tag_read e h.stack,isReset]
  refine ⟨t,by simpa only [liveTrace,observe,h.refPtr] using path,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,h.result,h.first⟩,?_⟩
  change addr p.entry (if u.flags.zf then 103 else 52) = _
  simp only [flag,decide_eq_true_eq,p]

end Quic.RefAcked.X86_64
