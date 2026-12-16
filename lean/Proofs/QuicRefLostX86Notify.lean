import Proofs.QuicRefLostX86Store
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.RangesAdd (readWord)

def connFlagTrace (p : Buffers) (v : Address) : List Event :=
  [⟨addr p.entry 277,5,[(.read,v,8),(.write,v,8)]⟩]

theorem connFlag (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (prior : View (buffers a) (arena a s) (arena a a.initial))
    {b mask : Address} {d : Nat} (f : Field (buffers a) (b + 72) d)
    (here : s.rip = addr (buffers a).entry 277)
    (pointer : s.regs.r12 = b) (bits : s.regs.rcx = mask) :
    ∃ t, Steps (buffers a).entry (connFlagTrace (buffers a) (b + 72)) s t ∧
      Control a t ∧ t.rip = addr (buffers a).entry 282 ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial) d
        (readWord (arena a a.initial) d ||| mask)) := by
  let p := buffers a
  let old := readWord (arena a a.initial) d
  have read := prior_word prior e f
  let t := scalar p.entry s 277
  have path := scalarStep (s := s) 277 (by decide) (h.image e) here h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) (.stop t)
  have mem : t.mem = s.mem.writeSize .q (b + 72) (old ||| mask) := by
    change s.mem.writeSize .q (s.regs.r12 + 72) (s.mem.readSize .q (s.regs.r12 + 72) ||| s.regs.rcx) = _
    rw [pointer,bits,read]
  have done := h.store (t := t) e prior f _ mem h.running h.sp h.fixed
  exact ⟨t,by simpa only [observe,connFlagTrace,pointer] using path,done.1,rfl,done.2⟩

end Quic.RefLost.X86_64
