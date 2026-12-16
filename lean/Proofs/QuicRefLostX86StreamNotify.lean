import Proofs.QuicRefLostX86Notify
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

def streamFlagTrace (p : Buffers) (v : Address) : List Event :=
  [⟨addr p.entry 271,4,[(.read,v,8),(.write,v,8)]⟩]

theorem streamFlag (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (prior : View (buffers a) (arena a s) (arena a a.initial))
    {b mask : Address} {d : Nat} (f : Field (buffers a) (b + 48) d)
    (here : s.rip = addr (buffers a).entry 271)
    (pointer : s.regs.rdi = b) (bits : s.regs.r13 = mask) :
    ∃ t, Steps (buffers a).entry (streamFlagTrace (buffers a) (b + 48)) s t ∧
      Control a t ∧ t.rip = addr (buffers a).entry 275 ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial) d
        (readWord (arena a a.initial) d ||| mask)) := by
  let p := buffers a
  let old := readWord (arena a a.initial) d
  have read := prior_word prior e f
  let t := scalar p.entry s 271
  have path := scalarStep (s := s) 271 (by decide) (h.image e) here h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) (.stop t)
  have mem : t.mem = s.mem.writeSize .q (b + 48) (old ||| mask) := by
    change s.mem.writeSize .q (s.regs.rdi + 48) (s.mem.readSize .q (s.regs.rdi + 48) ||| s.regs.r13) = _
    rw [pointer,bits,read]
  have done := h.store (t := t) e prior f _ mem h.running h.sp h.fixed
  exact ⟨t,by simpa only [observe,streamFlagTrace,pointer] using path,done.1,rfl,done.2⟩

end Quic.RefLost.X86_64
