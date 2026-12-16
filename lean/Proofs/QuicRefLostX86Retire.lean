import Proofs.QuicRefLostX86Reader
import Proofs.QuicRefLostX86Exit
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

def retireTrace (p : Buffers) (ref conn : Address) : List Event :=
  [⟨addr p.entry 155,3,[(.read,ref + 4,4)]⟩,⟨addr p.entry 158,8,[(.write,conn + 224,8)]⟩]

theorem retire_store (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 155) :
    let p := buffers a
    ∃ t, Steps p.entry (retireTrace p (frameRef a) (connection a)) s t ∧
      Control a t ∧ t.rip = addr p.entry 166 ∧
      View p (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).conn.toNat+224) (retireIndex a)) := by
  let p := buffers a
  have f : Field p (connection a + 224) ((req a).conn.toNat+224) :=
    a.input.field 224 (by decide) (by decide)
  have read := retire_read e h.toGate
  let u := scalar p.entry s 155
  let t := scalar p.entry u 158
  have path := scalarStep (s := s) 155 (by decide) (h.image e) h.pc h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction)
    (scalarStep (s := u) 158 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) (.stop t))
  have mem : t.mem = s.mem.writeSize .q (connection a + 224) (retireIndex a) := by
    change s.mem.writeSize .q (s.regs.r12 + 224) (s.mem.readSize .d (s.regs.rbp + 4) &&& 0xffffffff) = _
    rw [h.connPtr,h.refPtr,read]
  have done := h.toControl.store (t := t) e (h.view e) f _ mem h.running h.sp h.fixed
  have conn : u.regs.r12 = connection a := h.connPtr
  exact ⟨t,by simpa only [observe,retireTrace,h.refPtr,conn] using path,done.1,rfl,done.2⟩

end Quic.RefLost.X86_64
