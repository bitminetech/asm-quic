import Proofs.QuicRefLostARM64Reader
import Proofs.QuicRefLostARM64Exit
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def retireTrace (p : Buffers) (ref conn : Address) : List Event :=
  [⟨p.entry + 164,4,[(.read,ref + 4,4)]⟩,⟨p.entry + 168,4,[(.write,conn + 224,8)]⟩]

theorem retire_store (e : Loaded l a) (h : Testing a s 164) :
    let p := buffers a
    ∃ t, Steps p.entry (retireTrace p (frameRef a) (connection a)) s t ∧
      Control a t ∧ t.pc = p.entry + 172 ∧
      View p (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).conn.toNat+224) (retireIndex a)) := by
  let p := buffers a
  have f : Field p (connection a + 224) ((req a).conn.toNat+224) :=
    a.input.field 224 (by decide) (by decide)
  have read := retire_read e h.toGate
  let u := scalar s 41
  let t := scalar u 42
  have pc : u.pc = p.entry + 168 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have rd : Grant s 41 := by
    change s.mem.canRead (reg s 20 + 4) 4 = true
    rw [h.refPtr]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inl (ref_scope e 4 4 (by decide) (by decide))))
  have wr : Grant u 42 := by
    change s.mem.canWrite (reg s 21 + 224) 8 = true
    rw [h.connPtr,h.writes.writeable]
    exact e.writable _ _ (Or.inl (f.area e.geometry))
  have path := scalarStep (s := s) ⟨41,by decide⟩ (h.image e) h.running h.pc rd
    (scalarStep (s := u) ⟨42,by decide⟩ (h.image e) h.running pc wr (.stop t))
  have mem : t.mem = s.mem.write64 (connection a + 224) (retireIndex a) := by
    change s.mem.write64 (reg s 21 + 224) ((s.mem.read32 (reg s 20 + 4)).setWidth 64) = _
    rw [h.connPtr,h.refPtr,read]
  have fx : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro i bound n19 n20 n21 n22 n23 n24 n29 n30
    have ne : i ≠ 10#5 := by intro eq;subst i;contradiction
    rw [← h.fixed.2 i bound n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 10 ((s.mem.read32 (reg s 20 + 4)).setWidth 64)).read i = _
    simp [RegFile.read,RegFile.write,ne]
  have done := h.toControl.store (t := t) e (h.view e) f _ mem h.running h.sp fx
  have conn : reg u 21 = connection a := h.connPtr
  refine ⟨t,by simpa only [observe,retireTrace,h.refPtr,conn] using path,done.1,?_,done.2⟩
  change u.pc + 4 = _
  rw [pc,BitVec.add_assoc]; rfl

end Quic.RefLost.ARM64
