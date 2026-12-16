import Proofs.QuicDiscardSpaceX86Prior
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

theorem frameScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 104) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (slot p i) w :=
  stack_room g i w fit pos

theorem returnRoom (g : Geometry os.profile p) :
    inside (p.stackRead os.profile) (slot p 104) 8 := by
  have base : slot p 104 = p.sp := by unfold slot frame; bv_omega
  rw [base]
  change (p.stackWrite os.profile).base.toNat ≤ p.sp.toNat ∧
    p.sp.toNat + 8 ≤ (p.stackWrite os.profile).base.toNat + (totalSize os.profile + os.profile.stack)
  have space := g.space
  rw [g.stack_nat,show os.profile.stack = 8 by cases os <;> rfl]
  omega

theorem Spills.stateWrite {m t : Mem} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame p.ram.Contains m t) : Spills p s t := by
  have keep (i : Nat) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.readSize .q (slot p i) = m.readSize .q (slot p i) := by
    apply w.read64
    exact fun _ hi hit => g.stateApart _ hit (offset_in g.stackValid fit hi)
  exact ⟨(keep 96 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbx,
    (keep 88 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbp,
    (keep 80 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr12,
    (keep 72 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr13,
    (keep 64 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr14,
    (keep 56 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr15,
    (keep 104 (returnRoom g)).trans h.link⟩

theorem Control.store {orig : Bytes} (h : Control a s) (e : Loaded l a)
    (prior : View (buffers a) (arena a s) orig)
    {v : Address} {d : Nat} (f : Field (buffers a) v d) (w : Address)
    (mem : t.mem = s.mem.writeSize .q v w)
    (running : t.ms = none) (sp : t.regs.rsp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) (StreamLost.writeWord orig d w) := by
  have writes : MemoryFrame (buffers a).ram.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid (f.area e.geometry) hi
  exact ⟨⟨running,sp,fixed,h.saved.stateWrite e.geometry writes,
    h.writes.trans (writes.weaken fun _ => Or.inl)⟩,word_effect prior e f w mem⟩

end Quic.DiscardSpace.Machine.X86_64
