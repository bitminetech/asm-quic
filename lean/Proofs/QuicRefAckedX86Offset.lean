import Proofs.QuicRefAckedX86Packet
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
set_option maxHeartbeats 950000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


structure OffsetReady (a : Invocation os) (s : Cpu) : Prop extends Selected a s where
  pc : AtSite a s 64
  startValue : s.regs.rsi = (packet a).start

def offsetTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨addr p.entry 52,4,[(.read,ref+8,8)]⟩,⟨addr p.entry 56,4,[]⟩,⟨addr p.entry 60,4,[]⟩]

open Quic.HeapFree.X86_64 (write atPC)

private theorem shiftAmbient (k : ShiftKind) (s : Cpu) :
    ambient (shift16 s k) = ambient s := by
  have preserve (a v : Val) (cf ofl af : Bool) :
      (Flags.shiftFlags k .q a v 16 cf ofl af s.flags).df = s.flags.df := rfl
  simp [ambient,shift16,write,Cpu.undefBit,Oracle.draw,preserve]

private theorem shift_frame (base : Address) (h : Selected a s) (i : Nat)
    (k : i = 56 ∨ i = 60) : Selected a (scalar base s i) := by
  let t := scalar base s i
  have mem : t.mem = s.mem := by
    rcases k with rfl|rfl <;> simp [t,scalar,atPC,shift16,write,Cpu.undefBit,Oracle.draw]
  have live : t.ms = s.ms := by
    rcases k with rfl|rfl <;> simp [t,scalar,atPC,shift16,write,Cpu.undefBit,Oracle.draw]
  have reg : t.regs = {s.regs with rsi := t.regs.rsi} := by
    rcases k with rfl|rfl <;> simp [t,scalar,atPC,shift16,write,Cpu.undefBit,Oracle.draw,Regs.set]
  have env : ambient t = ambient s := by
    rcases k with rfl|rfl <;> exact shiftAmbient _ _
  have preserve (u : Cpu) (hm : u.mem = s.mem) (hl : u.ms = s.ms)
      (hr : u.regs = {s.regs with rsi := u.regs.rsi}) (ha : ambient u = ambient s) :
      Selected a u := by
    refine ⟨⟨hl.trans h.running,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
    · rw [hr];exact h.sp
    · unfold Fixed
      rw [hr,ha]
      exact h.fixed
    · rw [hm];exact h.saved
    · rw [hm];exact h.writes
    · rw [hr];exact h.base
    · rw [hr];exact h.refPtr
    · rw [hm];exact h.stack
    · rw [hr];exact h.result
    · rw [hm];exact h.first
  exact preserve t mem live reg env

private theorem shift_value (base : Address) (s : Cpu) :
    (scalar base (scalar base s 56) 60).regs.rsi = (s.regs.rsi <<< (16 : Nat)) >>> (16 : Nat) := rfl

theorem offset_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Selected a s)
    (pc : AtSite a s 52) :
    ∃ t, Steps (buffers a).entry (offsetTrace (buffers a) (frameRef a)) s t ∧ OffsetReady a t := by
  let p := buffers a
  let u := scalar p.entry s 52
  let v := scalar p.entry u 56
  let t := scalar p.entry v 60
  have su : Selected a u :=
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,h.result,h.first⟩
  have sv : Selected a v := shift_frame p.entry su 56 (Or.inl rfl)
  have st : Selected a t := shift_frame p.entry sv 60 (Or.inr rfl)
  have image := h.image e
  have code := canonical_code e
  have imageU : readsImage u.mem.read p.entry x86Image := su.image e
  have imageV : readsImage v.mem.read p.entry x86Image := sv.image e
  have path := scalarStep (s := s) 52 (by decide) image pc h.running code
    targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (52 : Nat) ≠ 123) bad))
    (scalarStep (s := u) 56 (by decide) imageU rfl su.running code
      targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (56 : Nat) ≠ 123) bad))
      (scalarStep (s := v) 60 (by decide) imageV rfl sv.running code
        targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (60 : Nat) ≠ 123) bad)) (.stop t)))
  refine ⟨t,by simpa only [offsetTrace,observe,h.refPtr] using path,
    st,rfl,?_⟩
  rw [show t.regs.rsi = _ from shift_value p.entry u]
  change (s.mem.readSize .q (s.regs.rbp + 8) <<< (16 : Nat)) >>> (16 : Nat) = _
  rw [h.refPtr,h.start e,packed_start]

end Quic.RefAcked.X86_64
