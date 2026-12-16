import Proofs.QuicRefLostX86Discard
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

structure RetryReady (a : Invocation os) (s : Cpu) : Prop extends Crypto a s where
  pc : AtSite a s 91
  startValue : s.regs.rcx = (packet a).first

def retryRead (p : Buffers) (ref : Address) : List Event :=
  [⟨addr p.entry 79,4,[(.read,ref+8,8)]⟩,⟨addr p.entry 83,4,[]⟩,⟨addr p.entry 87,4,[]⟩]

open Quic.HeapFree.X86_64 (write atPC)

private theorem retryAmbient (k : ShiftKind) (s : Cpu) :
    ambient (shift16 s .rcx k) = ambient s := by
  have preserve (a v : Val) (cf ofl af : Bool) :
      (Flags.shiftFlags k .q a v 16 cf ofl af s.flags).df = s.flags.df := rfl
  simp [ambient,shift16,write,Cpu.undefBit,Oracle.draw,preserve]

private theorem retry_frame (base : Address) (h : Crypto a s) (i : Nat)
    (k : i = 83 ∨ i = 87) : Crypto a (scalar base s i) := by
  let t := scalar base s i
  have mem : t.mem = s.mem := by
    rcases k with rfl|rfl <;> simp [t,scalar,atPC,shift16,write,Cpu.undefBit,Oracle.draw]
  have live : t.ms = s.ms := by
    rcases k with rfl|rfl <;> simp [t,scalar,atPC,shift16,write,Cpu.undefBit,Oracle.draw]
  have reg : t.regs = {s.regs with rcx := t.regs.rcx} := by
    rcases k with rfl|rfl <;> simp [t,scalar,atPC,shift16,write,Cpu.undefBit,Oracle.draw,Regs.set]
  have env : ambient t = ambient s := by
    rcases k with rfl|rfl <;> exact retryAmbient _ _
  have preserve (u : Cpu) (hm : u.mem = s.mem) (hl : u.ms = s.ms)
      (hr : u.regs = {s.regs with rcx := u.regs.rcx}) (ha : ambient u = ambient s) :
      Crypto a u := by
    refine ⟨⟨hl.trans h.running,?_,?_,?_,?_⟩,?_,?_,?_⟩
    · rw [hr];exact h.sp
    · unfold Fixed
      rw [hr,ha]
      exact h.fixed
    · rw [hm];exact h.saved
    · rw [hm];exact h.writes
    · rw [hr];exact h.refPtr
    · rw [hm];exact h.stack
    · rw [hr];exact h.ptr
  exact preserve t mem live reg env

private theorem retry_value (base : Address) (s : Cpu) :
    (scalar base (scalar base s 83) 87).regs.rcx = (s.regs.rcx <<< (16 : Nat)) >>> (16 : Nat) := rfl

theorem retry_read (e : Loaded l a) (targets : Targets (buffers a)) (h : Crypto a s)
    (pc : AtSite a s 79) :
    ∃ t, Steps (buffers a).entry (retryRead (buffers a) (frameRef a)) s t ∧ RetryReady a t := by
  let p := buffers a
  let u := scalar p.entry s 79
  let v := scalar p.entry u 83
  let t := scalar p.entry v 87
  have su : Crypto a u :=
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩
  have sv : Crypto a v := retry_frame p.entry su 83 (Or.inl rfl)
  have st : Crypto a t := retry_frame p.entry sv 87 (Or.inr rfl)
  have image := h.image e
  have code := canonical_code e
  have imageU : readsImage u.mem.read p.entry x86Image := su.image e
  have imageV : readsImage v.mem.read p.entry x86Image := sv.image e
  have path := scalarStep (s := s) 79 (by decide) image pc h.running code
    targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (79 : Nat) ≠ 294) bad))
    (scalarStep (s := u) 83 (by decide) imageU rfl su.running code
      targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (83 : Nat) ≠ 294) bad))
      (scalarStep (s := v) 87 (by decide) imageV rfl sv.running code
        targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (87 : Nat) ≠ 294) bad)) (.stop t)))
  refine ⟨t,by simpa only [retryRead,observe,h.refPtr] using path,
    st,rfl,?_⟩
  rw [show t.regs.rcx = _ from retry_value p.entry u]
  change (s.mem.readSize .q (s.regs.rbp + 8) <<< (16 : Nat)) >>> (16 : Nat) = _
  rw [h.refPtr,h.start e,packed_start]

end Quic.RefLost.X86_64
