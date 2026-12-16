import Proofs.QuicHandshakeCompleteARM64Request
import Proofs.QuicHandshakeCompleteBits

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

def flags (a : Invocation os) := flagsWord (arena a a.initial) (index a)
def role (a : Invocation os) := roleWord (arena a a.initial) (index a)
def chosen (a : Invocation os) := completed (arena a a.initial) (index a)
abbrev Server (a : Invocation os) := server (arena a a.initial) (index a)

theorem as_server (a : Invocation os) : Server a ↔ role a ≠ 0 := is_server

theorem conn_field (a : Invocation os) (d : Nat) (fit : d+8 ≤ 2520) (al : d%8 = 0) :
    Field (buffers a) (connection a + BitVec.ofNat 64 d) (index a + d) :=
  Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input d fit al

structure Tested (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 60
  base : reg s 0 = (buffers a).state
  connPtr : reg s 19 = connection a
  raw : reg s 12 = conn a
  bits : reg s 9 = flags a ||| 18
  mode : reg s 10 = role a
  view : View (buffers a) (arena a s) (staged (arena a a.initial) (index a))

def testTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨p.entry+44,4,[(.read,connection a + 72,8)]⟩,
   ⟨p.entry+48,4,[]⟩,
   ⟨p.entry+52,4,[]⟩,
   ⟨p.entry+56,4,[(.read,connection a + 16,8)]⟩]

theorem test_run (e : Loaded l a) (h : Pointed a s) :
    ∃ t, Steps (buffers a).entry (testTrace a) s t ∧ Tested a t := by
  let p := buffers a
  have image := h.image e
  have f : Field p (connection a + 72) (index a + 72) := conn_field a 72 (by decide) (by decide)
  have r : Field p (connection a + 16) (index a + 16) := conn_field a 16 (by decide) (by decide)
  have old : Handshake (arena a a.initial) p.extent (index a) := a.input
  have fv := prior_word h.view e f
  rw [staged_word old 72 (by decide)] at fv
  let u1 := scalar s 11
  have pcu1 : u1.pc = p.entry + 48 := by
    change s.pc + 4 = _
    have before : s.pc = p.entry + 44 := h.pc
    rw [before,BitVec.add_assoc]; rfl
  let u2 := scalar u1 12
  have pcu2 : u2.pc = p.entry + 52 := by
    change u1.pc + 4 = _
    have before : u1.pc = p.entry + 48 := pcu1
    rw [before,BitVec.add_assoc]; rfl
  let u3 := scalar u2 13
  have pcu3 : u3.pc = p.entry + 56 := by
    change u2.pc + 4 = _
    have before : u2.pc = p.entry + 52 := pcu2
    rw [before,BitVec.add_assoc]; rfl
  let t := scalar u3 14
  have pct : t.pc = p.entry + 60 := by
    change u3.pc + 4 = _
    have before : u3.pc = p.entry + 56 := pcu3
    rw [before,BitVec.add_assoc]; rfl
  have rv := prior_word h.view e r
  rw [staged_word old 16 (by decide)] at rv
  have gr : Grant s 11 := by
    change s.mem.canRead (reg s 19+72) 8 = true
    rw [h.connPtr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have gr2 : Grant u3 14 := by
    change s.mem.canRead (reg s 19+16) 8 = true
    rw [h.connPtr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl (r.area e.geometry)))
  have path := scalarStep (s := s) ⟨11,by decide⟩ image h.running h.pc gr
    (scalarStep (s := u1) ⟨12,by decide⟩ image h.running pcu1 trivial
    (scalarStep (s := u2) ⟨13,by decide⟩ image h.running pcu2 trivial
    (scalarStep (s := u3) ⟨14,by decide⟩ image h.running pcu3 gr2
    (.stop t))))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((((s.regs.write 9 (s.mem.read64 (reg s 19+72))).write 11 (18)).write 9 (s.mem.read64 (reg s 19+72) ||| 18)).write 10 (s.mem.read64 (reg s 19+16))).read j = _
    have n9 : j ≠ 9#5 := by bv_omega
    have n10 : j ≠ 10#5 := by bv_omega
    have n11 : j ≠ 11#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n9,n10,n11]
  refine ⟨t,?_,⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.connPtr,h.raw,?_,?_,h.view⟩
  · have ptr : reg u3 19 = connection a := h.connPtr
    simpa only [testTrace,observe,h.connPtr,ptr] using path
  · change s.mem.read64 (reg s 19+72) ||| 18 = _
    rw [h.connPtr,fv];rfl
  · change s.mem.read64 (reg s 19+16) = _
    rw [h.connPtr];exact rv

end Quic.HandshakeComplete.Machine.ARM64
