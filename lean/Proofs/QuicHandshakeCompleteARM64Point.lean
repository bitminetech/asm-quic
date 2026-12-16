import Proofs.QuicHandshakeCompleteARM64Locals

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

def tlsPtr (a : Invocation os) :=
  (buffers a).state + RangesAdd.readWord (arena a a.initial) (index a + 2032)

structure Pointed (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 44
  base : reg s 0 = (buffers a).state
  connPtr : reg s 19 = connection a
  raw : reg s 12 = conn a
  view : View (buffers a) (arena a s) (staged (arena a a.initial) (index a))

def pointTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨p.entry+28,4,[(.read,connection a + 2032,8)]⟩,
   ⟨p.entry+32,4,[]⟩,
   ⟨p.entry+36,4,[]⟩,
   ⟨p.entry+40,4,[(.write,tlsPtr a,8)]⟩]

theorem point_run (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (pointTrace a) s t ∧ Pointed a t := by
  let p := buffers a
  have field := Input.connField (mem := (bytes a.initial.mem)) (p := p) a.input 2032 (by decide) (by decide)
  have read := prior_word h.view e field
  have image := h.image e
  have tls := tls_field (mem := (bytes a.initial.mem)) (p := p) a.input
  let u := scalar s 7
  have pcu : u.pc = p.entry + 32 := by
    change s.pc + 4 = _
    have before : s.pc = p.entry + 28 := h.pc
    rw [before,BitVec.add_assoc];rfl
  let v := scalar u 8
  have pcv : v.pc = p.entry + 36 := by
    change u.pc + 4 = _
    have before : u.pc = p.entry + 32 := pcu
    rw [before,BitVec.add_assoc];rfl
  let w := scalar v 9
  have pcw : w.pc = p.entry + 40 := by
    change v.pc + 4 = _
    have before : v.pc = p.entry + 36 := pcv
    rw [before,BitVec.add_assoc];rfl
  let t := scalar w 10
  have pct : t.pc = p.entry + 44 := by
    change w.pc + 4 = _
    have before : w.pc = p.entry + 40 := pcw
    rw [before,BitVec.add_assoc];rfl
  have gr : Grant s 7 := by
    change s.mem.canRead (reg s 19 + 2032) 8 = true
    rw [h.connPtr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl (field.area e.geometry)))
  have ptr : reg w 20 = tlsPtr a := by
    change reg s 0 + s.mem.read64 (reg s 19 + 2032) = _
    rw [h.base,h.connPtr]
    exact congrArg (fun z => p.state + z) read
  have gw : Grant w 10 := by
    change s.mem.canWrite (reg w 20) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (tls.area e.geometry))
  have path := scalarStep (s := s) ⟨7,by decide⟩ image h.running h.pc gr
    (scalarStep (s := u) ⟨8,by decide⟩ image h.running pcu trivial
    (scalarStep (s := v) ⟨9,by decide⟩ image h.running pcv trivial
    (scalarStep (s := w) ⟨10,by decide⟩ image h.running pcw gw
    (.stop t))))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (((s.regs.write 20 (s.mem.read64 (reg s 19+2032))).write 20 (reg s 0 + s.mem.read64 (reg s 19+2032))).write 9 9).read j = _
    have n9 : j ≠ 9#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n9,n20]
  have mem : t.mem = s.mem.write64 (tlsPtr a) 9 := by
    change s.mem.write64 (reg w 20) 9 = _
    rw [ptr]
  obtain ⟨ctrl,view⟩ := Control.store h.toControl e h.view tls
    9 mem h.running h.sp fixed
  refine ⟨t,?_,ctrl,pct,h.base,h.connPtr,h.raw,?_⟩
  · simpa only [pointTrace,observe,ptr,h.connPtr] using path
  · rw [DiscardSpace.Registered.word_bytes] at view
    exact view

end Quic.HandshakeComplete.Machine.ARM64
