import Proofs.QuicV3ARM64Compare

namespace Quic.V3.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

theorem success (h : Live c s vs) (pc : s.pc = atByte c.d.a.entry 104) :
    ∃ t, Route c s [ev c.d.a 104,ev c.d.a 108] t ∧
      ReturnedWith (model os) c t 0 ∧ Published c.d.a (t.mem.read64) vs := by
  let q := set s 0 0
  let t := q.setPC c.d.a.ret
  have one : Route c s [ev c.d.a 104] q := by
    exact quiet (i := 26) (op := .moveWide .W64 .MOVZ (.gpr 0) 0 0)
      (by decide) pc h.running h.kept rfl rfl rfl
  have live : Live c q vs := h.setReg (by decide) _
  have pq : q.pc = address c.d.a.entry 27 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c q [ev c.d.a 108] t := by
    have link : reg q 30 = c.d.a.ret := (live.saved 30 (by decide) (by decide)).trans c.link
    refine quiet (i := 27) (op := .ret (.gpr 30)) (by decide) pq live.running live.kept rfl rfl ?_
    change q.setPC (reg q 30) = t
    rw [link]
  exact ⟨t,one.append two,⟨⟨live.running,rfl,live.sp,live.vec,live.saved⟩,
    ⟨live.kept.outside,live.kept.perm,live.kept.readable⟩,rfl,rfl⟩,live.written⟩

theorem reject (h : Live c s vs) (pc : s.pc = atByte c.d.a.entry 112) :
    ∃ t, Route c s [ev c.d.a 112,ev c.d.a 116] t ∧
      ReturnedWith (model os) c t 2 ∧ Published c.d.a (t.mem.read64) vs := by
  let q := set s 0 2
  let t := q.setPC c.d.a.ret
  have one : Route c s [ev c.d.a 112] q := by
    exact quiet (i := 28) (op := .moveWide .W64 .MOVZ (.gpr 0) 2 0)
      (by decide) pc h.running h.kept rfl rfl rfl
  have live : Live c q vs := h.setReg (by decide) _
  have pq : q.pc = address c.d.a.entry 29 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c q [ev c.d.a 116] t := by
    have link : reg q 30 = c.d.a.ret := (live.saved 30 (by decide) (by decide)).trans c.link
    refine quiet (i := 29) (op := .ret (.gpr 30)) (by decide) pq live.running live.kept rfl rfl ?_
    change q.setPC (reg q 30) = t
    rw [link]
  exact ⟨t,one.append two,⟨⟨live.running,rfl,live.sp,live.vec,live.saved⟩,
    ⟨live.kept.outside,live.kept.perm,live.kept.readable⟩,rfl,rfl⟩,live.written⟩

end Quic.V3.ARM64
