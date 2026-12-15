import Proofs.QuicCheckEventARM64Path
import Proofs.QuicCheckEventGeometry

namespace Quic.CheckEvent.ARM64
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


abbrev Kept (c : Call os) (s : State) := MemoryFrame (writable c.d.a) c.s.mem s.mem

theorem callerImage (f : Kept c s) : HasImage c.d.a.entry s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.code i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 75 := i.isLt
  have size : ((c.d.a.code os.profile)).size = 300 := by cases os <;> rfl
  have mem : (c.d.a.code os.profile) ∈ [(c.d.a.code os.profile),c.d.a.callee os.profile,c.d.a.source os.profile c.d.e] := by simp
  exact textKept c.d mem _ (member (c.d.text _ mem).1 (i := 4*i.val+j) (by omega))

theorem tick {i : Nat} {op : Instr} {e : Obs} (hi : i < words.length)
    (pc : s.pc = address c.d.a.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction i = op) (obs : observe s op = e)
    (step : (program c.d.a.entry).evalInst op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → CanRead os.profile c.d.a a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → CanWrite c.d.a a w) :
    Route c s [e] t := by
  subst e t op
  refine .one ?_ live ?_ rd wr
  · rw [pc]
    have width : words.length = 75 := rfl
    exact member (r := (c.d.a.code os.profile)) (i := 4*i) (c.d.text ((c.d.a.code os.profile)) (by simp)).1
      (by rw [codeWidth];omega)
  · rw [pc]
    exact fetchAt (callerImage f) ⟨i,hi⟩

theorem quiet {i : Nat} {op : Instr} (hi : i < words.length)
    (pc : s.pc = address c.d.a.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction i = op)
    (idle : observe s op = (s.pc,none,none))
    (step : (program c.d.a.entry).evalInst op s = t) :
    Route c s [(address c.d.a.entry i,none,none)] t :=
  tick hi pc live f decoded (idle.trans (by rw [pc])) step
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

end Quic.CheckEvent.ARM64
