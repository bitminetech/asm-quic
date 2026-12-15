import Expected.QuicCheckEventX86_64
import Proofs.QuicCheckEventX86_64Decode
import Proofs.QuicCheckEventBaseline
import Proofs.QuicLookupBounds
import Proofs.QuicStreamDropRxX86Memory

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)

theorem codeWidth (c : Call os) : (c.d.a.code os.profile).size = 246 := by cases os <;> rfl

theorem calleeWidth (c : Call os) : (c.d.a.callee os.profile).size = 33 := by cases os <;> rfl

theorem avoid (c : Call os) {v : Address} (inside : (c.d.a.code os.profile).Contains v) :
    v ≠ c.d.a.entry - 48 := by
  intro eq
  have lo : c.d.a.entry.toNat ≤ v.toNat := inside.1
  rw [eq,BitVec.toNat_sub] at lo
  have := c.d.placed
  rw [show (48 : Address).toNat = 48 from rfl] at lo
  omega

theorem calleeRet (c : Call os) : c.d.a.entry - 48 ≠ c.d.a.ret := by
  have mem : (c.d.a.callee os.profile).Contains (c.d.a.entry-48) := by
    refine ⟨Nat.le_refl _,?_⟩
    rw [calleeWidth]
    change (c.d.a.entry-48).toNat < (c.d.a.entry-48).toNat + 33
    omega
  exact fun eq => c.d.ret _ (by simp) (eq ▸ mem)

theorem progress (h : Route c s es t) :
    Prefix (advance c.d.a.entry) (fun q => q.rip = c.d.a.ret) s t := by
  induction h with
  | done => exact .done _
  | append _ _ x y => exact x.trans y
  | one inside live loaded _ _ =>
    refine .next (fun eq => c.d.ret _ (by simp) (eq ▸ inside)) ?_ (.done _)
    rw [advance,if_neg (avoid c inside)]
    simp [live,loaded]
  | @nested s t l es site entry rd wr ex steps _ =>
    have base : l.actualEntry = c.d.a.entry-48 := by
      rcases site with h|h
      · rw [h]; exact c.d.datagram.callee
      · rw [h]; exact c.d.dial.callee
    have pc : s.rip = c.d.a.entry - 48 := entry.ip.trans base
    refine .next (fun eq => calleeRet c (pc.symm.trans eq)) ?_ (.done _)
    rw [advance,if_pos pc,← base]
    exact steps.1

end Quic.CheckEvent.X86_64
