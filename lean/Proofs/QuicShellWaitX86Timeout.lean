import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitX86Diff



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem frameAt (g : Geometry .wait (profile os) p) {i n : Nat}
    (pos : 0 < n) (fit : i+n ≤ frameSize .wait (profile os)) :
    (plus (p.frame .wait (profile os)) i).toNat = (p.frame .wait (profile os)).toNat+i := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame .wait (profile os)) (frameSize .wait (profile os))).Valid := by
    change (p.frame .wait (profile os)).toNat + frameSize .wait (profile os) ≤ 2^64
    omega
  exact offset_nat valid (d := i) (w := n) fit pos

theorem tempAt (g : Geometry .wait (profile os) p) {i n : Nat}
    (fit : i+n ≤ frameSize .wait (profile os))
    (safe : i+n ≤ frameSize .wait (profile os)-48) {j : Nat} (hj : j < n) :
    transient os p (plus (plus (p.frame .wait (profile os)) i) j) := by
  have inside := offset_in g.stackValid (g.room i n fit (by omega)) hj
  refine ⟨inside,?_⟩
  have addr := frameAt g (i := i+j) (n := 1) (by decide) (by omega)
  rw [show plus (plus (p.frame .wait (profile os)) i) j =
    plus (p.frame .wait (profile os)) (i+j) by simp [plus,BitVec.add_assoc,BitVec.ofNat_add],addr]
  omega

def Timeout (p : Key) (us : Nat) (m : Mem) :=
  m.readSize .q (Wait.timeout .linuxX86 p) = BitVec.ofNat 64 (us / 1000000) ∧
  m.readSize .q (Wait.timeout .linuxX86 p+8) = BitVec.ofNat 64 (us % 1000000 * 1000)

end Quic.ShellTime.X86_64.WaitProof
