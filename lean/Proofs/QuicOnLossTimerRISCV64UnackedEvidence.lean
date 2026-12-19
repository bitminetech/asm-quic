import Expected.QuicOnLossTimerRISCV64UnackedRaw
import Proofs.QuicOnLossTimerRISCV64UnackedGrant
import Proofs.QuicOnLossTimerUnackedReport
import Proofs.QuicCryptoUnackedRISCV64Equal
import Proofs.QuicOnLossTimerRISCV64SpaceChild
import Expected.QuicOnLossTimerRISCV64UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerUnackedInside
import Proofs.QuicOnLossTimerRISCV64UnackedStart

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}



open Quic.CryptoUnacked (Access publicKey workBound)
theorem unacked_equal :
    Equal (CryptoUnacked.requirements (CryptoUnacked.RISCV64.registered)) := by
  exact CryptoUnacked.RISCV64.linux_equal

theorem unacked_unique {base ret : Address} {v : RAMMachine}
    (h : unackedRaw base ret s t) (k : unackedRaw base ret s v) : t = v := by
  obtain ⟨_,r,rc,rf⟩ := h
  obtain ⟨_,z,zc,zf⟩ := k
  exact (CryptoUnacked.RISCV64.execute_deterministic r z rc zc rf zf).2

def unackedKey (a : Invocation) (q : Space) (r : SentRing) :=
  publicKey (a.calls 8) (a.b.childSP .linuxRV) (r.layout a.b .linuxRV q) r.slots

def UnackedLog (a : Invocation) (z : UnackedEnv a) (q : Space) (r : SentRing)
    (s : RAMMachine) (es : List Access) (t : RAMMachine) : Prop :=
  ∃ w : CryptoUnacked.RISCV64.Guest, w.machine = t ∧
    UnackedReport (CryptoUnacked.RISCV64.registered) (a.calls 8) (unackedKey a q r)
      (unackedGuest a z q r s) es w

theorem UnackedLog.same  {z : UnackedEnv a} {s' t' : RAMMachine} {es fs}
    (left : UnackedLog a z q r s es t) (right : UnackedLog a z q r s' fs t') : es = fs := by
  obtain ⟨_,_,l⟩ := left
  obtain ⟨_,_,w⟩ := right
  exact l.same w (unacked_equal)

theorem UnackedLog.size  {z : UnackedEnv a} {es}
    (h : UnackedLog a z q r s es t) : es.length ≤ workBound r.count := by
  obtain ⟨_,_,l⟩ := h
  exact l.bound

structure UnackedEvidence (a : Invocation) (q : Space) (r : SentRing)
    (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (a.b.resume .linuxRV 8)
  status : t.regs.get? .x10 = some (0#64)
  keep : ControlsAgree s t
  mem : t.mem = (Quic.RISCV64.WordRAM.patchWord s (a.physical (a.b.pnInput .linuxRV))
    (probeFields a.b (original a) q r).sent.toBitVec).mem

theorem UnackedStart.evidence (h : UnackedStart a q s) (e : Loaded load a)
    (z : UnackedEnv a) (input : SentInput a.b (original a) q r) (nonapp : q ≠ .application) :
    ∃ es t, UnackedLog a z q r s es t ∧
      unackedRaw (a.b.child .unacked) (a.b.resume .linuxRV 8) s t ∧
      UnackedEvidence a q r s t := by
  have grant := h.grant e z input
  have key : CryptoUnacked.RISCV64.key (a.calls 8) (unackedGuest a z q r s) =
      unackedKey a q r := by
    rfl
  obtain ⟨es,t,report⟩ := unacked_report (m := CryptoUnacked.RISCV64.registered) (unacked_equal) (l := (a.calls 8)) (s := (unackedGuest a z q r s)) grant key
  have facts := CryptoUnacked.RISCV64.allResults (a.calls 8) (unackedGuest a z q r s) es t grant report.run
  have base : (a.calls 8).actualEntry = a.b.child .unacked := by
    exact e.bound.unacked
  have ret : CryptoUnacked.returnPC (a.calls 8) = a.b.resume .linuxRV 8 := by
    exact e.bound.afterCall
  refine ⟨es,t.machine,⟨t,rfl,report⟩,?_,?_⟩
  · obtain ⟨⟨w,hw,run,fin⟩,first⟩ := report.run
    rw [hw,← ret]
    exact ⟨es,run,fin,first⟩
  · obtain ⟨_,_,frame,pc,status,mem⟩ := facts
    rw [ret] at pc
    refine ⟨pc,status,frame.1,?_⟩
    rw [← probe_value a.b (original a) .linuxRV r nonapp]
    exact mem

end Quic.OnLossTimer.RISCV64
