import Expected.QuicOnLossTimerARM64UnackedRaw
import Proofs.QuicOnLossTimerARM64UnackedGrant
import Proofs.QuicOnLossTimerUnackedReport
import Proofs.QuicCryptoUnackedARM64Equal
import Proofs.QuicOnLossTimerARM64SpaceChild
import Expected.QuicOnLossTimerARM64UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerUnackedInside
import Proofs.QuicOnLossTimerARM64UnackedStart

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}



open Quic.CryptoUnacked (Access publicKey workBound)
theorem unacked_equal (os : OS) :
    Equal (CryptoUnacked.requirements (CryptoUnacked.ARM64.registered (unackedOS os))) := by
  cases os with
  | linux => exact CryptoUnacked.ARM64.linux_equal
  | macos => exact CryptoUnacked.ARM64.macos_equal
  | windows => exact CryptoUnacked.ARM64.windows_equal

theorem unacked_unique {base ret : Address} {v : State}
    (h : unackedRaw base ret s t) (k : unackedRaw base ret s v) : t = v := by
  obtain ⟨_,left⟩ := h
  obtain ⟨_,right⟩ := k
  exact (CryptoUnacked.ARM64.deterministic left right).2

def unackedKey (a : Invocation os) (q : Space) (r : SentRing) :=
  publicKey (unackedLoad a) (a.b.childSP os.profile) (r.layout a.b os.profile q) r.slots

def UnackedLog (a : Invocation os) (q : Space) (r : SentRing)
    (s : State) (es : List Access) (t : State) : Prop :=
  ∃ w : CryptoUnacked.ARM64.Guest, w.machine = t ∧
    UnackedReport (CryptoUnacked.ARM64.registered (unackedOS os)) (unackedLoad a) (unackedKey a q r)
      (unackedGuest a q r s) es w

theorem UnackedLog.same  {s' t' : State} {es fs}
    (left : UnackedLog a q r s es t) (right : UnackedLog a q r s' fs t') : es = fs := by
  obtain ⟨_,_,l⟩ := left
  obtain ⟨_,_,w⟩ := right
  exact l.same w (unacked_equal os)

theorem UnackedLog.size  {es}
    (h : UnackedLog a q r s es t) : es.length ≤ workBound r.count := by
  obtain ⟨_,_,l⟩ := h
  exact l.bound

structure UnackedEvidence (a : Invocation os) (q : Space) (r : SentRing)
    (s t : State) : Prop where
  pc : t.pc = a.b.resume os.profile 8
  live : t.status = .Running
  status : reg t 0 = 0
  keep : CryptoUnacked.ARM64.preserved s t
  mem : t.mem = s.mem.write64 (a.b.pnInput os.profile) (probeFields a.b (original a) q r).sent.toBitVec

theorem UnackedStart.evidence (h : UnackedStart a q s) (e : Loaded load a)
    (z : UnackedEnv a) (input : SentInput a.b (original a) q r) (nonapp : q ≠ .application) :
    ∃ es t, UnackedLog a q r s es t ∧
      unackedRaw (a.b.child .unacked) (a.b.resume os.profile 8) s t ∧
      UnackedEvidence a q r s t := by
  have grant := h.grant e z input
  have key : CryptoUnacked.ARM64.key (os := unackedOS os) (unackedLoad a) (unackedGuest a q r s) =
      unackedKey a q r := by
    unfold CryptoUnacked.ARM64.key unackedGuest unackedKey
    dsimp only
    rw [h.sp]
    rw [Buffers.childSP,show BitVec.ofNat 64 os.profile.stack = 0 by cases os <;> rfl]
    congr 1;bv_omega
  obtain ⟨es,t,report⟩ := unacked_report (m := CryptoUnacked.ARM64.registered (unackedOS os)) (unacked_equal os) (l := (unackedLoad a)) (s := (unackedGuest a q r s)) grant key
  have facts := CryptoUnacked.ARM64.allResults (unackedOS os) (unackedLoad a) (unackedGuest a q r s) es t grant report.run
  have base : (unackedLoad a).actualEntry = a.b.child .unacked := by
    have b := e.bound.unacked;cases os <;> exact b
  have ret : CryptoUnacked.returnPC (unackedLoad a) = a.b.resume os.profile 8 := by
    have b := e.bound.afterCall;cases os <;> exact b
  refine ⟨es,t.machine,⟨t,rfl,report⟩,?_,?_⟩
  · obtain ⟨w,hw,run⟩ := report.run
    rw [hw,← base,← ret]
    exact ⟨es,run⟩
  · obtain ⟨_,pc,live,status,keep,mem⟩ := facts
    rw [ret] at pc
    refine ⟨pc,live,status,keep,?_⟩
    rw [← probe_value a.b (original a) os.profile r nonapp]
    exact mem

end Quic.OnLossTimer.ARM64
