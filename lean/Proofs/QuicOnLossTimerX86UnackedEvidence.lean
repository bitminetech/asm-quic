import Expected.QuicOnLossTimerX86UnackedRaw
import Proofs.QuicOnLossTimerX86UnackedGrant
import Proofs.QuicOnLossTimerUnackedReport
import Proofs.QuicCryptoUnackedX86Equal
import Proofs.QuicOnLossTimerX86SpaceChild
import Expected.QuicOnLossTimerX86UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerUnackedInside
import Proofs.QuicOnLossTimerX86UnackedStart

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}



open Quic.CryptoUnacked (Access publicKey workBound)
theorem unacked_equal (os : OS) :
    Equal (CryptoUnacked.requirements (CryptoUnacked.X86_64.registered (unackedOS os))) := by
  cases os with
  | linux => exact CryptoUnacked.X86_64.linux_equal
  | macos => exact CryptoUnacked.X86_64.macos_equal
  | windows => exact CryptoUnacked.X86_64.windows_equal

theorem unacked_unique {base ret : Address} {v : Cpu}
    (h : unackedRaw base ret s t) (k : unackedRaw base ret s v) : t = v := by
  obtain ⟨_,left⟩ := h
  obtain ⟨_,right⟩ := k
  exact (CryptoUnacked.X86_64.deterministic left right).2

def unackedKey (a : Invocation os) (q : Space) (r : SentRing) :=
  publicKey (unackedLoad a) (a.b.childSP os.profile) (r.layout a.b os.profile q) r.slots

def UnackedLog (a : Invocation os) (q : Space) (r : SentRing)
    (s : Cpu) (es : List Access) (t : Cpu) : Prop :=
  ∃ w : CryptoUnacked.X86_64.Guest, w.machine = t ∧
    UnackedReport (CryptoUnacked.X86_64.registered (unackedOS os)) (unackedLoad a) (unackedKey a q r)
      (unackedGuest a q r s) es w

theorem UnackedLog.same  {s' t' : Cpu} {es fs}
    (left : UnackedLog a q r s es t) (right : UnackedLog a q r s' fs t') : es = fs := by
  obtain ⟨_,_,l⟩ := left
  obtain ⟨_,_,w⟩ := right
  exact l.same w (unacked_equal os)

theorem UnackedLog.size  {es}
    (h : UnackedLog a q r s es t) : es.length ≤ workBound r.count := by
  obtain ⟨_,_,l⟩ := h
  exact l.bound

structure UnackedEvidence (a : Invocation os) (q : Space) (r : SentRing)
    (s t : Cpu) : Prop where
  pc : t.rip = a.b.resume os.profile 8
  live : t.ms = none
  status : t.regs.rax = 0
  stack : t.regs.rsp = s.regs.rsp + 8
  keep : CryptoUnacked.X86_64.preserved s t
  mem : t.mem = (CryptoUnacked.X86_64.savedMemory s).writeSize .q (a.b.pnInput os.profile) (probeFields a.b (original a) q r).sent.toBitVec

theorem UnackedStart.evidence (h : UnackedStart a q s) (e : Loaded load a)
    (z : UnackedEnv a) (input : SentInput a.b (original a) q r) (nonapp : q ≠ .application) :
    ∃ es t, UnackedLog a q r s es t ∧
      unackedRaw (a.b.child .unacked) (a.b.resume os.profile 8) s t ∧
      UnackedEvidence a q r s t := by
  have grant := h.grant e z input
  have key : CryptoUnacked.X86_64.key (os := unackedOS os) (unackedLoad a) (unackedGuest a q r s) =
      unackedKey a q r := by
    unfold CryptoUnacked.X86_64.key unackedGuest unackedKey
    dsimp only
    rw [h.sp]
  obtain ⟨es,t,report⟩ := unacked_report (m := CryptoUnacked.X86_64.registered (unackedOS os)) (unacked_equal os) (l := (unackedLoad a)) (s := (unackedGuest a q r s)) grant key
  have facts := CryptoUnacked.X86_64.allResults (unackedOS os) (unackedLoad a) (unackedGuest a q r s) es t grant report.run
  have base : (unackedLoad a).actualEntry = a.b.child .unacked := by
    have b := e.bound.unacked;cases os <;> exact b
  have ret : CryptoUnacked.returnPC (unackedLoad a) = a.b.resume os.profile 8 := by
    have b := e.bound.afterCall;cases os <;> exact b
  refine ⟨es,t.machine,⟨t,rfl,report⟩,?_,?_⟩
  · obtain ⟨w,hw,run⟩ := report.run
    rw [hw,← base,← ret]
    exact ⟨es,run⟩
  · obtain ⟨_,pc,live,status,sp,keep,mem⟩ := facts
    rw [ret] at pc
    refine ⟨pc,live,status,sp,keep,?_⟩
    rw [← probe_value a.b (original a) os.profile r nonapp]
    exact mem

end Quic.OnLossTimer.X86_64
