import Proofs.QuicDerTimeX86Return
import Proofs.QuicDerTimeWorkspace
import Proofs.QuicDerTimeX86Stage

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem protectedSaves (e : Loaded load a) :
    Protects os.profile (buffers a) (saveBase (buffers a)) (saved a) := by
  intro j hj
  rw [save_address e j hj]
  right
  have eq : (buffers a).stage os.profile = frameBase (buffers a) := by
    cases os <;> simp [Buffers.stage,Buffers.fp,Registered.frame,frameBase,Quic.DerDigits.X86_64.OS.profile]
  have h := e.geometry.facts.stop
  have hi := (buffers a).sp.isLt
  have top : (frameBase (buffers a)).toNat + 120 = (buffers a).sp.toNat := by
    rw [frame_eq _ os,e.geometry.fp_nat]
    have := e.geometry.below
    change _ = a.b.sp.toNat
    cases os <;> simp only [buffers,writable,Registered.frame,Profile.stack,Quic.DerDigits.X86_64.OS.profile] at * <;> omega
  rw [eq,saveBase,BitVec.toNat_add,show (72 : Address).toNat = 72 by rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

abbrev Bank (a : Invocation os) (m : Bytes) :=
  Retained os.profile (buffers a) (saveBase (buffers a)) (saved a) (original a) m

theorem bank_update (e : Loaded load a) {m q : Bytes} (h : Bank a m)
    (delta : LocalChange os.profile (buffers a) m q) : Bank a q :=
  h.update e.geometry (protectedSaves e) delta

end Quic.DerTime.X86_64
