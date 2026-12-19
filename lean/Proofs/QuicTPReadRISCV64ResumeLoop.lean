import Proofs.QuicTPReadRISCV64Payload

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending} {rest : Wire}

theorem resumeLoop (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 872 cur wire q)
    (next : HasWord s 24 last)
    (remaining : Remaining a.b (bytes a a.initial) last rest) :
    ∃ t, Route engine .linuxRV a.b c ((resumeLoopLog a.b).map Observation.step) s t ∧
      LoopAt l a t 66 last rest q := by
  obtain ⟨r0,p1⟩ := one_add e h.pc (lhs := 0) (rhs := 24) (dst := 19) (by decide +kernel)
    (payloadOpDecode4 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 last rfl next rfl
  rw [show (0 : Address) + last = last by simp] at r0 p1
  let u := regStep l.actualEntry 872 s 19 last
  change At (a := a) l u 874 at p1
  have cursor : HasWord u 19 last := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 66) (by decide +kernel)
    (payloadOpDecode5 u (e.controls _ p1.frame).2.1) (-808) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 874 u (address l.actualEntry 66)
  have log : [observe (address l.actualEntry 872) 872 s,observe (address l.actualEntry 874) 874 u] =
      resumeLoopLog a.b := by rw [← e.located.entry];rfl
  have path : Path engine .linuxRV a.b (resumeLoopLog a.b) s t := by
    rw [← log];exact r0.path.append r1.path
  exact ⟨_,.block path (resumeLoopScope e),p2,(h.sp.regKeep (by decide)).jump,
    (h.conn.regKeep (by decide)).jump,cursor.jump,(h.stop.regKeep (by decide)).jump,
    (h.seen.regKeep (by decide)).jump,h.mem.move remaining⟩

end Quic.TPRead.RISCV64
