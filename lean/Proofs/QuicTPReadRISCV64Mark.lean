import Proofs.QuicTPReadRISCV64Duplicate
import Proofs.QuicTPReadMark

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

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint}

/-- The recognized ID has been marked. Its value has yet to be validated.
    The staged words and token still represent the previous pending state. -/
structure MarkedAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address)
    (wire : Wire) (q : Pending) (key : Nat) : Prop where
  pc : At (a := a) l s off
  sp : HasWord s 2 (a.b.fp .linuxRV)
  conn : HasWord s 9 a.b.connection
  cursor : HasWord s 19 cur
  stop : HasWord s 20 a.b.stop
  seen : HasWord s 21 (mask (key :: q.seen))
  mem : LoopMemory .linuxRV a.b (bytes a a.initial) (bytes a s) cur wire q (saved a.initial)

def markLog (b : Buffers) : List Event :=
  [⟨address b.entry 274,fetchWidth (address b.entry 274) 274,[]⟩]

theorem markScope (e : Loaded l a) : Scoped .linuxRV a.b (markLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 274)
    (by change 274 + _ ≤ 1088;have := (fw 274).2;omega) (fw 274).1 noAccess) ?_
  exact .empty

theorem markID (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 274 cur wire q) (args : Payload a s cur id n)
    (flag : HasWord s 5 (bit id.val)) :
    ∃ t, Route engine .linuxRV a.b c ((markLog a.b).map Observation.step) s t ∧
      MarkedAt l a t 278 cur wire q id.val ∧ Payload a t cur id n := by
  obtain ⟨r,pc⟩ := one_or e h.pc (lhs := 21) (rhs := 5) (dst := 21) (by decide +kernel)
    (duplicateOpDecode4 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.seen flag rfl
  rw [set_mask] at r pc
  let t := regStep l.actualEntry 274 s 21 (mask (id.val :: q.seen))
  change At (a := a) l t 278 at pc
  have log : [observe (address l.actualEntry 274) 274 s] = markLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at r
  exact ⟨t,.block r.path (markScope e),
    ⟨pc,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),word_set (validReg _ (by decide)) _,h.mem⟩,
    args.key.regKeep (by decide),args.len.regKeep (by decide),args.finish.regKeep (by decide)⟩

end Quic.TPRead.RISCV64
